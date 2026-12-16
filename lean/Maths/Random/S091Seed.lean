import Maths.Random.S091Chain

/-!
# S111 (Theorem 5.25, `thm:seed-forced-cycles`): a seed on forced cycles

`p = 1/2`, `S₀ = {a, b, c, z}`: the forced points `a, b, c` are covered by cycles of absent
arrows (`σ`), the seed `z` has no loop, an absent arrow to or from `t₀ ∈ {a, b, c}`, and at
least two pins `t → z`. For a good configuration with core sizes `k_x ≥ K₁` (`x ∈ R₀`) the
core contributes at most `∏_x π(u_{k_{σx}}, k_x)` (`π(x,k) = x^k e^{-x}/k!`, `u_k = n 2^{-k}`),
and the seed at most `F = ∑_δ C(n,δ) 2^{-δ² - δ k_{t₀}} ∏_{pins} (1 - 2^{-δ})^{k_t}`.

The sum over the core sizes is bounded by a window `[K₁, K + 4]` (`s111_point`):
* if some `k_x ≥ K + 5`, the factor `π(u_{k_x}, k_{σ⁻¹x})` is at most `2^{-K₁}`;
* if all are `≤ K + 4` and `k_{t₀} ≤ K - 1`, the factor `π(u_{k_{t₀}}, k_{σ⁻¹t₀})` is at most
  `e^{-K₁/4}` (`u_{k_{t₀}} ≥ 2L ≥ 2 k_{σ⁻¹t₀}`);
in both cases the seed is at most `b e^{(log τ)²/(4 log 2)}`, quasi-polynomial in `L`;
* otherwise every factor is at most `1/√(2πK₁)` (Stirling), and the seed at most `8L + 1`
  (`u_{k_{t₀}} ≤ 2L`, so `u_{t₀}/(2K₁) ≤ 2`, and the pins give `π(2K₁ 2^{-δ}, δ) r^δ`).
So the sum is at most `2(b³ (2^{-K₁} + e^{-K₁/4}) b e^{(log τ)²/(4 log 2)} +
(K + 5 - K₁)³ (2πK₁)^{-3/2} (8L + 1))`, of order `(log log n)³/√log n`. The book's finer
analysis by offsets gives `(log n)^{-3/2}`; the window loses a factor `L (log L)³`, which
the three factors `K^{-1/2}` still beat.
-/

namespace Modal.Random

open Finset Filter Topology
open scoped Nat

section structure111

variable {V : Type*} [Fintype V] [DecidableEq V] {RF : V → V → Prop} [DecidableRel RF]

/-- **The hypotheses of Theorem 111** (`thm:seed-forced-cycles`), for `p = 1/2`:
(1) `S₀ = {a, b, c, z}` (four distinct points) is not excluded and its forced points are
`a, b, c`; (2) `{a, b, c}` is a disjoint union of cycles of absent arrows (the permutation `σ`);
(3) `z ↛ z`, and `z ↛ t₀` or `t₀ ↛ z` for some `t₀ ∈ {a, b, c}`; (4) at least two of
`a, b, c` have an arrow to `z`; (5) every other `S ⊊ V` is excluded, crudely bounded or sharply
bounded with leaves (Theorem 90; the book also allows 108–110). -/
structure S111Hyp (RF : V → V → Prop) [DecidableRel RF] (a b c z t0 : V) (σ : Equiv.Perm V) :
    Prop where
  hab : a ≠ b
  hac : a ≠ c
  haz : a ≠ z
  hbc : b ≠ c
  hbz : b ≠ z
  hcz : c ≠ z
  notExcl : ¬ s088Excluded RF {a, b, c, z}
  forced : s088Forced RF {a, b, c, z} = {a, b, c}
  cycles : s088CycleCover RF {a, b, c} σ
  loop : ¬ RF z z
  ht0 : t0 ∈ ({a, b, c} : Finset V)
  zt0 : ¬ RF z t0 ∨ ¬ RF t0 z
  pins : 2 ≤ (({a, b, c} : Finset V).filter fun t => RF t z).card
  others : ∀ S : Finset V, S ≠ univ → S ≠ {a, b, c, z} →
    s088Excluded RF S ∨ s088Crude RF S ∨ s090SharpLeaves RF (1 / 2) S

/-- The absent pairs: the loop at `z`, the pair `z–t₀`, and the pairs of the cycles. -/
def s111D (RF : V → V → Prop) [DecidableRel RF] (a b c z t0 : V) (σ : Equiv.Perm V) :
    Finset (V × V) :=
  insert (z, z) (insert (s091pair RF z t0) (({a, b, c} : Finset V).image (s088pp RF σ)))

/-- The pins `(t, z)`, `t → z`. -/
def s111Pins (RF : V → V → Prop) [DecidableRel RF] (a b c z : V) : Finset (V × V) :=
  (({a, b, c} : Finset V).filter fun t => RF t z).image fun t => (t, z)

variable {a b c z t0 : V} {σ : Equiv.Perm V}

lemma s111_cyc_mem (H : S111Hyp RF a b c z t0 σ) {x : V} (hx : x ∈ ({a, b, c} : Finset V)) :
    (s088pp RF σ x).1 ∈ ({a, b, c} : Finset V) ∧ (s088pp RF σ x).2 ∈ ({a, b, c} : Finset V) := by
  have hσ := (H.cycles x hx).1
  rcases s088pp_mem RF σ x with h | h <;> rw [h] <;> exact ⟨by assumption, by assumption⟩

lemma s111_z_notMem (H : S111Hyp RF a b c z t0 σ) : z ∉ ({a, b, c} : Finset V) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨H.haz.symm, H.hbz.symm, H.hcz.symm⟩

lemma s111D_spec (H : S111Hyp RF a b c z t0 σ) :
    ∀ cu ∈ s111D RF a b c z t0 σ, cu.1 ∈ ({a, b, c, z} : Finset V) ∧
      cu.2 ∈ ({a, b, c, z} : Finset V) ∧ ¬ RF cu.1 cu.2 := by
  have hsub : ∀ x ∈ ({a, b, c} : Finset V), x ∈ ({a, b, c, z} : Finset V) := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
  intro cu hcu
  rw [s111D, Finset.mem_insert, Finset.mem_insert] at hcu
  rcases hcu with rfl | rfl | hx
  · exact ⟨by simp, by simp, H.loop⟩
  · have ht := hsub _ H.ht0
    refine ⟨?_, ?_, s091pair_absent H.zt0⟩ <;>
      rcases s091pair_mem (RF := RF) z t0 with h | h <;> rw [h] <;>
      first | exact ht | simp
  · obtain ⟨x, hx', rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨h1, h2⟩ := s111_cyc_mem H hx'
    exact ⟨hsub _ h1, hsub _ h2, s088_cp_absent RF H.cycles hx'⟩

omit [Fintype V] in
lemma s111Pins_spec :
    ∀ tu ∈ s111Pins RF a b c z, tu.1 ∈ ({a, b, c, z} : Finset V) ∧
      tu.2 ∈ ({a, b, c, z} : Finset V) ∧ RF tu.1 tu.2 := by
  intro tu htu
  simp only [s111Pins, Finset.mem_image, Finset.mem_filter] at htu
  obtain ⟨t, ⟨ht, htz⟩, rfl⟩ := htu
  refine ⟨?_, by simp, htz⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht ⊢
  tauto

/-- The sum over the absent pairs. -/
lemma s111D_sum (H : S111Hyp RF a b c z t0 σ) (k : V → ℕ) :
    ∑ cu ∈ s111D RF a b c z t0 σ, k cu.1 * k cu.2 =
      k z * k z + k z * k t0 + ∑ x ∈ ({a, b, c} : Finset V), k x * k (σ x) := by
  have hz := s111_z_notMem H
  have hnot : ∀ e : V × V, (e.1 = z ∨ e.2 = z) →
      e ∉ ({a, b, c} : Finset V).image (s088pp RF σ) := by
    intro e he hmem
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hmem
    obtain ⟨h1, h2⟩ := s111_cyc_mem H hx
    rcases he with h | h
    · exact hz (h ▸ h1)
    · exact hz (h ▸ h2)
  have ht0z : t0 ≠ z := fun h => hz (h ▸ H.ht0)
  have h1 : s091pair RF z t0 ∉ ({a, b, c} : Finset V).image (s088pp RF σ) := by
    refine hnot _ ?_
    rcases s091pair_mem (RF := RF) z t0 with h | h <;> rw [h] <;> simp
  have h2 : (z, z) ∉ insert (s091pair RF z t0) (({a, b, c} : Finset V).image (s088pp RF σ)) := by
    rw [Finset.mem_insert, not_or]
    refine ⟨?_, hnot _ (by simp)⟩
    rcases s091pair_mem (RF := RF) z t0 with h | h <;> rw [h] <;>
      simp [Prod.ext_iff, ht0z.symm, ht0z]
  rw [s111D, Finset.sum_insert h2, Finset.sum_insert h1,
    Finset.sum_image (s088_cp_inj RF H.cycles), s091pair_mul]
  simp only [s088pp_mul]
  ring

/-- The product over the pins. -/
lemma s111Pins_prod (f : V → V → ℝ) :
    ∏ tu ∈ s111Pins RF a b c z, f tu.1 tu.2 =
      ∏ t ∈ ({a, b, c} : Finset V).filter (fun t => RF t z), f t z := by
  rw [s111Pins, Finset.prod_image (fun t _ t' _ h => by simpa using h)]

end structure111

/-! ## The seed -/

section seed

/-- The seed sum: `∑_{δ ∈ [1, b]} C(n, δ) 2^{-δ² - δ k₀} w(δ)`, with the pin factor `w`. -/
noncomputable def s111F (n bb k0 : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ δ ∈ Icc 1 bb, (n.choose δ : ℝ) * (1 / 2 : ℝ) ^ (δ * δ + δ * k0) * w δ

/-- One term of the seed: at most `(u 2^{-δ})^δ` with `u = n 2^{-k₀}`, if `0 ≤ w ≤ 1`. -/
lemma s111_term_le (n δ k0 : ℕ) {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    (n.choose δ : ℝ) * (1 / 2 : ℝ) ^ (δ * δ + δ * k0) * w ≤
      ((n : ℝ) * (1 / 2 : ℝ) ^ k0 * (1 / 2 : ℝ) ^ δ) ^ δ := by
  have h1 : (n.choose δ : ℝ) ≤ (n : ℝ) ^ δ := by exact_mod_cast Nat.choose_le_pow n δ
  calc (n.choose δ : ℝ) * (1 / 2 : ℝ) ^ (δ * δ + δ * k0) * w
      ≤ (n : ℝ) ^ δ * (1 / 2 : ℝ) ^ (δ * δ + δ * k0) * 1 := by gcongr
    _ = _ := by ring

/-- `(u 2^{-δ})^δ ≤ e^{(log τ)²/(4 log 2)}` for `0 < u ≤ τ`, `τ ≥ 1`. -/
lemma s111_pow_le_quasi {u τ : ℝ} (hu : 0 < u) (huτ : u ≤ τ) (hτ : 1 ≤ τ) (δ : ℕ) :
    (u * (1 / 2 : ℝ) ^ δ) ^ δ ≤ Real.exp (Real.log τ ^ 2 / (4 * Real.log 2)) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hE : 1 ≤ Real.exp (Real.log τ ^ 2 / (4 * Real.log 2)) := Real.one_le_exp (by positivity)
  rcases le_or_gt u 1 with h | h
  · calc (u * (1 / 2 : ℝ) ^ δ) ^ δ ≤ 1 := pow_le_one₀ (by positivity) (by
          have : (1 / 2 : ℝ) ^ δ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          nlinarith)
      _ ≤ _ := hE
  · have hlu : 0 < Real.log u := Real.log_pos h
    have hlτ : Real.log u ≤ Real.log τ := Real.log_le_log hu huτ
    have heq : (u * (1 / 2 : ℝ) ^ δ) ^ δ =
        Real.exp (δ * Real.log u - (δ : ℝ) ^ 2 * Real.log 2) := by
      rw [show (δ : ℝ) * Real.log u - (δ : ℝ) ^ 2 * Real.log 2 =
        (δ : ℝ) * (Real.log u + δ * Real.log (1 / 2)) by
          rw [one_div, Real.log_inv]; ring, Real.exp_natCast_mul, Real.exp_add,
        Real.exp_log hu, Real.exp_natCast_mul, Real.exp_log (by norm_num)]
    rw [heq]
    refine Real.exp_le_exp.2 ?_
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (Real.log u - 2 * δ * Real.log 2), sq_nonneg (Real.log τ),
      mul_le_mul hlτ hlτ hlu.le (by linarith)]

/-- **The seed, globally**: `F ≤ b e^{(log τ)²/(4 log 2)}` if `n 2^{-k₀} ≤ τ`, `0 ≤ w ≤ 1`. -/
lemma s111F_global {n bb k0 : ℕ} (hn : 1 ≤ n) {w : ℕ → ℝ} (hw0 : ∀ δ, 0 ≤ w δ)
    (hw1 : ∀ δ, w δ ≤ 1) {τ : ℝ} (hτ : 1 ≤ τ) (hu : (n : ℝ) * (1 / 2 : ℝ) ^ k0 ≤ τ) :
    s111F n bb k0 w ≤ bb * Real.exp (Real.log τ ^ 2 / (4 * Real.log 2)) := by
  have hu0 : 0 < (n : ℝ) * (1 / 2 : ℝ) ^ k0 := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  calc s111F n bb k0 w ≤ ∑ _δ ∈ Icc 1 bb, Real.exp (Real.log τ ^ 2 / (4 * Real.log 2)) :=
        Finset.sum_le_sum fun δ _ => (s111_term_le n δ k0 (hw0 δ) (hw1 δ)).trans
          (s111_pow_le_quasi hu0 hu hτ δ)
    _ = _ := by simp

/-- **The seed in the window**: if `u = n 2^{-k₀} ≤ 2L`, `L/2 ≤ K₁`, `L ≥ 1` and
`w δ ≤ e^{-2K₁ 2^{-δ}}`, then `F ≤ 8L + 1`. -/
lemma s111F_window {n bb k0 K1 : ℕ} {L : ℝ} (hL : 1 ≤ L) (hK1 : L / 2 ≤ K1)
    (hu : (n : ℝ) * (1 / 2 : ℝ) ^ k0 ≤ 2 * L) {w : ℕ → ℝ} (hw0 : ∀ δ, 0 ≤ w δ)
    (hw1 : ∀ δ, w δ ≤ 1) (hw : ∀ δ, w δ ≤ Real.exp (-(2 * K1 * (1 / 2 : ℝ) ^ δ))) :
    s111F n bb k0 w ≤ 8 * L + 1 := by
  set u := (n : ℝ) * (1 / 2 : ℝ) ^ k0 with hudef
  have hu0 : 0 ≤ u := by positivity
  have hK1pos : (0 : ℝ) < K1 := by linarith
  -- the threshold `m`: the least with `4L ≤ 2^m`
  have hex : ∃ m : ℕ, 4 * L ≤ (2 : ℝ) ^ m := pow_unbounded_of_one_lt _ (by norm_num) |>.imp
    fun m h => h.le
  classical
  set m := Nat.find hex with hm
  have hm1 : 4 * L ≤ (2 : ℝ) ^ m := Nat.find_spec hex
  have hm2 : (2 : ℝ) ^ m ≤ 8 * L := by
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · rw [h0] at hm1; norm_num at hm1; linarith
    · have := Nat.find_min hex (show m - 1 < m by omega)
      push Not at this
      have h2 : (2 : ℝ) ^ m = 2 * 2 ^ (m - 1) := by
        rw [← pow_succ']; congr 1; omega
      linarith
  -- the terms
  have hT1 : ∀ δ, (n.choose δ : ℝ) * (1 / 2 : ℝ) ^ (δ * δ + δ * k0) * w δ ≤
      (u * (1 / 2 : ℝ) ^ δ) ^ δ := fun δ => s111_term_le n δ k0 (hw0 δ) (hw1 δ)
  have hT2 : ∀ δ, 1 ≤ δ → (n.choose δ : ℝ) * (1 / 2 : ℝ) ^ (δ * δ + δ * k0) * w δ ≤
      2 ^ δ := by
    intro δ hδ
    set y := 2 * K1 * (1 / 2 : ℝ) ^ δ with hy
    have hy0 : 0 < y := by positivity
    have h1 : (n.choose δ : ℝ) ≤ (n : ℝ) ^ δ / δ ! := s091_choose_le n δ
    have hr : u / (2 * K1) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have hpi := s091pi_le_one hy0.le δ
    calc (n.choose δ : ℝ) * (1 / 2 : ℝ) ^ (δ * δ + δ * k0) * w δ
        ≤ (n : ℝ) ^ δ / δ ! * (1 / 2 : ℝ) ^ (δ * δ + δ * k0) * Real.exp (-y) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h1 (by positivity)) (hw δ) (hw0 δ)
            (by positivity)
      _ = (u / (2 * K1)) ^ δ * s091pi y δ := by
          have hk : (u / (2 * K1)) ^ δ * y ^ δ = (u * (1 / 2 : ℝ) ^ δ) ^ δ := by
            rw [← mul_pow]; congr 1; rw [hy]; field_simp
          have hk2 : (u * (1 / 2 : ℝ) ^ δ) ^ δ = (n : ℝ) ^ δ * (1 / 2 : ℝ) ^ (δ * δ + δ * k0) := by
            rw [hudef]; ring
          unfold s091pi
          calc (n : ℝ) ^ δ / δ ! * (1 / 2 : ℝ) ^ (δ * δ + δ * k0) * Real.exp (-y)
              = ((u / (2 * K1)) ^ δ * y ^ δ) * Real.exp (-y) / δ ! := by
                rw [hk, hk2]; ring
            _ = _ := by ring
      _ ≤ 2 ^ δ * 1 := mul_le_mul (pow_le_pow_left₀ (by positivity) hr δ) hpi
          (s091pi_nonneg hy0.le δ) (by positivity)
      _ = 2 ^ δ := mul_one _
  unfold s111F
  rw [← Finset.sum_filter_add_sum_filter_not (Icc 1 bb) (fun δ => δ < m)]
  refine add_le_add ?_ ?_
  · calc _ ≤ ∑ δ ∈ (Icc 1 bb).filter (fun δ => δ < m), (2 : ℝ) ^ δ :=
          Finset.sum_le_sum fun δ hδ => hT2 δ (Finset.mem_Icc.1 (Finset.mem_filter.1 hδ).1).1
      _ ≤ ∑ δ ∈ range m, (2 : ℝ) ^ δ := Finset.sum_le_sum_of_subset_of_nonneg
          (fun δ hδ => Finset.mem_range.2 (Finset.mem_filter.1 hδ).2) (fun _ _ _ => by positivity)
      _ ≤ 2 ^ m := by
          rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]; norm_num
      _ ≤ 8 * L := hm2
  · calc _ ≤ ∑ δ ∈ (Icc 1 bb).filter (fun δ => ¬ δ < m), (1 / 2 : ℝ) ^ δ := by
          refine Finset.sum_le_sum fun δ hδ => (hT1 δ).trans ?_
          obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hδ
          push Not at h2
          refine pow_le_pow_left₀ (by positivity) ?_ δ
          have : (2 : ℝ) ^ m ≤ 2 ^ δ := pow_le_pow_right₀ (by norm_num) h2
          have hδ' : (1 / 2 : ℝ) ^ δ = 1 / 2 ^ δ := by rw [one_div_pow]
          rw [hδ', ← div_eq_mul_one_div, div_le_iff₀ (by positivity)]
          nlinarith
      _ ≤ (1 / 2 : ℝ) ^ 1 / (1 - 1 / 2) := s091_geom_le _ 1
          (fun δ hδ => (Finset.mem_Icc.1 (Finset.mem_filter.1 hδ).1).1) (by norm_num)
          (by norm_num)
      _ = 1 := by norm_num

end seed

/-! ## The core and one point of the sum -/

section point

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The core: `∏_{x ∈ R₀} C(n, k_x) · 2^{-∑ k_x k_{σx}} · ∏ e^{-u_{k_x}}`. -/
noncomputable def s111Core (n : ℕ) (R0 : Finset V) (σ : Equiv.Perm V) (k : V → ℕ) : ℝ :=
  (∏ x ∈ R0, (n.choose (k x) : ℝ)) * (1 / 2 : ℝ) ^ (∑ x ∈ R0, k x * k (σ x)) *
    ∏ x ∈ R0, Real.exp (-(n * (1 / 2 : ℝ) ^ k x))

omit [Fintype V] in
lemma s111Core_le (n : ℕ) (R0 : Finset V) (σ : Equiv.Perm V) (hσ : ∀ x ∈ R0, σ x ∈ R0)
    (k : V → ℕ) :
    s111Core n R0 σ k ≤ ∏ x ∈ R0, s091pi ((n : ℝ) * (1 / 2 : ℝ) ^ k (σ x)) (k x) := by
  have hE : ∏ x ∈ R0, Real.exp (-(n * (1 / 2 : ℝ) ^ k x)) =
      ∏ x ∈ R0, Real.exp (-(n * (1 / 2 : ℝ) ^ k (σ x))) := by
    rw [← Real.exp_sum, ← Real.exp_sum,
      s087_sum_perm R0 σ hσ (fun x => -(n * (1 / 2 : ℝ) ^ k x))]
  unfold s111Core
  rw [hE, ← Finset.prod_pow_eq_pow_sum]
  calc (∏ x ∈ R0, (n.choose (k x) : ℝ)) * (∏ x ∈ R0, (1 / 2 : ℝ) ^ (k x * k (σ x))) *
        ∏ x ∈ R0, Real.exp (-(n * (1 / 2 : ℝ) ^ k (σ x)))
      ≤ (∏ x ∈ R0, ((n : ℝ) ^ k x / (k x) !)) * (∏ x ∈ R0, (1 / 2 : ℝ) ^ (k x * k (σ x))) *
        ∏ x ∈ R0, Real.exp (-(n * (1 / 2 : ℝ) ^ k (σ x))) := by
        gcongr with x hx
        exact s091_choose_le n (k x)
    _ = _ := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun x _ => ?_
        unfold s091pi
        rw [mul_pow, ← pow_mul]
        ring

omit [Fintype V] in
/-- A preimage under `σ` in `R₀`. -/
lemma s111_preimage {R0 : Finset V} {σ : Equiv.Perm V} (hσ : ∀ x ∈ R0, σ x ∈ R0) {x : V}
    (hx : x ∈ R0) : ∃ y ∈ R0, σ y = x := by
  have hmap : R0.map σ.toEmbedding = R0 := Finset.eq_of_subset_of_card_le
    (fun y hy => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hy
      exact hσ x hx) (by simp)
  rw [← hmap] at hx
  obtain ⟨y, hy, h⟩ := Finset.mem_map.1 hx
  exact ⟨y, hy, h⟩

omit [Fintype V] in
/-- A product of factors in `[0, 1]` is at most any one of them. -/
lemma s111_prod_le_one_factor {R0 : Finset V} (f : V → ℝ) (h0 : ∀ x ∈ R0, 0 ≤ f x)
    (h1 : ∀ x ∈ R0, f x ≤ 1) {y : V} (hy : y ∈ R0) : ∏ x ∈ R0, f x ≤ f y := by
  rw [← Finset.mul_prod_erase R0 f hy]
  have : ∏ x ∈ R0.erase y, f x ≤ 1 :=
    Finset.prod_le_one₀ (fun x hx => h0 x (Finset.mem_of_mem_erase hx))
      (fun x hx => h1 x (Finset.mem_of_mem_erase hx))
  have := mul_le_mul_of_nonneg_left this (h0 y hy)
  linarith

/-- **One point of the sum over the core sizes.** -/
lemma s111_point {n bb K K1 : ℕ} {L τ : ℝ} (hn : 1 ≤ n) (R0 : Finset V) (σ : Equiv.Perm V)
    (hσ : ∀ x ∈ R0, σ x ∈ R0) (hcard : R0.card = 3) {t0 : V} (ht0 : t0 ∈ R0) (k : V → ℕ)
    (hk : ∀ x ∈ R0, K1 ≤ k x) (hL : 1 ≤ L) (hK1 : L / 2 ≤ K1)
    (huK1 : L ≤ (n : ℝ) * (1 / 2 : ℝ) ^ K) (huK2 : (n : ℝ) * (1 / 2 : ℝ) ^ K ≤ 2 * L)
    (hKL : (K : ℝ) + 4 ≤ L) (hτ : (n : ℝ) * (1 / 2 : ℝ) ^ K1 ≤ τ) (hτ1 : 1 ≤ τ)
    {w : ℕ → ℝ} (hw0 : ∀ δ, 0 ≤ w δ) (hw1 : ∀ δ, w δ ≤ 1)
    (hw : ∀ δ, w δ ≤ Real.exp (-(2 * K1 * (1 / 2 : ℝ) ^ δ))) :
    s111Core n R0 σ k * s111F n bb (k t0) w ≤
      ((1 / 2 : ℝ) ^ K1 + Real.exp (-(K1 : ℝ) / 4)) *
          (bb * Real.exp (Real.log τ ^ 2 / (4 * Real.log 2))) +
        (if ∀ x ∈ R0, k x ≤ K + 4 then (1 / √(2 * Real.pi * K1)) ^ 3 * (8 * L + 1) else 0) := by
  set Q := bb * Real.exp (Real.log τ ^ 2 / (4 * Real.log 2)) with hQ
  set u : ℕ → ℝ := fun x => (n : ℝ) * (1 / 2 : ℝ) ^ x with hu
  have hu0 : ∀ x, 0 ≤ u x := fun x => by simp only [hu]; positivity
  have hK1pos : (0 : ℝ) < K1 := by linarith
  have hK11 : 1 ≤ K1 := by
    by_contra h; push Not at h; have : K1 = 0 := by omega
    rw [this] at hK1pos; simp at hK1pos
  have hcore := s111Core_le n R0 σ hσ k
  have hpi0 : ∀ x ∈ R0, 0 ≤ s091pi (u (k (σ x))) (k x) := fun x _ => s091pi_nonneg (hu0 _) _
  have hpi1 : ∀ x ∈ R0, s091pi (u (k (σ x))) (k x) ≤ 1 := fun x _ => s091pi_le_one (hu0 _) _
  have hcore0 : 0 ≤ s111Core n R0 σ k := by unfold s111Core; positivity
  have hF0 : 0 ≤ s111F n bb (k t0) w := Finset.sum_nonneg fun δ _ => by
    have := hw0 δ; positivity
  -- the global bound of the seed
  have hFg : s111F n bb (k t0) w ≤ Q := by
    refine s111F_global hn hw0 hw1 hτ1 (le_trans ?_ hτ)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (hk t0 ht0)) (by positivity)
  have hQ0 : 0 ≤ Q := le_trans hF0 hFg
  have hind0 : 0 ≤ (if ∀ x ∈ R0, k x ≤ K + 4 then (1 / √(2 * Real.pi * K1)) ^ 3 *
      (8 * L + 1) else 0) := by split_ifs <;> positivity
  have htiny : ∀ ε : ℝ, s111Core n R0 σ k ≤ ε → ε ≤ (1 / 2 : ℝ) ^ K1 +
      Real.exp (-(K1 : ℝ) / 4) → s111Core n R0 σ k * s111F n bb (k t0) w ≤
        ((1 / 2 : ℝ) ^ K1 + Real.exp (-(K1 : ℝ) / 4)) * Q + (if ∀ x ∈ R0, k x ≤ K + 4 then
          (1 / √(2 * Real.pi * K1)) ^ 3 * (8 * L + 1) else 0) := by
    intro ε h1 h2
    have := mul_le_mul (h1.trans h2) hFg hF0 (by positivity)
    linarith
  by_cases hA : ∃ x ∈ R0, K + 5 ≤ k x
  · -- a large cluster
    obtain ⟨x, hx, hkx⟩ := hA
    obtain ⟨y, hy, rfl⟩ := s111_preimage hσ hx
    refine htiny _ (hcore.trans (s111_prod_le_one_factor _ hpi0 hpi1 hy)) ?_
    have hky := hk y hy
    have h1 : s091pi (u (k (σ y))) (k y) ≤ (1 / 2 : ℝ) ^ k y := by
      refine s091pi_le_half (hu0 _) (by omega) ?_
      have h6 : u (k (σ y)) ≤ (n : ℝ) * (1 / 2 : ℝ) ^ K * (1 / 2) ^ 5 := by
        simp only [hu]
        rw [mul_assoc, ← pow_add]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
          (by omega)) (by positivity)
      have : (K1 : ℝ) ≤ k y := by exact_mod_cast hky
      nlinarith
    have h2 : (1 / 2 : ℝ) ^ k y ≤ (1 / 2) ^ K1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hky
    have h3 : 0 ≤ Real.exp (-(K1 : ℝ) / 4) := (Real.exp_pos _).le
    linarith
  push Not at hA
  by_cases hB : k t0 + 1 ≤ K
  · -- the cluster of `t₀` is small
    obtain ⟨y, hy, hyt⟩ := s111_preimage hσ ht0
    refine htiny _ (hcore.trans (s111_prod_le_one_factor _ hpi0 hpi1 hy)) ?_
    have hky := hk y hy
    have hky2 := hA y hy
    have h1 : s091pi (u (k (σ y))) (k y) ≤ Real.exp (-(k y : ℝ) / 4) := by
      refine s091pi_le_ratio (by omega) ?_
      rw [hyt]
      have h2 : 2 * ((n : ℝ) * (1 / 2 : ℝ) ^ K) ≤ u (k t0) := by
        simp only [hu]
        have : (1 / 2 : ℝ) ^ K = (1 / 2) ^ (K - k t0) * (1 / 2) ^ k t0 := by
          rw [← pow_add]; congr 1; omega
        have h3 : (1 / 2 : ℝ) ^ (K - k t0) ≤ 1 / 2 := by
          calc (1 / 2 : ℝ) ^ (K - k t0) ≤ (1 / 2) ^ 1 :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            _ = 1 / 2 := by norm_num
        rw [this]
        have : 0 ≤ (n : ℝ) * (1 / 2 : ℝ) ^ k t0 := by positivity
        nlinarith
      have : (k y : ℝ) ≤ K + 4 := by exact_mod_cast (show k y ≤ K + 4 by omega)
      nlinarith
    have h2 : Real.exp (-(k y : ℝ) / 4) ≤ Real.exp (-(K1 : ℝ) / 4) := Real.exp_le_exp.2 (by
      have : (K1 : ℝ) ≤ k y := by exact_mod_cast hky
      linarith)
    have h3 : 0 ≤ (1 / 2 : ℝ) ^ K1 := by positivity
    linarith
  · -- inside the window
    push Not at hB
    have hall : ∀ x ∈ R0, k x ≤ K + 4 := fun x hx => by have := hA x hx; omega
    rw [if_pos hall]
    have hC : s111Core n R0 σ k ≤ (1 / √(2 * Real.pi * K1)) ^ 3 := by
      refine hcore.trans ?_
      calc ∏ x ∈ R0, s091pi (u (k (σ x))) (k x) ≤ ∏ _x ∈ R0, 1 / √(2 * Real.pi * K1) := by
            refine Finset.prod_le_prod₀ hpi0 fun x hx => ?_
            have hkx := hk x hx
            refine (s091pi_le_stirling (hu0 _) (by omega)).trans ?_
            have : (K1 : ℝ) ≤ k x := by exact_mod_cast hkx
            gcongr ?_ / √?_
            · exact le_refl _
            · nlinarith [Real.pi_pos]
        _ = _ := by rw [Finset.prod_const, hcard]
    have hFw : s111F n bb (k t0) w ≤ 8 * L + 1 := by
      refine s111F_window hL hK1 ?_ hw0 hw1 hw
      refine le_trans ?_ huK2
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (by omega)) (by positivity)
    have := mul_le_mul hC hFw hF0 (by positivity)
    have h0 : 0 ≤ ((1 / 2 : ℝ) ^ K1 + Real.exp (-(K1 : ℝ) / 4)) * Q := by positivity
    linarith

end point

/-! ## The set `S₀`: from configurations to the sums -/

section main111

variable {V : Type*} [Fintype V] [DecidableEq V] {RF : V → V → Prop} [DecidableRel RF]
variable {a b c z t0 : V} {σ : Equiv.Perm V}

/-- The family of sizes with the four given values. -/
def s111k (a b c z : V) (α β γ δ : ℕ) : V → ℕ := fun v =>
  if v = a then α else if v = b then β else if v = c then γ else if v = z then δ else 0

/-- The pin factor. -/
noncomputable def s111w (RF : V → V → Prop) [DecidableRel RF] (a b c z : V) (k : V → ℕ)
    (δ : ℕ) : ℝ :=
  ∏ t ∈ ({a, b, c} : Finset V).filter (fun t => RF t z), (1 - (1 / 2 : ℝ) ^ δ) ^ k t

lemma s111w_bounds (H : S111Hyp RF a b c z t0 σ) {K1 : ℕ} (k : V → ℕ)
    (hk : ∀ x ∈ ({a, b, c} : Finset V), K1 ≤ k x) (δ : ℕ) :
    0 ≤ s111w RF a b c z k δ ∧ s111w RF a b c z k δ ≤ 1 ∧
      s111w RF a b c z k δ ≤ Real.exp (-(2 * K1 * (1 / 2 : ℝ) ^ δ)) := by
  set x := (1 / 2 : ℝ) ^ δ with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  set Pn := ({a, b, c} : Finset V).filter (fun t => RF t z)
  have hf0 : ∀ t ∈ Pn, 0 ≤ (1 - x) ^ k t := fun t _ => pow_nonneg (by linarith) _
  have hf1 : ∀ t ∈ Pn, (1 - x) ^ k t ≤ 1 := fun t _ => pow_le_one₀ (by linarith) (by linarith)
  refine ⟨Finset.prod_nonneg hf0, Finset.prod_le_one₀ hf0 hf1, ?_⟩
  obtain ⟨P2, hP2, hP2c⟩ := Finset.exists_subset_card_eq H.pins
  unfold s111w
  rw [← Finset.prod_sdiff hP2]
  have h1 : ∏ t ∈ Pn \ P2, (1 - x) ^ k t ≤ 1 :=
    Finset.prod_le_one₀ (fun t ht => hf0 t (Finset.mem_sdiff.1 ht).1)
      (fun t ht => hf1 t (Finset.mem_sdiff.1 ht).1)
  have h2 : ∏ t ∈ P2, (1 - x) ^ k t ≤ ∏ _t ∈ P2, Real.exp (-x) ^ K1 := by
    refine Finset.prod_le_prod₀ (fun t ht => hf0 t (hP2 ht)) fun t ht => ?_
    have hkt := hk t (Finset.mem_filter.1 (hP2 ht)).1
    calc (1 - x) ^ k t ≤ (1 - x) ^ K1 := pow_le_pow_of_le_one (by linarith) (by linarith) hkt
      _ ≤ Real.exp (-x) ^ K1 := pow_le_pow_left₀ (by linarith)
          (by linarith [Real.add_one_le_exp (-x)]) K1
  have h3 : ∏ _t ∈ P2, Real.exp (-x) ^ K1 = Real.exp (-(2 * K1 * x)) := by
    rw [Finset.prod_const, hP2c, ← pow_mul, ← Real.exp_natCast_mul]; push_cast; ring_nf
  have h0 : 0 ≤ ∏ t ∈ P2, (1 - x) ^ k t := Finset.prod_nonneg fun t ht => hf0 t (hP2 ht)
  calc (∏ t ∈ Pn \ P2, (1 - x) ^ k t) * ∏ t ∈ P2, (1 - x) ^ k t
      ≤ 1 * ∏ t ∈ P2, (1 - x) ^ k t := mul_le_mul_of_nonneg_right h1 h0
    _ ≤ _ := by rw [one_mul, ← h3]; exact h2

omit [Fintype V] [DecidableRel RF] in
lemma s111Core_congr (R0 : Finset V) (hσ : ∀ x ∈ R0, σ x ∈ R0) (n : ℕ) {k k' : V → ℕ}
    (h : ∀ x ∈ R0, k x = k' x) : s111Core n R0 σ k = s111Core n R0 σ k' := by
  have e1 : ∏ x ∈ R0, (n.choose (k x) : ℝ) = ∏ x ∈ R0, (n.choose (k' x) : ℝ) :=
    Finset.prod_congr rfl fun x hx => by rw [h x hx]
  have e2 : ∑ x ∈ R0, k x * k (σ x) = ∑ x ∈ R0, k' x * k' (σ x) :=
    Finset.sum_congr rfl fun x hx => by rw [h x hx, h (σ x) (hσ x hx)]
  have e3 : ∏ x ∈ R0, Real.exp (-(n * (1 / 2 : ℝ) ^ k x)) =
      ∏ x ∈ R0, Real.exp (-(n * (1 / 2 : ℝ) ^ k' x)) :=
    Finset.prod_congr rfl fun x hx => by rw [h x hx]
  unfold s111Core
  rw [e1, e2, e3]

/-- One configuration: `∏ C(n, k_t) · 2W(k) = 2 · Core(k) · (the seed term of `k_z`)`. -/
lemma s111_pt (H : S111Hyp RF a b c z t0 σ) (n : ℕ) (k : V → ℕ)
    (hk0 : ∀ t, t ∉ ({a, b, c, z} : Finset V) → k t = 0) :
    (∏ t, (n.choose (k t) : ℝ)) *
        (2 * s091W (1 / 2) n {a, b, c} (s111D RF a b c z t0 σ) (s111Pins RF a b c z) k) =
      2 * s111Core n {a, b, c} σ k * ((n.choose (k z) : ℝ) *
        (1 / 2 : ℝ) ^ (k z * k z + k z * k t0) * s111w RF a b c z k (k z)) := by
  have hhalf : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  rw [s091_prod4 H.hab H.hac H.haz H.hbc H.hbz H.hcz (fun x => (n.choose x : ℝ)) (by simp) k hk0]
  unfold s091W s111Core s111w
  rw [hhalf, s111D_sum H, s111Pins_prod (fun t u => (1 - (1 / 2 : ℝ) ^ k u) ^ k t), pow_add]
  simp only [Finset.prod_insert (show a ∉ ({b, c} : Finset V) by simp [H.hab, H.hac]),
    Finset.prod_insert (show b ∉ ({c} : Finset V) by simp [H.hbc]), Finset.prod_singleton]
  ring

lemma s111k_eval (H : S111Hyp RF a b c z t0 σ) (α β γ δ : ℕ) :
    s111k a b c z α β γ δ a = α ∧ s111k a b c z α β γ δ b = β ∧
      s111k a b c z α β γ δ c = γ ∧ s111k a b c z α β γ δ z = δ := by
  have := H.hab; have := H.hac; have := H.haz; have := H.hbc; have := H.hbz; have := H.hcz
  simp only [s111k]
  refine ⟨by simp, by simp [Ne.symm H.hab], by simp [Ne.symm H.hac, Ne.symm H.hbc],
    by simp [Ne.symm H.haz, Ne.symm H.hbz, Ne.symm H.hcz]⟩

lemma s111k_zero (a b c z : V) (α β γ δ : ℕ) :
    ∀ t, t ∉ ({a, b, c, z} : Finset V) → s111k a b c z α β γ δ t = 0 := by
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
  simp [s111k, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2]

lemma s111k_R0 (H : S111Hyp RF a b c z t0 σ) (α β γ δ δ' : ℕ) :
    ∀ x ∈ ({a, b, c} : Finset V), s111k a b c z α β γ δ x = s111k a b c z α β γ δ' x := by
  intro x hx
  have hxz : x ≠ z := fun h => s111_z_notMem H (h ▸ hx)
  simp [s111k, hxz]

/-- The summand of the box sum for `S₀`. -/
noncomputable def s111Fk (RF : V → V → Prop) [DecidableRel RF] (a b c z t0 : V)
    (σ : Equiv.Perm V) (n : ℕ) (k : V → ℕ) : ℝ :=
  (∏ t, (n.choose (k t) : ℝ)) *
    (2 * s091W (1 / 2) n {a, b, c} (s111D RF a b c z t0 σ) (s111Pins RF a b c z) k)

/-- **The sum over the sizes** for `S₀`. -/
lemma s111_sum (H : S111Hyp RF a b c z t0 σ) {n bb K K1 : ℕ} {L τ : ℝ} (hn : 1 ≤ n)
    (hL : 1 ≤ L) (hK1 : L / 2 ≤ K1)
    (huK1 : L ≤ (n : ℝ) * (1 / 2 : ℝ) ^ K) (huK2 : (n : ℝ) * (1 / 2 : ℝ) ^ K ≤ 2 * L)
    (hKL : (K : ℝ) + 4 ≤ L) (hτ : (n : ℝ) * (1 / 2 : ℝ) ^ K1 ≤ τ) (hτ1 : 1 ≤ τ) :
    ∑ α ∈ Icc K1 bb, ∑ β ∈ Icc K1 bb, ∑ γ ∈ Icc K1 bb, ∑ δ ∈ Icc 1 bb,
        s111Fk RF a b c z t0 σ n (s111k a b c z α β γ δ) ≤
      2 * ((bb : ℝ) ^ 3 * (((1 / 2 : ℝ) ^ K1 + Real.exp (-(K1 : ℝ) / 4)) *
          (bb * Real.exp (Real.log τ ^ 2 / (4 * Real.log 2)))) +
        ((K + 5 - K1 : ℕ) : ℝ) ^ 3 * ((1 / √(2 * Real.pi * K1)) ^ 3 * (8 * L + 1))) := by
  set T := ((1 / 2 : ℝ) ^ K1 + Real.exp (-(K1 : ℝ) / 4)) *
    (bb * Real.exp (Real.log τ ^ 2 / (4 * Real.log 2))) with hT
  set CW := (1 / √(2 * Real.pi * K1)) ^ 3 * (8 * L + 1) with hCW
  have hT0 : 0 ≤ T := by positivity
  have hCW0 : 0 ≤ CW := by have : (0 : ℝ) ≤ 8 * L + 1 := by linarith
                           positivity
  set R0 : Finset V := {a, b, c}
  have hσ : ∀ x ∈ R0, σ x ∈ R0 := fun x hx => (H.cycles x hx).1
  have hcard : R0.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [H.hab, H.hac]),
      Finset.card_insert_of_notMem (by simp [H.hbc]), Finset.card_singleton]
  set ind : ℕ → ℝ := fun x => if x ≤ K + 4 then 1 else 0 with hind
  have hind0 : ∀ x, 0 ≤ ind x := fun x => by simp only [hind]; split_ifs <;> norm_num
  have hone : ∀ α ∈ Icc K1 bb, ∀ β ∈ Icc K1 bb, ∀ γ ∈ Icc K1 bb,
      ∑ δ ∈ Icc 1 bb, s111Fk RF a b c z t0 σ n (s111k a b c z α β γ δ) ≤
        2 * (T + ind α * ind β * ind γ * CW) := by
    intro α hα β hβ γ hγ
    set k0 := s111k a b c z α β γ 0 with hk0
    obtain ⟨e1, e2, e3, -⟩ := s111k_eval H α β γ 0
    rw [← hk0] at e1 e2 e3
    have hk : ∀ x ∈ R0, K1 ≤ k0 x := by
      intro x hx
      simp only [R0, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with h | h | h <;> rw [h]
      · rw [e1]; exact (Finset.mem_Icc.1 hα).1
      · rw [e2]; exact (Finset.mem_Icc.1 hβ).1
      · rw [e3]; exact (Finset.mem_Icc.1 hγ).1
    have hw := s111w_bounds H k0 hk
    have hpt := s111_point hn R0 σ hσ hcard H.ht0 k0 hk hL hK1 huK1 huK2 hKL hτ hτ1
      (fun δ => (hw δ).1) (fun δ => (hw δ).2.1) (fun δ => (hw δ).2.2) (bb := bb)
    have heq : ∑ δ ∈ Icc 1 bb, s111Fk RF a b c z t0 σ n (s111k a b c z α β γ δ) =
        2 * (s111Core n R0 σ k0 * s111F n bb (k0 t0) (s111w RF a b c z k0)) := by
      unfold s111F
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun δ _ => ?_
      have hR := s111k_R0 H α β γ δ 0
      rw [s111Fk, s111_pt H n _ (s111k_zero a b c z α β γ δ),
        s111Core_congr R0 hσ n hR, (s111k_eval H α β γ δ).2.2.2, hR t0 H.ht0]
      have hw' : s111w RF a b c z (s111k a b c z α β γ δ) δ = s111w RF a b c z k0 δ := by
        unfold s111w
        exact Finset.prod_congr rfl fun t ht => by rw [hR t (Finset.mem_filter.1 ht).1]
      rw [hw']
      ring
    rw [heq]
    refine mul_le_mul_of_nonneg_left (hpt.trans (add_le_add le_rfl ?_)) (by norm_num)
    split_ifs with hall
    · have ha := hall a (by simp [R0])
      have hb := hall b (by simp [R0])
      have hc := hall c (by simp [R0])
      rw [e1] at ha; rw [e2] at hb; rw [e3] at hc
      simp [hind, ha, hb, hc, hCW]
    · exact mul_nonneg (mul_nonneg (mul_nonneg (hind0 _) (hind0 _)) (hind0 _)) hCW0
  have hsumind : ∑ α ∈ Icc K1 bb, ind α ≤ ((K + 5 - K1 : ℕ) : ℝ) := by
    calc ∑ α ∈ Icc K1 bb, ind α = (((Icc K1 bb).filter (fun x => x ≤ K + 4)).card : ℝ) := by
          rw [Finset.card_filter]; push_cast; rfl
      _ ≤ ((K + 5 - K1 : ℕ) : ℝ) := by
          have : ((Icc K1 bb).filter (fun x => x ≤ K + 4)).card ≤ K + 5 - K1 := by
            calc _ ≤ (Icc K1 (K + 4)).card := Finset.card_le_card fun x hx => by
                  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
                  exact Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 h1).1, h2⟩
              _ = K + 5 - K1 := by simp
          exact_mod_cast this
  have hK11 : 1 ≤ K1 := by
    have : (1 : ℝ) / 2 ≤ K1 := by linarith
    by_contra h; push Not at h
    have : K1 = 0 := by omega
    subst this; norm_num at *
  have hcard' : ((Icc K1 bb).card : ℝ) ≤ bb := by
    have : (Icc K1 bb).card ≤ bb := by simp; omega
    exact_mod_cast this
  have hS0 : 0 ≤ ∑ α ∈ Icc K1 bb, ind α := Finset.sum_nonneg fun x _ => hind0 x
  calc _ ≤ ∑ α ∈ Icc K1 bb, ∑ β ∈ Icc K1 bb, ∑ γ ∈ Icc K1 bb,
        2 * (T + ind α * ind β * ind γ * CW) :=
        Finset.sum_le_sum fun α hα => Finset.sum_le_sum fun β hβ =>
          Finset.sum_le_sum fun γ hγ => hone α hα β hβ γ hγ
    _ = 2 * (((Icc K1 bb).card : ℝ) ^ 3 * T + (∑ α ∈ Icc K1 bb, ind α) ^ 3 * CW) := by
        have key : ∑ α ∈ Icc K1 bb, ∑ β ∈ Icc K1 bb, ∑ γ ∈ Icc K1 bb,
            ind α * ind β * ind γ * CW = (∑ α ∈ Icc K1 bb, ind α) ^ 3 * CW := by
          simp only [pow_three, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
            Finset.sum_congr rfl fun γ _ => by ring
        have key2 : ∑ α ∈ Icc K1 bb, ∑ β ∈ Icc K1 bb, ∑ γ ∈ Icc K1 bb,
            2 * (ind α * ind β * ind γ * CW) = 2 * ((∑ α ∈ Icc K1 bb, ind α) ^ 3 * CW) := by
          rw [← key, Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [Finset.mul_sum]
        simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        rw [key2]; ring
    _ ≤ _ := by
        gcongr

/-- **The bound of Theorem 111 for `S₀`** as a function of `L = log₂ n`. -/
noncomputable def s111F111 (M : ℕ) (L : ℝ) : ℝ :=
  Real.exp (-(Real.log 2 * L)) +
  2 * (s088bmax (1 / 2) M L ^ 3 * ((Real.exp (-(Real.log 2 / 2 * L)) + Real.exp (-(1 / 8 * L))) *
      (s088bmax (1 / 2) M L * Real.exp (Real.log (s091τm M L) ^ 2 / (4 * Real.log 2)))) +
    (5 + Real.log (s091τm M L) / Real.log 2) ^ 3 * ((1 / √(Real.pi * L)) ^ 3 * (8 * L + 1)))

omit [Fintype V] [DecidableEq V] [DecidableRel RF] in
lemma s111F111_tendsto {M : ℕ} (hM : 1 ≤ M) : Tendsto (s111F111 M) atTop (𝓝 0) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcτ := s091cτ_pos hM
  set cτ := s088cτ (1 / 2) M
  set cb := 4 * (s088c1 (1 / 2) M + 1) ^ (M + 1)
  have hcb : 0 ≤ cb := by
    have := s088c1_nonneg (M := M) (p := 1 / 2) (by norm_num) (by norm_num); positivity
  have t1 : Tendsto (fun L : ℝ => Real.exp (-(Real.log 2 * L))) atTop (𝓝 0) := by
    simpa using s091_poly_exp 1 0 hl2
  have hq : ∀ {c : ℝ}, 0 < c → Tendsto (fun L : ℝ => s088bmax (1 / 2) M L ^ 3 *
      (Real.exp (-(c * L)) * (s088bmax (1 / 2) M L *
        Real.exp (Real.log (s091τm M L) ^ 2 / (4 * Real.log 2))))) atTop (𝓝 0) := by
    intro c hc
    have h := s091_quasi (C := cb ^ 4) (by positivity) (4 * (M + 2)) hc (Real.log cτ)
      ((M : ℝ) + 3) (e := 1 / (4 * Real.log 2)) (by positivity)
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    rw [s091τm, Real.log_mul hcτ.ne' (by positivity), Real.log_pow]
    simp only [s088bmax]
    push_cast
    rw [show Real.log (s088cτ (1 / 2) M) = Real.log cτ from rfl]
    field_simp
    ring
  have t2 := (hq (show 0 < Real.log 2 / 2 by positivity)).add
    (hq (show (0 : ℝ) < 1 / 8 by norm_num))
  have t3 : Tendsto (fun L : ℝ => (5 + Real.log (s091τm M L) / Real.log 2) ^ 3 *
      ((1 / √(Real.pi * L)) ^ 3 * (8 * L + 1))) atTop (𝓝 0) := by
    have hsp : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
    have h := s091_log_cube ((5 + Real.log cτ / Real.log 2) / √Real.pi)
      (((M : ℝ) + 3) / Real.log 2 / √Real.pi)
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    rw [s091τm, Real.log_mul hcτ.ne' (by positivity), Real.log_pow,
      Real.sqrt_mul Real.pi_pos.le]
    field_simp
    push_cast
    ring
  have := t1.add ((t2.add t3).const_mul 2)
  simp only [add_zero, mul_zero] at this
  refine this.congr fun L => ?_
  simp only [s111F111]
  ring

set_option maxHeartbeats 1000000 in
/-- **Theorem 111, the set `S₀`**: for large `n` and all `j ≤ M`, the event of `(S₀, B_j)` has
probability at most `F₁₁₁(L)`. -/
theorem s111_S0 (H : S111Hyp RF a b c z t0 σ) :
    ∀ᶠ n : ℕ in atTop, ∀ j ≤ Fintype.card V,
      prob (1 / 2) (s091Ev RF (1 / 2) {a, b, c, z} n j) ≤
        s111F111 (Fintype.card V) (s087L (1 - 1 / 2) n) := by
  set M := Fintype.card V with hMdef
  have hM4 : 4 ≤ M := by
    have := Finset.card_le_univ ({a, b, c, z} : Finset V)
    rw [Finset.card_insert_of_notMem (by simp [H.hab, H.hac, H.haz]),
      Finset.card_insert_of_notMem (by simp [H.hbc, H.hbz]),
      Finset.card_insert_of_notMem (by simp [H.hcz]), Finset.card_singleton] at this
    exact this
  have hM : 1 ≤ M := by omega
  have hR : ({a, b, c} : Finset V) ⊆ s088Forced RF {a, b, c, z} := by rw [H.forced]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLt := s087_L_tendsto (q := 1 - 1 / 2) (by norm_num) (by norm_num)
  filter_upwards [s091_reduce (p := 1 / 2) (by norm_num) (by norm_num) hM H.notExcl {a, b, c}
      (s111D RF a b c z t0 σ) (s111Pins RF a b c z) hR (s111D_spec H) s111Pins_spec,
    hLt.eventually (eventually_ge_atTop 16)]
    with n hred hL16
  intro j hj
  obtain ⟨hn1, hL4, hτK1, hτ1, hτmax, hb3, hbmax, hK1half, hK1K, hK1ge, hMb, hprob⟩ := hred j hj
  have hh : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  rw [hh] at hL4 hτK1 hτmax hbmax hK1half hK1K hK1ge hL16 ⊢
  rw [hh] at hb3
  set L := s087L (1 / 2) n with hL
  set bb := s088B (1 / 2) M n j with hbb
  set τ := s088τ (1 / 2) M n j with hτ
  set K1 := s088K1 (1 / 2) M n j with hK1
  set K := s087K (1 / 2) n with hK
  set τm := s091τm M L with hτm
  have hτmdef : τm = s088cτ (1 / 2) M * L ^ (M + 3) := rfl
  rw [← hτmdef] at hτmax
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn : (n : ℝ) = Real.exp (Real.log 2 * L) := by
    rw [← s091ω_half]
    have := s088_n_eq (p := 1 / 2) (by norm_num) (by norm_num) hn1
    rw [hh] at this; exact this
  rw [s091ω_half] at hK1ge
  obtain ⟨hKL, huK1, huK2⟩ := s091_K_facts hn1 (by linarith)
  have hq : ∀ m : ℕ, (1 / 2 : ℝ) ^ m = Real.exp (-(Real.log 2 * m)) := fun m => by
    rw [show -(Real.log 2 * (m : ℝ)) = (m : ℝ) * Real.log (1 / 2) by
      rw [one_div, Real.log_inv]; ring, Real.exp_natCast_mul, Real.exp_log (by norm_num)]
  have hK4 : (K : ℝ) + 4 ≤ L := by
    by_contra hc
    push Not at hc
    have : (n : ℝ) * (1 / 2 : ℝ) ^ K < 16 := by
      rw [hn, hq, ← Real.exp_add]
      calc Real.exp (Real.log 2 * L + -(Real.log 2 * K)) < Real.exp (Real.log 16) :=
            Real.exp_lt_exp.2 (by
              rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; push_cast; nlinarith)
        _ = 16 := Real.exp_log (by norm_num)
    linarith
  have hτ0 : 0 ≤ τ := by linarith
  have hq1 : (n : ℝ) * (1 / 2 : ℝ) ^ K1 ≤ τ := by simpa using hτK1
  -- the box
  have hbox := s091_box4 H.hab H.hac H.haz H.hbc H.hbz H.hcz
    (s088gBx {a, b, c, z} (s088Forced RF {a, b, c, z}) K1 bb)
    (fun t ht => by simp [s088gBx, ht])
    (s111Fk RF a b c z t0 σ n)
    (fun α β γ δ => s111Fk RF a b c z t0 σ n (s111k a b c z α β γ δ))
    (fun α β γ δ => by
      unfold s111Fk s091W
      have : ∀ m : ℕ, 0 ≤ 1 - (1 - 1 / 2 : ℝ) ^ m := fun m => by
        have := pow_le_one₀ (n := m) (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2) (by norm_num); linarith
      have h2 : 0 ≤ ∏ tu ∈ s111Pins RF a b c z,
          (1 - (1 - 1 / 2 : ℝ) ^ (s111k a b c z α β γ δ tu.2)) ^ (s111k a b c z α β γ δ tu.1) :=
        Finset.prod_nonneg fun tu _ => pow_nonneg (this _) _
      positivity)
    (fun k hk => by
      refine le_of_eq (congrArg _ ?_)
      funext t
      obtain ⟨e1, e2, e3, e4⟩ := s111k_eval H (k a) (k b) (k c) (k z)
      by_cases ht : t ∈ ({a, b, c, z} : Finset V)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl
        · exact e1.symm
        · exact e2.symm
        · exact e3.symm
        · exact e4.symm
      · rw [s111k_zero a b c z _ _ _ _ t ht]
        have := Fintype.mem_piFinset.1 hk t
        simpa [s088gBx, ht] using this)
  have hBa : s088gBx {a, b, c, z} (s088Forced RF {a, b, c, z}) K1 bb a = Icc K1 bb := by
    simp [s088gBx, H.forced]
  have hBb : s088gBx {a, b, c, z} (s088Forced RF {a, b, c, z}) K1 bb b = Icc K1 bb := by
    simp [s088gBx, H.forced]
  have hBc : s088gBx {a, b, c, z} (s088Forced RF {a, b, c, z}) K1 bb c = Icc K1 bb := by
    simp [s088gBx, H.forced]
  have hBz : s088gBx {a, b, c, z} (s088Forced RF {a, b, c, z}) K1 bb z = Icc 1 bb := by
    simp [s088gBx, H.forced, H.haz.symm, H.hbz.symm, H.hcz.symm]
  rw [hBa, hBb, hBc, hBz] at hbox
  have hsum := s111_sum H (bb := bb) hn1 (by linarith) hK1half huK1 huK2 hK4 hq1 hτ1
  -- the final comparison
  have hcnt : (((K + 5 - K1 : ℕ) : ℝ)) ≤ 5 + Real.log τm / Real.log 2 := by
    have h1 : ((K + 5 - K1 : ℕ) : ℝ) = K + 5 - K1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have h2 : Real.log τ ≤ Real.log τm := Real.log_le_log (by linarith) hτmax
    have h3 : Real.log τ / Real.log 2 ≤ Real.log τm / Real.log 2 :=
      div_le_div_of_nonneg_right h2 hl2.le
    rw [h1]; linarith
  have hsq : 1 / √(2 * Real.pi * K1) ≤ 1 / √(Real.pi * L) := by
    have hL0 : 0 < Real.pi * L := by have := Real.pi_pos; nlinarith
    gcongr ?_ / ?_
    · exact le_refl _
    · exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos])
  have hhalf : (1 / 2 : ℝ) ^ K1 ≤ Real.exp (-(Real.log 2 / 2 * L)) := by
    rw [hq]; exact Real.exp_le_exp.2 (by nlinarith)
  have hexp4 : Real.exp (-(K1 : ℝ) / 4) ≤ Real.exp (-(1 / 8 * L)) :=
    Real.exp_le_exp.2 (by linarith)
  have hinv : 1 / (n : ℝ) = Real.exp (-(Real.log 2 * L)) := by
    rw [hn, one_div, ← Real.exp_neg]
  have hlog : Real.log τ ^ 2 ≤ Real.log τm ^ 2 := by
    have h0 : 0 ≤ Real.log τ := Real.log_nonneg hτ1
    exact pow_le_pow_left₀ h0 (Real.log_le_log (by linarith) hτmax) 2
  have hb0 : (0 : ℝ) ≤ bb := Nat.cast_nonneg _
  have hbm0 : 0 ≤ s088bmax (1 / 2) M L := le_trans hb0 hbmax
  have hQ : (bb : ℝ) * Real.exp (Real.log τ ^ 2 / (4 * Real.log 2)) ≤
      s088bmax (1 / 2) M L * Real.exp (Real.log τm ^ 2 / (4 * Real.log 2)) :=
    mul_le_mul hbmax (Real.exp_le_exp.2 (div_le_div_of_nonneg_right hlog (by positivity)))
      (by positivity) hbm0
  have hT : (bb : ℝ) ^ 3 * (((1 / 2 : ℝ) ^ K1 + Real.exp (-(K1 : ℝ) / 4)) *
      (bb * Real.exp (Real.log τ ^ 2 / (4 * Real.log 2)))) ≤
      s088bmax (1 / 2) M L ^ 3 * ((Real.exp (-(Real.log 2 / 2 * L)) + Real.exp (-(1 / 8 * L))) *
        (s088bmax (1 / 2) M L * Real.exp (Real.log τm ^ 2 / (4 * Real.log 2)))) := by
    gcongr
  have hW : ((K + 5 - K1 : ℕ) : ℝ) ^ 3 * ((1 / √(2 * Real.pi * K1)) ^ 3 * (8 * L + 1)) ≤
      (5 + Real.log τm / Real.log 2) ^ 3 * ((1 / √(Real.pi * L)) ^ 3 * (8 * L + 1)) := by
    have h8 : (0 : ℝ) ≤ 8 * L + 1 := by linarith
    have h5 : 0 ≤ (5 + Real.log τm / Real.log 2) ^ 3 :=
      pow_nonneg (le_trans (Nat.cast_nonneg _) hcnt) 3
    gcongr
  calc prob (1 / 2) (s091Ev RF (1 / 2) {a, b, c, z} n j)
      ≤ 1 / n + ∑ α ∈ Icc K1 bb, ∑ β ∈ Icc K1 bb, ∑ γ ∈ Icc K1 bb, ∑ δ ∈ Icc 1 bb,
          s111Fk RF a b c z t0 σ n (s111k a b c z α β γ δ) := hprob.trans (add_le_add le_rfl hbox)
    _ ≤ _ := by
        rw [s111F111, ← hτm, ← hinv]
        linarith [hsum]

/-- **Theorem 111 with a bound.** -/
theorem s111_rate (H : S111Hyp RF a b c z t0 σ) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop,
      prob (1 / 2) (fun E : Config n => MapsOnto (rel E) RF) ≤
        ((Fintype.card V : ℝ) + 1) * s111F111 (Fintype.card V) (s087L (1 - 1 / 2) n) +
          (n : ℝ) ^ (-η) := by
  have h0 := s111_S0 H
  refine s091_bound_of_S0 (p := 1 / 2) (by norm_num) (by norm_num) {a, b, c, z} H.others _ ?_ h0
  filter_upwards [h0] with n hn
  exact (prob_nonneg (by norm_num) (by norm_num) _).trans (hn 0 (Nat.zero_le _))

/-- **Theorem 111**: the frame is absent for `p = 1/2`. -/
theorem s111_absent (H : S111Hyp RF a b c z t0 σ) : Absent (1 / 2) RF := by
  have h0 := s111_S0 H
  have hM : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨a⟩
  refine s091_absent_of_S0 (p := 1 / 2) (by norm_num) (by norm_num) {a, b, c, z} H.others
    (fun n => s111F111 (Fintype.card V) (s087L (1 - 1 / 2) n)) ?_
    ((s111F111_tendsto hM).comp (s087_L_tendsto (by norm_num) (by norm_num))) h0
  filter_upwards [h0] with n hn
  exact (prob_nonneg (by norm_num) (by norm_num) _).trans (hn 0 (Nat.zero_le _))

end main111

end Modal.Random
