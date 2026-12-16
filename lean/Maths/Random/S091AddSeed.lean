import Maths.Random.S091AddTools
import Maths.Random.S091Seed

/-!
# S111 with the addendum: the other sets by the refined criterion

`S111AHyp` is `S111Hyp` with hypothesis (5) replaced by the refined criterion (`s091AOk`:
Theorems 88, 90, 108–110, 144), as the book states Theorem 111. The analysis of `S₀` is that of
`Maths/Random/S091Seed.lean` (copied, with a threshold constant `Mp ≥ |V|` in place of `|V|`).
-/

namespace Modal.Random

open Finset Filter Topology
open scoped Nat

section structure111A

variable {V : Type*} [Fintype V] [DecidableEq V] {RF : V → V → Prop} [DecidableRel RF]

/-- **The hypotheses of Theorem 111 with the addendum** (`thm:seed-forced-cycles`), `p = 1/2`:
(1) `S₀ = {a, b, c, z}` (four distinct points) is not excluded and its forced points are
`a, b, c`; (2) `{a, b, c}` is a disjoint union of cycles of absent arrows (the permutation `σ`);
(3) `z ↛ z`, and `z ↛ t₀` or `t₀ ↛ z` for some `t₀ ∈ {a, b, c}`; (4) at least two of
`a, b, c` have an arrow to `z`; (5) every other `S ⊊ V` satisfies the refined criterion
(`s091AOk`: Theorems 88, 90, 108–110, 144). -/
structure S111AHyp (RF : V → V → Prop) [DecidableRel RF] (a b c z t0 : V) (σ : Equiv.Perm V) :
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
    s091AOk RF (1 / 2) S

variable {a b c z t0 : V} {σ : Equiv.Perm V}

lemma s111A_cyc_mem (H : S111AHyp RF a b c z t0 σ) {x : V} (hx : x ∈ ({a, b, c} : Finset V)) :
    (s088pp RF σ x).1 ∈ ({a, b, c} : Finset V) ∧ (s088pp RF σ x).2 ∈ ({a, b, c} : Finset V) := by
  have hσ := (H.cycles x hx).1
  rcases s088pp_mem RF σ x with h | h <;> rw [h] <;> exact ⟨by assumption, by assumption⟩

lemma s111A_z_notMem (H : S111AHyp RF a b c z t0 σ) : z ∉ ({a, b, c} : Finset V) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨H.haz.symm, H.hbz.symm, H.hcz.symm⟩

lemma s111AD_spec (H : S111AHyp RF a b c z t0 σ) :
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
    obtain ⟨h1, h2⟩ := s111A_cyc_mem H hx'
    exact ⟨hsub _ h1, hsub _ h2, s088_cp_absent RF H.cycles hx'⟩

/-- The sum over the absent pairs. -/
lemma s111AD_sum (H : S111AHyp RF a b c z t0 σ) (k : V → ℕ) :
    ∑ cu ∈ s111D RF a b c z t0 σ, k cu.1 * k cu.2 =
      k z * k z + k z * k t0 + ∑ x ∈ ({a, b, c} : Finset V), k x * k (σ x) := by
  have hz := s111A_z_notMem H
  have hnot : ∀ e : V × V, (e.1 = z ∨ e.2 = z) →
      e ∉ ({a, b, c} : Finset V).image (s088pp RF σ) := by
    intro e he hmem
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hmem
    obtain ⟨h1, h2⟩ := s111A_cyc_mem H hx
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


end structure111A

section main111A

variable {V : Type*} [Fintype V] [DecidableEq V] {RF : V → V → Prop} [DecidableRel RF]
variable {a b c z t0 : V} {σ : Equiv.Perm V}

lemma s111Aw_bounds (H : S111AHyp RF a b c z t0 σ) {K1 : ℕ} (k : V → ℕ)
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

/-- One configuration: `∏ C(n, k_t) · 2W(k) = 2 · Core(k) · (the seed term of `k_z`)`. -/
lemma s111A_pt (H : S111AHyp RF a b c z t0 σ) (n : ℕ) (k : V → ℕ)
    (hk0 : ∀ t, t ∉ ({a, b, c, z} : Finset V) → k t = 0) :
    (∏ t, (n.choose (k t) : ℝ)) *
        (2 * s091W (1 / 2) n {a, b, c} (s111D RF a b c z t0 σ) (s111Pins RF a b c z) k) =
      2 * s111Core n {a, b, c} σ k * ((n.choose (k z) : ℝ) *
        (1 / 2 : ℝ) ^ (k z * k z + k z * k t0) * s111w RF a b c z k (k z)) := by
  have hhalf : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  rw [s091_prod4 H.hab H.hac H.haz H.hbc H.hbz H.hcz (fun x => (n.choose x : ℝ)) (by simp) k hk0]
  unfold s091W s111Core s111w
  rw [hhalf, s111AD_sum H, s111Pins_prod (fun t u => (1 - (1 / 2 : ℝ) ^ k u) ^ k t), pow_add]
  simp only [Finset.prod_insert (show a ∉ ({b, c} : Finset V) by simp [H.hab, H.hac]),
    Finset.prod_insert (show b ∉ ({c} : Finset V) by simp [H.hbc]), Finset.prod_singleton]
  ring

lemma s111Ak_eval (H : S111AHyp RF a b c z t0 σ) (α β γ δ : ℕ) :
    s111k a b c z α β γ δ a = α ∧ s111k a b c z α β γ δ b = β ∧
      s111k a b c z α β γ δ c = γ ∧ s111k a b c z α β γ δ z = δ := by
  have := H.hab; have := H.hac; have := H.haz; have := H.hbc; have := H.hbz; have := H.hcz
  simp only [s111k]
  refine ⟨by simp, by simp [Ne.symm H.hab], by simp [Ne.symm H.hac, Ne.symm H.hbc],
    by simp [Ne.symm H.haz, Ne.symm H.hbz, Ne.symm H.hcz]⟩

lemma s111Ak_R0 (H : S111AHyp RF a b c z t0 σ) (α β γ δ δ' : ℕ) :
    ∀ x ∈ ({a, b, c} : Finset V), s111k a b c z α β γ δ x = s111k a b c z α β γ δ' x := by
  intro x hx
  have hxz : x ≠ z := fun h => s111A_z_notMem H (h ▸ hx)
  simp [s111k, hxz]


/-- **The sum over the sizes** for `S₀`. -/
lemma s111A_sum (H : S111AHyp RF a b c z t0 σ) {n bb K K1 : ℕ} {L τ : ℝ} (hn : 1 ≤ n)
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
    obtain ⟨e1, e2, e3, -⟩ := s111Ak_eval H α β γ 0
    rw [← hk0] at e1 e2 e3
    have hk : ∀ x ∈ R0, K1 ≤ k0 x := by
      intro x hx
      simp only [R0, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with h | h | h <;> rw [h]
      · rw [e1]; exact (Finset.mem_Icc.1 hα).1
      · rw [e2]; exact (Finset.mem_Icc.1 hβ).1
      · rw [e3]; exact (Finset.mem_Icc.1 hγ).1
    have hw := s111Aw_bounds H k0 hk
    have hpt := s111_point hn R0 σ hσ hcard H.ht0 k0 hk hL hK1 huK1 huK2 hKL hτ hτ1
      (fun δ => (hw δ).1) (fun δ => (hw δ).2.1) (fun δ => (hw δ).2.2) (bb := bb)
    have heq : ∑ δ ∈ Icc 1 bb, s111Fk RF a b c z t0 σ n (s111k a b c z α β γ δ) =
        2 * (s111Core n R0 σ k0 * s111F n bb (k0 t0) (s111w RF a b c z k0)) := by
      unfold s111F
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun δ _ => ?_
      have hR := s111Ak_R0 H α β γ δ 0
      rw [s111Fk, s111A_pt H n _ (s111k_zero a b c z α β γ δ),
        s111Core_congr R0 hσ n hR, (s111Ak_eval H α β γ δ).2.2.2, hR t0 H.ht0]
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


set_option maxHeartbeats 1000000 in
/-- **Theorem 111, the set `S₀`**: for large `n` and all `j ≤ M`, the event of `(S₀, B_j)` has
probability at most `F₁₁₁(L)`; here for any threshold constant `Mp ≥ |V|` and any `B'`. -/
theorem s111A_S0 (H : S111AHyp RF a b c z t0 σ) {Mp : ℕ} (hMp : Fintype.card V ≤ Mp) :
    ∀ᶠ n : ℕ in atTop, ∀ j ≤ Mp, ∀ B' : ℕ,
      prob (1 / 2) (s091AEv RF (1 / 2) Mp {a, b, c, z} n j B') ≤
        s111F111 Mp (s087L (1 - 1 / 2) n) := by
  have hM4V : 4 ≤ Fintype.card V := by
    have := Finset.card_le_univ ({a, b, c, z} : Finset V)
    rw [Finset.card_insert_of_notMem (by simp [H.hab, H.hac, H.haz]),
      Finset.card_insert_of_notMem (by simp [H.hbc, H.hbz]),
      Finset.card_insert_of_notMem (by simp [H.hcz]), Finset.card_singleton] at this
    exact this
  have hMV1 : 1 ≤ Fintype.card V := by omega
  set M := Mp with hMdef
  have hM4 : 4 ≤ M := by omega
  have hM : 1 ≤ M := by omega
  have hR : ({a, b, c} : Finset V) ⊆ s088Forced RF {a, b, c, z} := by rw [H.forced]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLt := s087_L_tendsto (q := 1 - 1 / 2) (by norm_num) (by norm_num)
  filter_upwards [s091A_reduce (p := 1 / 2) (by norm_num) (by norm_num) hMV1 hMp H.notExcl {a, b, c}
      (s111D RF a b c z t0 σ) (s111Pins RF a b c z) hR (s111AD_spec H) s111Pins_spec,
    hLt.eventually (eventually_ge_atTop 16)]
    with n hred hL16
  intro j hj B'
  obtain ⟨hn1, hL4, hτK1, hτ1, hτmax, hb3, hbmax, hK1half, hK1K, hK1ge, hMb, hprob⟩ :=
    hred j hj B'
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
      obtain ⟨e1, e2, e3, e4⟩ := s111Ak_eval H (k a) (k b) (k c) (k z)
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
  have hsum := s111A_sum H (bb := bb) hn1 (by linarith) hK1half huK1 huK2 hK4 hq1 hτ1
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
  calc prob (1 / 2) (s091AEv RF (1 / 2) M {a, b, c, z} n j B')
      ≤ 1 / n + ∑ α ∈ Icc K1 bb, ∑ β ∈ Icc K1 bb, ∑ γ ∈ Icc K1 bb, ∑ δ ∈ Icc 1 bb,
          s111Fk RF a b c z t0 σ n (s111k a b c z α β γ δ) := hprob.trans (add_le_add le_rfl hbox)
    _ ≤ _ := by
        rw [s111F111, ← hτm, ← hinv]
        linarith [hsum]

/-- **Theorem 111 with the addendum, with a bound.** -/
theorem s111A_rate (H : S111AHyp RF a b c z t0 σ) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop,
      prob (1 / 2) (fun E : Config n => MapsOnto (rel E) RF) ≤
        ((Fintype.card V : ℝ) + 1) * s111F111 (s108Mp (Fintype.card V)) (s087L (1 - 1 / 2) n) +
          (n : ℝ) ^ (-η) := by
  have h0 := s111A_S0 H (s108_le_Mp (Fintype.card V))
  refine s091A_bound_of_S0 (p := 1 / 2) (by norm_num) (by norm_num) {a, b, c, z} H.others _
    ?_ h0
  filter_upwards [h0] with n hn
  exact (prob_nonneg (by norm_num) (by norm_num) _).trans (hn 0 (Nat.zero_le _) 0)

/-- **Theorem 111 with the addendum**: the frame is absent for `p = 1/2`. -/
theorem s111A_absent (H : S111AHyp RF a b c z t0 σ) : Absent (1 / 2) RF := by
  have h0 := s111A_S0 H (s108_le_Mp (Fintype.card V))
  refine s091A_absent_of_S0 (p := 1 / 2) (by norm_num) (by norm_num) {a, b, c, z} H.others
    (fun n => s111F111 (s108Mp (Fintype.card V)) (s087L (1 - 1 / 2) n)) ?_
    ((s111F111_tendsto (s108T_one_le_Mp _)).comp (s087_L_tendsto (by norm_num) (by norm_num)))
    h0
  filter_upwards [h0] with n hn
  exact (prob_nonneg (by norm_num) (by norm_num) _).trans (hn 0 (Nat.zero_le _) 0)

end main111A

end Modal.Random
