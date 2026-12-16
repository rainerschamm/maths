import Maths.Random.S044Anchor

/-!
# S58 (Theorem 58): the asymptotics, and `Present`

Constants (`m = |S|`, `q = 1 - p`): `π₀ = min(p, q)²` (a lower bound for the probability that a
point lies in a given cell of the anchor), `σ = π₀/(4m)`, threshold `s₀ = σ n` for the cells,
`γ = 8/σ`, `κ = e^{(γ+2)/q}`, `ρ = rhoN p γ n` (so `γL < n q^ρ ≤ γL/q`), and `M' = ⌈2/σ⌉`.
-/

namespace Modal.S058

open Modal Modal.Random Modal.Paths Finset Filter Topology

set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {S : Type*} [Fintype S] [DecidableEq S]

lemma s058_card_part_ge (e : S ≃ Fin (Fintype.card S)) (n : ℕ) (a : S) :
    n / Fintype.card S ≤ (s058part e n a).card := by
  have hm0 : 0 < Fintype.card S := lt_of_le_of_lt (Nat.zero_le _) (e a).isLt
  have ha : (e a).val < Fintype.card S := (e a).isLt
  let f : Fin (n / Fintype.card S) → Fin n := fun t => ⟨t.val * Fintype.card S + (e a).val, by
    have h1 : (t.val + 1) * Fintype.card S ≤ n / Fintype.card S * Fintype.card S :=
      Nat.mul_le_mul_right _ t.isLt
    have h2 := Nat.div_mul_le_self n (Fintype.card S)
    rw [Nat.add_mul, one_mul] at h1
    omega⟩
  have hf : Function.Injective f := fun t t' h' => by
    have : t.val * Fintype.card S + (e a).val = t'.val * Fintype.card S + (e a).val :=
      congrArg Fin.val h'
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hm0 (by omega))
  calc n / Fintype.card S = (univ.map ⟨f, hf⟩).card := by simp
    _ ≤ _ := Finset.card_le_card fun v hv => by
        obtain ⟨t, _, rfl⟩ := Finset.mem_map.1 hv
        simp only [s058part, Finset.mem_filter, mem_univ, true_and,
          Function.Embedding.coeFn_mk, f]
        rw [Nat.mul_add_mod_self_right]
        exact Nat.mod_eq_of_lt ha

variable {RF : S → S → Prop} {x0 y h t : S}

lemma af_ge {p : ℝ} (b : Bool) : min p (1 - p) ≤ af p b := by
  cases b
  · simp [af]
  · simp [af]

lemma s058_arith1 {n m π δ μ : ℝ} (hm : 0 < m) (hπ : 0 < π) (hδ : 0 < δ)
    (hn : m * (4 + 8 / (π * δ)) ≤ n) (hμ : (n / m - 2) * π ≤ μ) :
    4 ≤ δ * μ ∧ 0 < n / m - 2 ∧ n / (2 * m) ≤ n / m - 2 := by
  set k := n / m with hk
  have hk1 : 4 + 8 / (π * δ) ≤ k := by rw [hk, le_div_iff₀ hm]; linarith
  have hpd : 0 < π * δ := by positivity
  have h8 : 0 < 8 / (π * δ) := by positivity
  have e2 : n / (2 * m) = k / 2 := by rw [hk]; field_simp
  refine ⟨?_, by linarith, by rw [e2]; linarith⟩
  have h1 : 8 / (π * δ) * (π * δ) = 8 := by field_simp
  have h2 : (k - 2) * (π * δ) ≥ 8 / (π * δ) / 2 * (π * δ) := by
    apply mul_le_mul_of_nonneg_right _ hpd.le; linarith
  have h3 : δ * μ ≥ δ * ((k - 2) * π) := mul_le_mul_of_nonneg_left hμ hδ.le
  nlinarith

/-- **Theorem 58**, the limit form: for every `ε > 0`, eventually the probability that the
random frame has no `ℱ`-partition is at most `ε`. -/
theorem s058_eventually {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (H : s058Hyp RF x0 y h t)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, prob p (fun E : Config n => ¬ MapsOnto (rel E) RF) ≤ ε := by
  classical
  have hp : 0 ≤ p := hp0.le
  have hp1' : p ≤ 1 := hp1.le
  have hq : 0 < 1 - p := by linarith
  let e := Fintype.equivFin S
  set m := Fintype.card S with hmdef
  have hm0 : 0 < m := Fintype.card_pos_iff.2 ⟨x0⟩
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  set π₀ := min p (1 - p) ^ 2 with hπ
  have hmin : 0 < min p (1 - p) := lt_min hp0 hq
  have hπ0 : 0 < π₀ := by positivity
  set σ := π₀ / (4 * m) with hσ
  have hσ0 : 0 < σ := by positivity
  set γ := 8 / σ with hγ
  have hγ0 : 0 < γ := by positivity
  have hσγ : σ * γ = 8 := by rw [hγ]; field_simp
  set κ := Real.exp ((γ + 2) / (1 - p)) with hκ
  have hκ1 : 1 ≤ κ := Real.one_le_exp (by positivity)
  have hκlt : Real.exp ((γ + 1) / (1 - p)) < κ :=
    Real.exp_lt_exp.2 (div_lt_div_of_pos_right (by linarith) hq)
  set M' := ⌈2 / σ⌉₊ with hM'
  have hM'1 : 1 ≤ M' := Nat.one_le_iff_ne_zero.2 (by
    intro h0; have := Nat.le_ceil (2 / σ); rw [← hM', h0] at this
    have : (0 : ℝ) < 2 / σ := by positivity
    linarith)
  set δ := ε / (4 * m + 6) with hδ
  have hδ0 : 0 < δ := by positivity
  -- the anchor constant `q' = af p (!b)`
  set b := decide (RF y y) with hb
  set p' := 1 - af p (!b) with hp'
  have haf : af p (!b) = p ∨ af p (!b) = 1 - p := by cases (!b) <;> simp [af]
  have hp'0 : 0 < p' := by rcases haf with h' | h' <;> rw [hp', h'] <;> linarith
  have hp'1 : p' < 1 := by rcases haf with h' | h' <;> rw [hp', h'] <;> linarith
  obtain ⟨N1, hN1⟩ := cover hp0 hp1 γ κ hγ0 hκlt δ hδ0
  have hLt := tendsto_coverL hp0 hp1
  filter_upwards [eventually_ge_atTop N1, hLt.eventually_ge_atTop (κ + 1),
    hLt.eventually_ge_atTop (2 / δ), eventually_ge_atTop (4 * m),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
      (m * (4 + 8 / (π₀ * δ)) + 1 / δ + 2 / σ + 1),
    eventually_coverL_le hp0 hp1 κ 2 σ hσ0,
    eventually_coverL_le hp0 hp1 (γ / (1 - p)) 1 1 one_pos,
    eventually_nq hp0 hp1 (M' - 1) hδ0, eventually_nq hp'0 hp'1 (m - 1) hδ0]
    with n hnN1 hLκ hL2 hn4m hnbig hκL hγL hnq hnq'
  set L := coverL p n with hLdef
  have hL1 : 1 ≤ L := by linarith
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  set s₀ := σ * n with hs₀
  have hs₀0 : 0 < s₀ := by positivity
  set ρ := rhoN p γ n with hρ
  have br := rhoN_spec hp0 hp1 (γ := γ) (n := n) (by positivity) (by
    have e' : γ * L / (1 - p) = γ / (1 - p) * L := by ring
    rw [e']; linarith)
  rw [← hρ] at br
  -- sizes of the parts, in reals
  have hpart : ∀ a : S, (n : ℝ) / m - 1 ≤ (s058part e n a).card := by
    intro a
    have h1 := s058_card_part_ge e n a
    have h2 : (n : ℝ) / m - 1 ≤ ((n / m : ℕ) : ℝ) := by
      have := Nat.lt_div_mul_add (a := n) hm0
      have h3 : (n : ℝ) ≤ ((n / m : ℕ) : ℝ) * m + m := by exact_mod_cast this.le
      rw [div_sub_one hmR.ne', div_le_iff₀ hmR]; linarith
    exact h2.trans (by exact_mod_cast h1)
  -- the per-anchor bounds
  have hεS : ∀ v : Fin n, ∀ a, a ≠ y → ∀ i o : Bool,
      pr p (fun x => PS (s058io v (s058part e n a) i o x) s₀) ≤ δ := by
    intro v a _ i o
    set μ := (((s058part e n a).erase v).card : ℝ) * (af p i * af p o) with hμ
    have hR : (n : ℝ) / m - 2 ≤ ((s058part e n a).erase v).card := by
      have h1 := Finset.pred_card_le_card_erase (s := s058part e n a) (a := v)
      have h2 : ((s058part e n a).card : ℝ) - 1 ≤ ((s058part e n a).erase v).card := by
        have : (s058part e n a).card ≤ ((s058part e n a).erase v).card + 1 := by omega
        have : ((s058part e n a).card : ℝ) ≤ ((s058part e n a).erase v).card + 1 := by
          exact_mod_cast this
        linarith
      linarith [hpart a]
    have hio : π₀ ≤ af p i * af p o := by
      rw [hπ, sq]
      exact mul_le_mul (af_ge i) (af_ge o) hmin.le (af_nonneg hp hp1' i)
    have hμlow : (n / m - 2) * π₀ ≤ μ :=
      mul_le_mul hR hio hπ0.le (Nat.cast_nonneg _)
    have hn' : (m : ℝ) * (4 + 8 / (π₀ * δ)) ≤ n := by
      have : (0 : ℝ) ≤ 1 / δ + 2 / σ + 1 := by positivity
      linarith
    obtain ⟨h4, hpos, hhalf⟩ := s058_arith1 hmR hπ0 hδ0 hn' hμlow
    have hμ0 : 0 < μ := lt_of_lt_of_le (mul_pos hpos hπ0) hμlow
    refine (pr_io_lt hp hp1' v _ i o hμ0 ?_).trans ?_
    · have e1 : 2 * s₀ = π₀ * (n / (2 * m)) := by rw [hs₀, hσ]; field_simp; ring
      rw [e1]
      have : π₀ * (n / (2 * m)) ≤ π₀ * (n / m - 2) :=
        mul_le_mul_of_nonneg_left hhalf hπ0.le
      linarith [mul_comm π₀ ((n : ℝ) / m - 2)]
    · rw [div_le_iff₀ hμ0]
      linarith
  have hεT : ∀ v : Fin n, pr p (PT RF y t e ρ s₀ v) ≤ δ := by
    intro v
    set m₀ := ⌈κ * L⌉₊ with hm₀
    have hm₀1 : (m₀ : ℝ) < κ * L + 1 := Nat.ceil_lt_add_one (by positivity)
    have hm₀2 : κ * L ≤ m₀ := Nat.le_ceil _
    refine pr_PT_le hp hp1' ρ s₀ v m₀ (by linarith) hδ0.le fun T hT => ?_
    refine hN1 n hnN1 _ _ ρ (card_compl_le _) (by rw [hT]; exact hm₀2) ?_ br.1 br.2
    rw [hT]
    have h5 := mul_le_mul_of_nonneg_right hLκ (by linarith : (0 : ℝ) ≤ L)
    rw [sq]
    linarith
  have h2L : 2 / L ≤ δ := by
    rw [div_le_iff₀ (by linarith)]
    rw [div_le_iff₀ hδ0] at hL2
    linarith
  have h1n : 1 / (n : ℝ) ≤ δ := by
    rw [div_le_iff₀ hnR]
    have : 1 / δ ≤ n := by
      have : (0 : ℝ) ≤ m * (4 + 8 / (π₀ * δ)) + 2 / σ + 1 := by positivity
      linarith
    rw [div_le_iff₀ hδ0] at this
    linarith
  have hεG : ∀ v : Fin n, ∀ g ∈ s058G RF x0 y t, pr p (PG RF y t e ρ s₀ g v) ≤ 2 / L + 1 / n := by
    intro v g hg
    refine pr_PG_le hp hp1' ρ s₀ (G_ne_t H hg) v (by positivity) fun T D hTc hD => ?_
    refine stage_last hp0 hp1 T D hL1 ?_
    rw [hTc]
    have hXY : σ * (n * (1 - p) ^ ρ) ≤ D.card * (1 - p) ^ ρ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hD (pow_nonneg hq.le _)
    exact two_ceil_le (by norm_num : (1 : ℝ) ≤ 2) hL1 hσ0 hXY br.1 (by linarith)
  have hεB : ∀ v : Fin n, ∀ a, a ≠ y → ∀ i o : Bool,
      pr p (fun x => PB (s058io v (s058part e n a) i o x) s₀ v x) ≤ δ := by
    intro v a _ i o
    have hk : ((n / M' : ℕ) : ℝ) + 1 ≤ s₀ := by
      have h1 : ((n / M' : ℕ) : ℝ) ≤ (n : ℝ) / M' := Nat.cast_div_le
      have hM'R : 2 / σ ≤ (M' : ℝ) := Nat.le_ceil _
      have hM'0 : (0 : ℝ) < M' := by exact_mod_cast hM'1
      have h2 : (n : ℝ) / M' ≤ σ * n / 2 := by
        rw [div_le_iff₀ hM'0]
        have : 2 ≤ σ * M' := by rw [div_le_iff₀ hσ0] at hM'R; linarith
        have h5 : (n : ℝ) * 2 ≤ n * (σ * M') := mul_le_mul_of_nonneg_left this hnR.le
        linarith
      have h3 : 2 / σ ≤ (n : ℝ) := by
        have : (0 : ℝ) ≤ m * (4 + 8 / (π₀ * δ)) + 1 / δ + 1 := by positivity
        linarith
      have h4 : 2 ≤ σ * n := by rw [div_le_iff₀ hσ0] at h3; linarith
      rw [hs₀]; linarith
    refine (pr_PB_le hp hp1' s₀ v _ i o (n / M') hk).trans ?_
    have := hnq
    rwa [Nat.sub_add_cancel hM'1] at this
  have hv : ∀ v : Fin n, pr p (FailAll RF x0 y h t e ρ s₀ v) ≤ (4 * m + 5) * δ := by
    intro v
    refine (s058_pr_fail_le hp hp1' H ρ s₀ v (hεS v) (hεT v) (hεG v) (hεB v)).trans ?_
    have c1 : ((celled RF x0 y h t).card : ℝ) ≤ m := by exact_mod_cast Finset.card_le_univ _
    have c2 : ((s058G RF x0 y t).card : ℝ) ≤ m := by exact_mod_cast Finset.card_le_univ _
    have c3 : ((s058B RF x0 y h t).card : ℝ) ≤ m := by exact_mod_cast Finset.card_le_univ _
    have hG2 : 2 / L + 1 / n ≤ 2 * δ := by linarith
    have hG0 : 0 ≤ 2 / L + 1 / n := by positivity
    have d1 := mul_le_mul_of_nonneg_right c1 hδ0.le
    have d3 := mul_le_mul_of_nonneg_right c3 hδ0.le
    have d2 : ((s058G RF x0 y t).card : ℝ) * (2 / L + 1 / n) ≤ m * (2 * δ) :=
      mul_le_mul c2 hG2 hG0 (Nat.cast_nonneg _)
    linarith
  have hmain := s058_pr_not_maps_le (e := e) hp hp1' H ρ hs₀0 (by positivity) hv
  have hanc : af p (!decide (RF y y)) ^ (s058part e n y).card ≤ δ := by
    have e1 : af p (!decide (RF y y)) = 1 - p' := by rw [hp']; ring
    rw [e1]
    have h1 := s058_card_part_ge e n y
    have h2 : (1 - p') ^ (s058part e n y).card ≤ (1 - p') ^ (n / m) :=
      pow_le_pow_of_le_one (by linarith) (by linarith) h1
    have h3 := hnq'
    rw [Nat.sub_add_cancel hm0] at h3
    have h4 : (1 - p') ^ (n / m) ≤ n * (1 - p') ^ (n / m) := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn0
      exact le_mul_of_one_le_left (pow_nonneg (by linarith) _) this
    linarith
  have hεδ : (4 * (m : ℝ) + 6) * δ = ε := by rw [hδ]; field_simp
  linarith

end Modal.S058
