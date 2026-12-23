import Maths.Random.S044CPresent

/-!
# S44 (monograph Theorem 7.10) in general: presence

`s044c_present`: with `ℱ⁻ = ℱ \ {r, t}` a forest frame (`ForestData`) in which `c` is a seed
point with a loop, and the arrows of `ℱ` at `r`, `t` and the designated leaf child of `c` as in
the book's Theorem 44, `ℱ` is present for every `0 < p < 1`. The proof is that of Theorem 42
(`S041.forest_present`), with `s044c_eventually` in place of Lemma 43.
-/

namespace Modal.S044C

open Modal Modal.Random Modal.Paths Modal.S041 Modal.S044B Finset Filter Topology

set_option linter.unusedSectionVars false

open scoped Classical

variable {F : Type*} [Fintype F] [DecidableEq F] {RF : F → F → Prop} {r t c x0 : F}
  [Nonempty (s044c_Fm r t)] {p : ℝ}

/-- **Theorem 44 (general form)**: `ℱ` is present for every `0 < p < 1`. -/
theorem s044c_present (hp0 : 0 < p) (hp1 : p < 1)
    (D : ForestData (s044c_RFm RF r t)) (cm : s044c_Fm r t)
    (hx0 : IsCentral RF x0) (hx0r : x0 ≠ r)
    (hx0t : x0 ≠ t) (hcm : cm.1 = c) (hcs : D.IsSeed cm) (hccl : RF c c)
    (F1 : ∀ b, RF r b) (F2 : ∀ b, b ≠ r → RF t b) (F3 : ∀ a, a ≠ t → RF a r)
    (F4 : ∀ a, a ≠ c → RF a t) (F5 : ∀ b, b ≠ c → RF (D.lc cm).1 b) (htr : t ≠ r)
    (G2 : ¬ RF t r) (G4 : ¬ RF c t) (G5 : ¬ RF (D.lc cm).1 c) : Present p RF := by
  have hp : 0 ≤ p := hp0.le
  have hp1' : p ≤ 1 := hp1.le
  have hq : 0 < 1 - p := by linarith
  set u := (s044c_Uf D).card with hu
  have hev : ∀ δ > 0, δ ≤ 1 → ∀ᶠ n : ℕ in atTop,
      prob p (fun E : Config n => ¬ MapsOnto (rel E) RF) ≤ δ := by
    intro δ hδ hδ1
    set δ1 := δ / (2 * 2 ^ u) with hδ1d
    set ε := δ / (2 * (u + 1)) with hεd
    have hε0 : 0 < ε := by positivity
    have hε1 : ε ≤ 1 := by
      rw [hεd, div_le_iff₀ (by positivity)]
      have : (0 : ℝ) ≤ u := Nat.cast_nonneg _
      linarith
    filter_upwards [s044c_eventually hp0 hp1 hx0 hx0r hx0t hcm hcs hccl F1 F2 F3 F4 F5 htr G2 G4
        G5 (ε := δ1) (by positivity),
      s041_ev_block (F := s044c_Fm r t) hp0 hp1 hε0 hε1, s044c_ev_Wb (r := r) (t := t) hp0 hp1]
      with n h43 hblk hWb
    set k := kS p (s044c_Fm r t) n with hk
    have hW : ∀ y : s044c_Fm r t, k ≤ (s044c_Wb p n y).card := fun y => (hWb y).2
    set μ : s044c_Fm r t → ℝ := fun y =>
      ((s044c_Wb p n y).card.choose k : ℝ) * (1 - p) ^ (k ^ 2) with hμ
    have hμ0 : ∀ y, 0 < μ y := fun y => by
      have : (0 : ℝ) < (s044c_Wb p n y).card.choose k := by exact_mod_cast Nat.choose_pos (hW y)
      positivity
    set cc := (∏ y ∈ s044c_Uf D, μ y) / 2 ^ u with hc
    have hP0 : 0 < ∏ y ∈ s044c_Uf D, μ y := Finset.prod_pos fun y _ => hμ0 y
    have hc0 : 0 < cc := by positivity
    let X : (Fin n × Fin n → Bool) → ℝ := fun x =>
      (((s044c_tuples D cm p n).filter (fun T => s044c_Ind D T x)).card : ℝ)
    rw [prob_eq_pr]
    have hsplit := pr_mono hp hp1' (A := fun x : Fin n × Fin n → Bool =>
        ¬ MapsOnto (rel fun u v => x (u, v)) RF)
      (B := fun x => (¬ MapsOnto (rel fun u v => x (u, v)) RF ∧ cc ≤ X x) ∨ X x < cc)
      fun x hx => by
        by_cases h : cc ≤ X x
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr (lt_of_not_ge h)
    have hor := pr_or_le hp hp1' (fun x => ¬ MapsOnto (rel fun u v => x (u, v)) RF ∧ cc ≤ X x)
      (fun x => X x < cc)
    -- Markov
    have hM : pr p (fun x => ¬ MapsOnto (rel fun u v => x (u, v)) RF ∧ cc ≤ X x) ≤ δ / 2 := by
      refine (s041_markov hp hp1' (s044c_tuples D cm p n) (fun T x => s044c_Ind D T x) _
        hc0).trans ?_
      have h1 : ∑ T ∈ s044c_tuples D cm p n, pr p (fun x => ¬ MapsOnto (rel fun u v => x (u, v))
          RF ∧ s044c_Ind D T x) ≤ ∑ T ∈ s044c_tuples D cm p n, pr p (s044c_Ind D T) * δ1 := by
        refine Finset.sum_le_sum fun T hT => ?_
        refine le_of_eq_of_le (pr_congr fun x => and_comm) ?_
        exact h43 T (s044c_tuples_W hW hT)
          (fun y y' _ _ _ _ hne => s044c_tuples_disj hW hT y y' hne)
          (fun y hy hyc => (s044c_tuples_spec hW hT y).2 hy hyc)
      rw [← Finset.sum_mul, s044c_sum_pr_indep hW hp hp1'] at h1
      rw [div_le_iff₀ hc0]
      refine h1.trans (le_of_eq ?_)
      rw [hc, hδ1d]
      have : (2 : ℝ) ^ u ≠ 0 := by positivity
      field_simp
      ring
    -- the lower tail of `X`
    have hT : pr p (fun x => X x < cc) ≤ δ / 2 := by
      have himp : ∀ x, X x < cc → ∃ y ∈ s044c_Uf D, IW (s044c_Wb p n y) k x ≤ μ y / 2 := by
        intro x hx
        by_contra hno
        push Not at hno
        have hX : X x = ∏ y ∈ s044c_Uf D, IW (s044c_Wb p n y) k x := by
          simp only [X, s044c_card_filter_tuples, IW_eq_card]
          push_cast
          rfl
        have : cc ≤ X x := by
          rw [hX, hc, div_eq_mul_inv, ← inv_pow, hu, ← Finset.prod_const,
            ← Finset.prod_mul_distrib]
          exact Finset.prod_le_prod₀ (fun y _ => by have := hμ0 y; positivity)
            fun y hy => by have := hno y hy; linarith
        linarith
      refine (pr_mono hp hp1' himp).trans ((pr_exists_le hp hp1' _ _).trans ?_)
      calc ∑ y ∈ s044c_Uf D, pr p (fun x => IW (s044c_Wb p n y) k x ≤ μ y / 2)
          ≤ ∑ _y ∈ s044c_Uf D, ε :=
            Finset.sum_le_sum fun y _ => hblk (s044c_Wb p n y) (hWb y).1
        _ = u * ε := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ δ / 2 := by
            rw [hεd]
            have : (0 : ℝ) ≤ u := Nat.cast_nonneg _
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
    linarith
  unfold Present
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun a ha =>
    Eventually.of_forall fun n => (prob_le_one hp0.le hp1.le _).trans_lt ha⟩
  filter_upwards [hev (min ((1 - a) / 2) 1) (by positivity) (min_le_right _ _)] with n hn
  have := prob_add_not (p := p) (fun E : Config n => MapsOnto (rel E) RF)
  have := min_le_left ((1 - a) / 2) 1
  linarith

end Modal.S044C
