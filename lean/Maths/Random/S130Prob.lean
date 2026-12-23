import Maths.Random.S130Map

/-!
# S130, part 3: the failure event is unlikely

* `s130_dep_Fail`: the failure event does not read the arrows into `S`.
* `s130_pr_DevR`: the deviation events of a region and a pattern (Chebyshev for the points that
  miss `CX X`, deviation `μ/2`, and for those that miss `CX (insert c X)`, absolute deviation
  `μ/(8m)`): at most `(4 + 64 m³)/M` if the mean `μ` is at least `M`.
* `s130_pr_fail`: `P(Fail) ≤ m |S ∪ C| e0 + 2^m n 2^{-b} + (m + 2^m)(4 + 64 m³)/M + 16 m/M +
  (m + 2^m) n 2^{-M/8}`, where `e0` bounds `2^{-|C_c|}`, `b` the sizes `|CX X|` for `θ(X) > 1`,
  and `M` the means (the union bound over the six parts of `s130Fail`; stage 1 conditions on the
  arrows into `C`, stage 2 also on the arrows from `CX (rpat u)` into the blocks, `s059_stage`).
-/

namespace Modal.Random

open Finset

variable {m n : ℕ} {P : S130D m} {cc : Fin m → ℕ}

/-! ## Blocks -/

section Blocks

variable {w : ℕ} {S C : Finset (Fin n)}

lemma s130_R_notC {t : Fin m} {u : Fin n} (hu : u ∈ s112R w S C t) : u ∉ C := fun hC =>
  mem_compl.1 (s112_R_sub t hu) (mem_union_right _ hC)

lemma s130_R_notS {t : Fin m} {u : Fin n} (hu : u ∈ s112R w S C t) : u ∉ S := fun hS =>
  mem_compl.1 (s112_R_sub t hu) (mem_union_left _ hS)

lemma s130_R0_notC {u : Fin n} (hu : u ∈ s112R0 m w S C) : u ∉ C := fun hC =>
  mem_compl.1 (s112_R0_sub hu) (mem_union_right _ hC)

lemma s130_R0_notS {u : Fin n} (hu : u ∈ s112R0 m w S C) : u ∉ S := fun hS =>
  mem_compl.1 (s112_R0_sub hu) (mem_union_left _ hS)

lemma s130_R0_notR {t : Fin m} {u : Fin n} (hu : u ∈ s112R0 m w S C) :
    u ∉ s112R w S C t := fun h =>
  Finset.disjoint_left.1 (s112_W_Big_disj t) (mem_sdiff.1 h).1 (mem_sdiff.1 hu).1

lemma s130_R_eq {t t' : Fin m} {u : Fin n} (h : u ∈ s112R w S C t)
    (h' : u ∈ s112R w S C t') : t = t' := by
  by_contra hne
  exact Finset.disjoint_left.1 (s112_W_disj hne) (mem_sdiff.1 h).1 (mem_sdiff.1 h').1

end Blocks

/-! ## Dependencies -/

section Dep

variable {w : ℕ} {S C : Finset (Fin n)}

lemma s130_dep_F1 (pt : Fin n → Finset (Fin m)) :
    DependsOn (s130F1 P cc w S C pt) {i | ∃ u : Fin m, i.2 ∈ s112R w S C u} := by
  intro x y h
  unfold s130F1
  refine exists_congr fun u => and_congr_right fun _ => ?_
  rw [filter_congr (s := s130baseF P w S C pt u)
    (q := fun v => ∀ z ∈ s130CX P cc C (P.rpat u), y (z, v) = false)
    fun v hv => forall₂_congr fun z _ => by rw [h (z, v) ⟨u, s130_base_sub pt u hv⟩]]

/-- The coordinates read by stage 2. -/
def s130D2 (P : S130D m) (cc : Fin m → ℕ) (w : ℕ) (S C : Finset (Fin n)) :
    Set (Fin n × Fin n) :=
  {i | (∃ u ∈ P.first, i.1 ∉ s130CX P cc C (P.rpat u) ∧ i.2 ∈ s112R w S C u) ∨
    i.2 ∈ s112R0 m w S C}

lemma s130_dep_F2 {v : (Fin n → Finset (Fin m)) × (Fin m → Finset (Fin n))}
    (hv : s130G2 P cc w S C v) : DependsOn (s130F2 P cc w S C v) (s130D2 P cc w S C) := by
  intro x y h
  unfold s130F2
  refine or_congr ?_ ?_
  · refine exists_congr fun u => and_congr_right fun hu => exists_congr fun z =>
      and_congr_right fun hz => not_congr (exists_congr fun v' => and_congr_right fun hv' => ?_)
    rw [h (z, v') (Or.inl ⟨u, hu, mem_compl.1 hz, (hv.1 u hu).1 hv'⟩)]
  · refine exists_congr fun X => and_congr_right fun _ => exists_congr fun z =>
      and_congr_right fun _ => not_congr (exists_congr fun v' => and_congr_right fun hv' => ?_)
    rw [h (z, v') (Or.inr (mem_filter.1 hv').1)]

lemma s130_D2_K2 : s130D2 P cc w S C ⊆ (s130K2 P cc w S C)ᶜ := by
  rintro i (⟨u, -, hi1, hi2⟩ | hi) hK
  · rcases hK with hC | ⟨u', h1, h2⟩
    · exact s130_R_notC hi2 hC
    · rw [s130_R_eq hi2 h2] at hi1
      exact hi1 h1
  · rcases hK with hC | ⟨u', -, h2⟩
    · exact s130_R0_notC hi hC
    · exact s130_R0_notR hi h2

lemma s130_D2_S : s130D2 P cc w S C ⊆ {i : Fin n × Fin n | i.2 ∈ S}ᶜ := by
  rintro i (⟨u, -, -, hi⟩ | hi) hS
  · exact s130_R_notS hi hS
  · exact s130_R0_notS hi hS

/-- The failure event does not read the arrows into `S`. -/
lemma s130_dep_Fail (w : ℕ) (S C : Finset (Fin n)) (hCS : Disjoint C S) :
    DependsOn (s130Fail P cc w S C) {i : Fin n × Fin n | i.2 ∈ S}ᶜ := by
  intro x y h
  have hC : ∀ i : Fin n × Fin n, i.2 ∈ C → x i = y i := fun i hi =>
    h i fun hS => Finset.disjoint_left.1 hCS hi hS
  have hK2 : ∀ i ∈ s130K2 P cc w S C, x i = y i := by
    rintro i (hi | ⟨u, -, hi⟩)
    · exact hC i hi
    · exact h i (s130_R_notS hi)
  have hpat := s130_dep_pat (P := P) (cc := cc) hC
  have hg2 := s130_dep_g2 hK2
  have hrows : ∀ (R : Finset (Fin n)) (X : Finset (Fin m)),
      s130cnt R (s130CX P cc C X) x = s130cnt R (s130CX P cc C X) y := by
    intro R X
    unfold s130cnt
    rw [filter_congr (s := R) (q := fun u => ∀ v ∈ s130CX P cc C X, y (u, v) = false)
      fun u _ => forall₂_congr fun v hv => by rw [hC (u, v) (s130_CX_sub C X hv)]]
  have hdev : ∀ R X, s130DevR P cc C R X x ↔ s130DevR P cc C R X y := by
    intro R X
    unfold s130DevR
    simp only [hrows]
  unfold s130Fail
  rw [hpat, hg2]
  refine or_congr ?_ (or_congr ?_ (or_congr ?_ (or_congr ?_ (or_congr ?_ ?_))))
  · exact exists_congr fun c => and_congr_right fun _ =>
      s059_dep_exNoSee _ _ x y fun i hi => hC i (s130_part_sub C c hi.2)
  · exact exists_congr fun X => and_congr_right fun _ =>
      s059_dep_exNoSee _ _ x y fun i hi => hC i (s130_CX_sub C X hi.2)
  · exact exists_congr fun u => and_congr_right fun _ => hdev _ _
  · exact exists_congr fun X => and_congr_right fun _ => hdev _ _
  · exact and_congr_right fun _ => s130_dep_F1 _ x y fun i ⟨u, hi⟩ => h i (s130_R_notS hi)
  · exact and_congr_right fun hG => s130_dep_F2 hG x y fun i hi => h i (s130_D2_S hi)

end Dep

/-! ## Probabilities -/

lemma s130_card_fam (s : Finset (Finset (Fin m))) : (s.card : ℝ) ≤ 2 ^ m := by
  have := card_le_univ s
  rw [Fintype.card_finset, Fintype.card_fin] at this
  exact_mod_cast this

lemma s130_card_fin (s : Finset (Fin m)) : (s.card : ℝ) ≤ m := by
  have := card_le_univ s
  rw [Fintype.card_fin] at this
  exact_mod_cast this

lemma s130_mu_anti (R : Finset (Fin n)) {T T' : Finset (Fin n)} (h : T ⊆ T') :
    s130mu R T' ≤ s130mu R T := by
  unfold s130mu
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (card_le_card h)) (Nat.cast_nonneg _)

lemma s130_mu_nonneg (R T : Finset (Fin n)) : 0 ≤ s130mu R T := by
  unfold s130mu; positivity

/-- The deviation events of a region and a pattern. -/
lemma s130_pr_DevR (C R : Finset (Fin n)) (X : Finset (Fin m)) {M : ℝ} (hM : 0 < M)
    (hμ : M ≤ s130mu R (s130CX P cc C X)) :
    pr (1 / 2) (s130DevR P cc C R X) ≤ (4 + 64 * m ^ 3) / M := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set μ := s130mu R (s130CX P cc C X) with hμdef
  have hμ0 : 0 < μ := lt_of_lt_of_le hM hμ
  have b1 : pr (1 / 2) (fun x => 1 / 2 * μ ≤
      |s130cnt R (s130CX P cc C X) x - μ|) ≤ 4 / M := by
    have := s055_cheb_rows hp hp1 R (s130CX P cc C X) (s := 1 / 2 * μ) (by positivity)
    refine this.trans ?_
    change μ / (1 / 2 * μ) ^ 2 ≤ 4 / M
    rw [div_le_div_iff₀ (by positivity) hM]
    nlinarith
  have b2 : pr (1 / 2) (fun x => ∃ c ∈ P.K \ X, μ / (8 * m) ≤
      |s130cnt R (s130CX P cc C (insert c X)) x - s130mu R (s130CX P cc C (insert c X))|) ≤
      m * (64 * m ^ 2 / M) := by
    refine (s112_pr_exists_le _ _ (e := 64 * m ^ 2 / M) fun c _ => ?_).trans ?_
    · have hm : (1 : ℝ) ≤ m := by exact_mod_cast c.pos
      have hμ' : s130mu R (s130CX P cc C (insert c X)) ≤ μ :=
        s130_mu_anti R (biUnion_subset_biUnion_of_subset_left _ (subset_insert c X))
      have := s055_cheb_rows hp hp1 R (s130CX P cc C (insert c X)) (s := μ / (8 * m))
        (by positivity)
      refine this.trans ?_
      change s130mu R (s130CX P cc C (insert c X)) / (μ / (8 * m)) ^ 2 ≤ 64 * m ^ 2 / M
      have h0 := s130_mu_nonneg R (s130CX P cc C (insert c X))
      have hh : s130mu R (s130CX P cc C (insert c X)) * M ≤ μ * μ :=
        mul_le_mul hμ' hμ hM.le hμ0.le
      rw [div_le_div_iff₀ (by positivity) hM]
      have e : (μ / (8 * m)) ^ 2 = μ ^ 2 / (64 * m ^ 2) := by field_simp; ring
      rw [e, mul_div_assoc', le_div_iff₀ (by positivity)]
      nlinarith
    · exact mul_le_mul_of_nonneg_right (s130_card_fin _) (by positivity)
  have := pr_or_le hp hp1 (fun x => 1 / 2 * μ ≤ |s130cnt R (s130CX P cc C X) x - μ|)
    (fun x => ∃ c ∈ P.K \ X, μ / (8 * m) ≤
      |s130cnt R (s130CX P cc C (insert c X)) x - s130mu R (s130CX P cc C (insert c X))|)
  unfold s130DevR
  have e : (4 + 64 * (m : ℝ) ^ 3) / M = 4 / M + m * (64 * m ^ 2 / M) := by ring
  rw [e]
  linarith

set_option maxHeartbeats 1000000 in
-- the union bound over the six parts
/-- **The failure event is unlikely.** -/
theorem s130_pr_fail {w : ℕ} (S C : Finset (Fin n)) {M e0 b : ℝ} (hM : 0 < M) (he00 : 0 ≤ e0)
    (he0 : ∀ c ∈ P.K, (1 / 2 : ℝ) ^ (s130part P cc C c).card ≤ e0)
    (hb : ∀ X ∈ s130bad P, b ≤ (s130CX P cc C X).card)
    (hμu : ∀ u ∈ P.first, M ≤ s130mu (s112R w S C u) (s130CX P cc C (P.pat u)) *
      (1 - 1 / 2 : ℝ) ^ (s130CX P cc C (P.rpat u)).card)
    (hμ0 : ∀ X ∈ s130good P, M ≤ s130mu (s112R0 m w S C) (s130CX P cc C X)) :
    pr (1 / 2) (s130Fail P cc w S C) ≤
      m * (S ∪ C).card * e0 + 2 ^ m * (n * (1 / 2 : ℝ) ^ b) +
        (m + 2 ^ m) * ((4 + 64 * m ^ 3) / M) + m * (16 / M) +
        (m + 2 ^ m) * (n * (1 / 2 : ℝ) ^ (M / 8)) := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hpb : (0 : ℝ) ≤ n * (1 / 2 : ℝ) ^ b := by positivity
  have hpM : (0 : ℝ) ≤ n * (1 / 2 : ℝ) ^ (M / 8) := by positivity
  have hdev0 : (0 : ℝ) ≤ (4 + 64 * m ^ 3) / M := by positivity
  have hq1 : ∀ T : Finset (Fin n), (1 - 1 / 2 : ℝ) ^ T.card ≤ 1 := fun T =>
    pow_le_one₀ (by norm_num) (by norm_num)
  -- part 0
  have b0 : pr (1 / 2) (fun x => ∃ c ∈ P.K, ∃ u ∈ S ∪ C, ¬ s055Sees x u (s130part P cc C c)) ≤
      m * (S ∪ C).card * e0 := by
    refine (s112_pr_exists_le _ _ (e := (S ∪ C).card * e0) fun c hc => ?_).trans ?_
    · refine (s055_pr_exists_noSee hp hp1 _ _).trans ?_
      rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
      exact mul_le_mul_of_nonneg_left (he0 c hc) (Nat.cast_nonneg _)
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (s130_card_fin _) (by positivity)
  -- part 1
  have b1 : pr (1 / 2) (fun x => ∃ X ∈ s130bad P, ∃ u ∈ (S ∪ C)ᶜ,
      ¬ s055Sees x u (s130CX P cc C X)) ≤ 2 ^ m * (n * (1 / 2 : ℝ) ^ b) :=
    (s112_pr_exists_le _ _ fun X hX => s112_pr_noSee _ _ (hb X hX)).trans
      (mul_le_mul_of_nonneg_right (s130_card_fam _) hpb)
  -- parts 2 and 3
  have b2 : pr (1 / 2) (fun x => ∃ u ∈ P.first,
      s130DevR P cc C (s112R w S C u) (P.pat u) x) ≤ m * ((4 + 64 * m ^ 3) / M) := by
    refine (s112_pr_exists_le _ _ fun u hu => s130_pr_DevR C _ _ hM ?_).trans
      (mul_le_mul_of_nonneg_right (s130_card_fin _) hdev0)
    have := hμu u hu
    have h0 := s130_mu_nonneg (s112R w S C u) (s130CX P cc C (P.pat u))
    nlinarith [hq1 (s130CX P cc C (P.rpat u))]
  have b3 : pr (1 / 2) (fun x => ∃ X ∈ s130good P,
      s130DevR P cc C (s112R0 m w S C) X x) ≤ 2 ^ m * ((4 + 64 * m ^ 3) / M) :=
    (s112_pr_exists_le _ _ fun X hX => s130_pr_DevR C _ _ hM (hμ0 X hX)).trans
      (mul_le_mul_of_nonneg_right (s130_card_fam _) hdev0)
  -- part 4: stage 1
  have b4 : pr (1 / 2) (fun x => s130G1 P cc w S C (s130pat P cc C x) ∧
      s130F1 P cc w S C (s130pat P cc C x) x) ≤ m * (16 / M) := by
    refine s059_stage hp hp1 (K := {i : Fin n × Fin n | i.2 ∈ C}) (s130pat P cc C)
      (fun x y h => s130_dep_pat fun i hi => h i hi) (s130G1 P cc w S C)
      (s130F1 P cc w S C) (fun pt _ => (s130_dep_F1 pt).mono ?_) (by positivity) ?_
    · rintro i ⟨u, hu⟩ hC
      exact s130_R_notC hu hC
    · intro pt hG
      refine (s112_pr_exists_le _ _ (e := 16 / M) fun u hu => ?_).trans
        (mul_le_mul_of_nonneg_right (s130_card_fin _) (by positivity))
      set B := s130baseF P w S C pt u
      set T := s130CX P cc C (P.rpat u)
      have hB := hG u hu
      have hMu := hμu u hu
      have hqT : 0 < (1 - 1 / 2 : ℝ) ^ T.card := by positivity
      have hBq : M / 4 ≤ B.card * (1 - 1 / 2 : ℝ) ^ T.card := by
        have := mul_le_mul_of_nonneg_right hB hqT.le
        linarith
      have hpos : 0 < B.card * (1 - 1 / 2 : ℝ) ^ T.card := by linarith
      have := s059_dev_cols hp hp1 B T (δ := 1 / 2) (by norm_num) hpos
      refine this.trans ?_
      rw [div_le_div_iff₀ (by positivity) hM]
      nlinarith
  -- part 5: stage 2
  have b5 : pr (1 / 2) (fun x => s130G2 P cc w S C (s130g2 P cc w S C x) ∧
      s130F2 P cc w S C (s130g2 P cc w S C x) x) ≤
      (m + 2 ^ m) * (n * (1 / 2 : ℝ) ^ (M / 8)) := by
    refine s059_stage hp hp1 (K := s130K2 P cc w S C) (s130g2 P cc w S C)
      (fun x y h => s130_dep_g2 h) (s130G2 P cc w S C)
      (s130F2 P cc w S C) (fun v hv => (s130_dep_F2 hv).mono s130_D2_K2) (by positivity) ?_
    intro v hv
    have ba : pr (1 / 2) (fun x => ∃ u ∈ P.first, ∃ y ∈ (s130CX P cc C (P.rpat u))ᶜ,
        ¬ s055Sees x y (v.2 u)) ≤ m * (n * (1 / 2 : ℝ) ^ (M / 8)) := by
      refine (s112_pr_exists_le _ _ fun u hu => s112_pr_noSee _ _ ?_).trans
        (mul_le_mul_of_nonneg_right (s130_card_fin _) hpM)
      have := (hv.1 u hu).2
      have := hμu u hu
      linarith
    have bb : pr (1 / 2) (fun x => ∃ X ∈ s130good P, ∃ y ∈ (univ : Finset (Fin n)),
        ¬ s055Sees x y ((s112R0 m w S C).filter fun y => v.1 y = X)) ≤
        2 ^ m * (n * (1 / 2 : ℝ) ^ (M / 8)) := by
      refine (s112_pr_exists_le _ _ fun X hX => s112_pr_noSee _ _ ?_).trans
        (mul_le_mul_of_nonneg_right (s130_card_fam _) hpM)
      have := hv.2 X hX
      have := hμ0 X hX
      linarith
    have := pr_or_le hp hp1 (fun x => ∃ u ∈ P.first, ∃ y ∈ (s130CX P cc C (P.rpat u))ᶜ,
        ¬ s055Sees x y (v.2 u)) (fun x => ∃ X ∈ s130good P, ∃ y ∈ (univ : Finset (Fin n)),
        ¬ s055Sees x y ((s112R0 m w S C).filter fun y => v.1 y = X))
    unfold s130F2
    linarith
  have o1 := pr_or_le hp hp1 (fun x => ∃ c ∈ P.K, ∃ u ∈ S ∪ C,
    ¬ s055Sees x u (s130part P cc C c)) (fun x => (∃ X ∈ s130bad P, ∃ u ∈ (S ∪ C)ᶜ,
      ¬ s055Sees x u (s130CX P cc C X)) ∨
    (∃ u ∈ P.first, s130DevR P cc C (s112R w S C u) (P.pat u) x) ∨
    (∃ X ∈ s130good P, s130DevR P cc C (s112R0 m w S C) X x) ∨
    (s130G1 P cc w S C (s130pat P cc C x) ∧ s130F1 P cc w S C (s130pat P cc C x) x) ∨
    (s130G2 P cc w S C (s130g2 P cc w S C x) ∧ s130F2 P cc w S C (s130g2 P cc w S C x) x))
  have o2 := pr_or_le hp hp1 (fun x => ∃ X ∈ s130bad P, ∃ u ∈ (S ∪ C)ᶜ,
      ¬ s055Sees x u (s130CX P cc C X)) (fun x =>
    (∃ u ∈ P.first, s130DevR P cc C (s112R w S C u) (P.pat u) x) ∨
    (∃ X ∈ s130good P, s130DevR P cc C (s112R0 m w S C) X x) ∨
    (s130G1 P cc w S C (s130pat P cc C x) ∧ s130F1 P cc w S C (s130pat P cc C x) x) ∨
    (s130G2 P cc w S C (s130g2 P cc w S C x) ∧ s130F2 P cc w S C (s130g2 P cc w S C x) x))
  have o3 := pr_or_le hp hp1
    (fun x => ∃ u ∈ P.first, s130DevR P cc C (s112R w S C u) (P.pat u) x) (fun x =>
    (∃ X ∈ s130good P, s130DevR P cc C (s112R0 m w S C) X x) ∨
    (s130G1 P cc w S C (s130pat P cc C x) ∧ s130F1 P cc w S C (s130pat P cc C x) x) ∨
    (s130G2 P cc w S C (s130g2 P cc w S C x) ∧ s130F2 P cc w S C (s130g2 P cc w S C x) x))
  have o4 := pr_or_le hp hp1
    (fun x => ∃ X ∈ s130good P, s130DevR P cc C (s112R0 m w S C) X x) (fun x =>
    (s130G1 P cc w S C (s130pat P cc C x) ∧ s130F1 P cc w S C (s130pat P cc C x) x) ∨
    (s130G2 P cc w S C (s130g2 P cc w S C x) ∧ s130F2 P cc w S C (s130g2 P cc w S C x) x))
  have o5 := pr_or_le hp hp1
    (fun x => s130G1 P cc w S C (s130pat P cc C x) ∧ s130F1 P cc w S C (s130pat P cc C x) x)
    (fun x =>
    s130G2 P cc w S C (s130g2 P cc w S C x) ∧ s130F2 P cc w S C (s130g2 P cc w S C x) x)
  unfold s130Fail
  linarith

end Modal.Random
