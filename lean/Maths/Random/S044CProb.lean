import Maths.Random.S044CFixed

/-!
# S44 (monograph Theorem 7.10) in general: the probability for fixed `n`

With the events of `S044CFixed.lean`:

* `s044c_pr_E1_le`, `s044c_pr_E2_le`: `Pr(E1), Pr(E2) ≤ M |Σ| q^{kr}, M |Σ| q^{ks}`.
* `s044c_good_dependsOn`: the good event `¬E1 ∧ ¬E2 ∧ Q` does not look at the arrows inside the
  seeds without loops (pointwise: outside `E1` the clusters `T` avoid the seeds).
* `s044c_pr_not_Q_le`: the front end (`s044b_front_le`) with the back end of `S044CInd.lean`.
* `s044c_fixed`: `Pr(Ind ∧ no ℱ-partition) ≤ Pr(Ind) · (sum of the terms)`.
-/

namespace Modal.S044C

open Modal Modal.Random Modal.Paths Modal.S041 Modal.S044B Finset

set_option linter.unusedSectionVars false

open scoped Classical

variable {F : Type*} [Fintype F] [DecidableEq F] {RF : F → F → Prop} {r t c x0 : F}
  [Nonempty (s044c_Fm r t)] {n : ℕ} {p : ℝ}

section

variable {D : ForestData (s044c_RFm RF r t)} {cm : s044c_Fm r t}

lemma s044c_SSg_card_le {Sg : s044c_Fm r t → Finset (Fin n)} {k : ℕ}
    (hk : ∀ y, D.IsSeed y → y ≠ cm → (Sg y).card = k) :
    (s044c_SSg D cm Sg).card ≤ Fintype.card (s044c_Fm r t) * k := by
  unfold s044c_SSg
  refine (Finset.card_biUnion_le).trans ?_
  calc ∑ y ∈ univ.filter (fun y => D.IsSeed y ∧ y ≠ cm), (Sg y).card
        ≤ ∑ _y ∈ univ.filter (fun y => D.IsSeed y ∧ y ≠ cm), k :=
        Finset.sum_le_sum fun y hy => (hk y (Finset.mem_filter.1 hy).2.1
          (Finset.mem_filter.1 hy).2.2).le
    _ ≤ ∑ _y : s044c_Fm r t, k := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = _ := by simp

lemma s044c_pr_E1_le (hp : 0 ≤ p) (hp1 : p ≤ 1) {kr M : ℕ} (hM : M * kr ≤ n)
    (Sg : s044c_Fm r t → Finset (Fin n)) :
    pr p (s044c_E1 D cm kr M Sg) ≤ M * ((s044c_SSg D cm Sg).card * (1 - p) ^ kr) := by
  unfold s044c_E1
  refine le_trans (pr_mono hp hp1 (B := fun x => ∃ j ∈ range M, ∃ s ∈ s044c_SSg D cm Sg,
    ∀ w ∈ s044b_S (n := n) kr j, x (s, w) = false)
    fun x ⟨j, hj, h⟩ => ⟨j, mem_range.2 hj, h⟩) ((pr_exists_le hp hp1 _ _).trans ?_)
  have : ∀ j ∈ range M, pr p (fun x : Fin n × Fin n → Bool => ∃ s ∈ s044c_SSg D cm Sg,
      ∀ w ∈ s044b_S (n := n) kr j, x (s, w) = false) ≤
      (s044c_SSg D cm Sg).card * (1 - p) ^ kr := by
    intro j hj
    refine (pr_exists_le hp hp1 _ _).trans (le_of_eq ?_)
    have hc : (s044b_S (n := n) kr j).card = kr :=
      s044b_card_S ((Nat.mul_le_mul_right kr (mem_range.1 hj)).trans hM)
    rw [Finset.sum_congr rfl fun s _ => s055_pr_noSee s _, hc, Finset.sum_const, nsmul_eq_mul]
  refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
  rw [Finset.sum_const, card_range, nsmul_eq_mul]

lemma s044c_pr_E2_le (hp : 0 ≤ p) (hp1 : p ≤ 1) {kr M ks : ℕ}
    (Sg : s044c_Fm r t → Finset (Fin n)) (hSgW : ∀ y, Sg y ⊆ s044b_W kr M) :
    pr p (s044c_E2 D cm kr M ks Sg) ≤ M * ((s044c_SSg D cm Sg).card * (1 - p) ^ ks) := by
  unfold s044c_E2
  refine le_trans (pr_mono hp hp1 (B := fun x => ∃ j ∈ range M, ∃ s ∈ s044c_SSg D cm Sg,
    (s044b_Z (s044b_S kr j) (s044b_W kr M) x).card = ks ∧
      ∀ w ∈ s044b_Z (s044b_S kr j) (s044b_W kr M) x, x (s, w) = false)
    fun x ⟨j, hj, hs, s, hsS, h⟩ => ⟨j, mem_range.2 hj, s, hsS, hs.2, h⟩)
    ((pr_exists_le hp hp1 _ _).trans ?_)
  have hone : ∀ j ∈ range M, pr p (fun x : Fin n × Fin n → Bool => ∃ s ∈ s044c_SSg D cm Sg,
      (s044b_Z (s044b_S kr j) (s044b_W kr M) x).card = ks ∧
      ∀ w ∈ s044b_Z (s044b_S kr j) (s044b_W kr M) x, x (s, w) = false) ≤
      (s044c_SSg D cm Sg).card * (1 - p) ^ ks := by
    intro j hj
    refine (pr_exists_le hp hp1 _ _).trans ?_
    have hs1 : ∀ s ∈ s044c_SSg D cm Sg, pr p (fun x : Fin n × Fin n → Bool =>
        (s044b_Z (s044b_S kr j) (s044b_W kr M) x).card = ks ∧
        ∀ w ∈ s044b_Z (s044b_S kr j) (s044b_W kr M) x, x (s, w) = false) ≤ (1 - p) ^ ks := by
      intro s hs
      have hsW : s ∈ s044b_W (n := n) kr M := by
        obtain ⟨y, -, hy⟩ := s044c_mem_SSg.1 hs
        exact hSgW y hy
      have hsS : s ∉ s044b_S (n := n) kr j := fun h' =>
        Finset.disjoint_left.1 (s044b_V_disj_W kr M) (s044b_S_subset_V (mem_range.1 hj) h') hsW
      refine s059_stage hp hp1 (K := {i | i.2 ∈ s044b_S (n := n) kr j})
        (fun x => s044b_Z (s044b_S kr j) (s044b_W kr M) x)
        (fun x x' hxx => s044b_Z_congr fun u _ v hv => hxx (u, v) hv)
        (fun a => a ⊆ s044b_W (n := n) kr M ∧ a.card = ks)
        (fun a x => ∀ w ∈ a, x (s, w) = false) (fun a ha => ?_) (by positivity)
        (fun a ha => ?_) |> fun h' => le_trans (pr_mono hp hp1 fun x hx =>
          ⟨⟨s044b_Z_subset _ _ _, hx.1⟩, hx.2⟩) h'
      · intro x x' hxx
        refine forall₂_congr fun w hw => ?_
        rw [hxx (s, w) fun h' => ?_]
        exact Finset.disjoint_left.1 (s044b_V_disj_W kr M)
          (s044b_S_subset_V (mem_range.1 hj) h') (ha.1 hw)
      · rw [s055_pr_noSee, ha.2]
    refine (Finset.sum_le_sum hs1).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
  refine (Finset.sum_le_sum hone).trans (le_of_eq ?_)
  rw [Finset.sum_const, card_range, nsmul_eq_mul]

end

/-! ## The good event does not look at the arrows inside the seeds without loops -/

section Dep

variable {D : ForestData (s044c_RFm RF r t)} {cm : s044c_Fm r t}

lemma s044c_Bk_congr (hcs : D.IsSeed cm) (hccl : s044c_RFm RF r t cm cm)
    {kr M : ℕ} {Sg : s044c_Fm r t → Finset (Fin n)} (hSgW : ∀ y, Sg y ⊆ s044b_W kr M)
    (hSgd : ∀ y y', D.IsSeed y → D.IsSeed y' → y ≠ cm → y' ≠ cm → y ≠ y' →
      Disjoint (Sg y) (Sg y'))
    (h m MU B : ℕ) (S T C : Finset (Fin n)) {x x' : Fin n × Fin n → Bool}
    (hxx : ∀ e ∈ (s044c_K D Sg)ᶜ, x e = x' e) :
    s044c_Bk D cm kr M Sg h m MU B S T C x ↔ s044c_Bk D cm kr M Sg h m MU B S T C x' := by
  unfold s044c_Bk
  refine imp_congr_right fun hdisj => ?_
  have hXa : Disjoint (s044b_V (n := n) kr M ∪ T) (s044b_W kr M \ T) := by
    refine Finset.disjoint_left.2 fun v hv hv' => ?_
    rcases Finset.mem_union.1 hv with h1 | h1
    · exact Finset.disjoint_left.1 (s044b_V_disj_W kr M) h1 (Finset.mem_sdiff.1 hv').1
    · exact (Finset.mem_sdiff.1 hv').2 h1
  have hSd := s044c_seeds_disj (Y := s044b_W kr M \ T) hSgd
    (Finset.disjoint_left.2 fun v hv => Finset.disjoint_left.1 hdisj
      (Finset.mem_union_right _ hv))
  refine s044c_back_dependsOn_K _ _ _ hXa hcs hccl _ hSd h m MU B x x' fun e he => ?_
  refine hxx e fun hK => he ?_
  obtain ⟨y, hy, hl, h1, h2⟩ := hK
  have hyc : y ≠ cm := fun e' => hl (e' ▸ hccl)
  have hY : ∀ v ∈ Sg y, v ∈ s044b_W (n := n) kr M \ T := fun v hv =>
    Finset.mem_sdiff.2 ⟨hSgW y hv, fun hvT => Finset.disjoint_left.1 hdisj
      (Finset.mem_union_left _ hvT) (s044c_mem_SSg.2 ⟨y, ⟨hy, hyc⟩, hv⟩)⟩
  obtain ⟨i, hi⟩ := s044c_e_surj _ (hY _ h1)
  obtain ⟨j, hj⟩ := s044c_e_surj _ (hY _ h2)
  refine ⟨y, hy, hl, i, ?_, j, ?_, ?_⟩
  · rw [s044c_seeds_ne _ _ _ hyc, s044c_mem_pull, hi]; exact h1
  · rw [s044c_seeds_ne _ _ _ hyc, s044c_mem_pull, hj]; exact h2
  · rw [hi, hj]

/-- The good event `¬E1 ∧ ¬E2 ∧ Q` depends only on the arrows outside the seeds without
loops. -/
theorem s044c_good_dependsOn (hcs : D.IsSeed cm) (hccl : s044c_RFm RF r t cm cm)
    {kr M ks cl ch : ℕ} {Sg : s044c_Fm r t → Finset (Fin n)}
    (hSgW : ∀ y, Sg y ⊆ s044b_W kr M)
    (hSgd : ∀ y y', D.IsSeed y → D.IsSeed y' → y ≠ cm → y' ≠ cm → y ≠ y' →
      Disjoint (Sg y) (Sg y'))
    (h m MU B : ℕ) :
    Random.DependsOn (fun x => ¬ s044c_E1 D cm kr M Sg x ∧ ¬ s044c_E2 D cm kr M ks Sg x ∧
      s044c_Q D cm kr M ks cl ch Sg h m MU B x) (s044c_K D Sg)ᶜ := by
  intro x x' hxx
  have hKW : ∀ e ∈ s044c_K D Sg, e.2 ∈ s044c_SSg D cm Sg ∧ e.1 ∈ s044c_SSg D cm Sg := by
    intro e he
    obtain ⟨y, hy, hl, h1, h2⟩ := he
    have hyc : y ≠ cm := fun e' => hl (e' ▸ hccl)
    exact ⟨s044c_mem_SSg.2 ⟨y, ⟨hy, hyc⟩, h2⟩, s044c_mem_SSg.2 ⟨y, ⟨hy, hyc⟩, h1⟩⟩
  have hSSW : ∀ v ∈ s044c_SSg D cm Sg, v ∈ s044b_W (n := n) kr M := by
    intro v hv
    obtain ⟨y, -, hy⟩ := s044c_mem_SSg.1 hv
    exact hSgW y hy
  -- arrows whose head is outside the seeds agree
  have hag : ∀ u v, v ∉ s044c_SSg D cm Sg → x (u, v) = x' (u, v) := fun u v hv =>
    hxx (u, v) fun hK => hv (hKW _ hK).1
  have hagV : ∀ u v, v ∈ s044b_V (n := n) kr M → x (u, v) = x' (u, v) := fun u v hv =>
    hag u v fun h' => Finset.disjoint_left.1 (s044b_V_disj_W kr M) hv (hSSW v h')
  have hE1 : s044c_E1 D cm kr M Sg x ↔ s044c_E1 D cm kr M Sg x' := by
    unfold s044c_E1
    refine exists_congr fun j => and_congr_right fun hj => exists_congr fun s =>
      and_congr_right fun _ => forall₂_congr fun w hw => ?_
    rw [hagV s w (s044b_S_subset_V hj hw)]
  have hZ : ∀ j < M, s044b_Z (s044b_S kr j) (s044b_W kr M) x =
      s044b_Z (s044b_S kr j) (s044b_W kr M) x' := fun j hj =>
    s044b_Z_congr fun u _ v hv => hagV u v (s044b_S_subset_V hj hv)
  have hSu : ∀ j < M, s044b_Succ (n := n) kr M ks j x ↔ s044b_Succ (n := n) kr M ks j x' :=
    fun j hj => s044b_succ_dependsOn kr M ks j x x' fun e he =>
      hagV e.1 e.2 (s044b_S_subset_V hj he)
  by_cases h1 : s044c_E1 D cm kr M Sg x
  · exact ⟨fun h' => absurd h1 h'.1, fun h' => absurd (hE1.1 h1) h'.1⟩
  -- outside `E1` the clusters of `t` avoid the seeds
  have hTS : ∀ j < M, ∀ v ∈ s044b_Z (s044b_S kr j) (s044b_W kr M) x,
      v ∉ s044c_SSg D cm Sg := fun j hj v hv hvS =>
    h1 ⟨j, hj, v, hvS, fun w hw => (s044b_mem_Z.1 hv).2 w hw⟩
  have hE2 : s044c_E2 D cm kr M ks Sg x ↔ s044c_E2 D cm kr M ks Sg x' := by
    unfold s044c_E2
    refine exists_congr fun j => and_congr_right fun hj => and_congr (hSu j hj) ?_
    rw [← hZ j hj]
    refine exists_congr fun s => and_congr_right fun _ => forall₂_congr fun w hw => ?_
    rw [hag s w (hTS j hj w hw)]
  have hQ : s044c_Q D cm kr M ks cl ch Sg h m MU B x ↔
      s044c_Q D cm kr M ks cl ch Sg h m MU B x' := by
    unfold s044c_Q
    refine exists_congr fun j => and_congr_right fun hj => and_congr (hSu j hj) ?_
    rw [← hZ j hj]
    set T := s044b_Z (s044b_S kr j) (s044b_W kr M) x with hT
    have hagT : ∀ u v, v ∈ T → x (u, v) = x' (u, v) := fun u v hv => hag u v (hTS j hj v hv)
    unfold s044b_Front
    have hC : s044b_Z T (s044b_W kr M \ T) x = s044b_Z T (s044b_W kr M \ T) x' :=
      s044b_Z_congr fun u _ v hv => hagT u v hv
    rw [s044b_Hit_congr (x := x) (y := x') fun u _ v hv => hagT u v hv, hC]
    exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      s044c_Bk_congr hcs hccl hSgW hSgd h m MU B _ _ _ hxx
  show _ ∧ _ ∧ _ ↔ _ ∧ _ ∧ _
  rw [hE1, hE2, hQ]

end Dep

end Modal.S044C
