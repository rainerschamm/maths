import Maths.Random.S166Part147
import Maths.Random.S093First

/-!
# S166, part 3: the configurations of Theorem 93 with further complete points

For Corollary 166 (b). The frame `ℱ^{+r}` is `s081Plus RF r`.

* `s166_partition93`: the partition of Theorem 93 (`s093_partition`; the proof is copied) for
  the explicit map `s093map`; its central cluster is `Pre(v) \ S`.
* `s166F93`, the **block failure event**: some point `w` and some block `W_i` (a residue class
  mod `r + 1`) such that `w` sends no arrow to a point of `W_i` outside `S` that sees `v`. It
  reads only arrows that `H_ω` does not read, and `Pr(H_ω ∧ (Fail_ω ∨ BlockFail_ω)) ≤
  Pr(H_ω) (2n(3/4)^{n-|S|} + (r+1) n (3/4)^m)` when every block has at least `m` points
  outside `S` (`s166_pr_H_fail93`).
* `s166_plus93`: `H_ω` without failure and block failure gives an `ℱ^{+r}`-partition.
* `s166_prob_ge93`: Paley–Zygmund at a fixed size (`s093_prob_ge` for `ℱ^{+r}`).

The book applies Lemma 163 with `V = {v}`, `X = 𝒰` on the event `E_{r,1}`; here, as in the
Lean proof of Theorem 93, the event is replaced by a per-configuration event independent of
`H_ω`, so that the same second moment and the same constant `c_*` serve.
-/

namespace Modal.Random

open Modal Modal.Paths Finset

variable {n : ℕ}

section Frame

variable {X : Type*} {RF : X → X → Prop} {cx ch cy cr cq ct : X}

set_option maxHeartbeats 1000000 in
-- one long case analysis (copied from `s093_partition`)
/-- **A configuration gives a partition**, with the map `s093map` (`s093_partition`, whose
proof this is). -/
theorem s166_partition93 (H : S093Hyp RF cx ch cy cr cq ct) {β : Fin 4 → Bool}
    (hβ0 : RF cy cy ↔ β 0 = true) (hβ1 : RF cr cy ↔ β 1 = true) (hβ2 : RF cq cy ↔ β 2 = true)
    (hβ3 : RF ct cy ↔ β 3 = true) {k s : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s)
    {ω : Fin 4 → Finset (Fin n)} (hω : ω ∈ s062Cfg n (s093sz k s)) {v : Fin n}
    (hv : ω 0 = {v})
    {xs : Fin n × Fin n → Bool} (hH : s093H β ω xs) (hF : ¬ s093Fail ω xs) :
    Function.Surjective (s093map cx ch cy cr cq ct ω v xs) ∧
      IsPMorphism (fun u w : Fin n => xs (u, w) = true) RF
        (s093map cx ch cy cr cq ct ω v xs) := by
  classical
  obtain ⟨dxh, dxy, dxr, dxq, dxt, dhy, dhr, dhq, dht, dyr, dyq, dyt, drq, drt, dqt⟩ :=
    H.distinct
  have hv0 : v ∈ ω 0 := by rw [hv]; simp
  have d := fun {i j : Fin 4} (h : i ≠ j) {u : Fin n} (hu : u ∈ ω i) => s093_not_mem hω h hu
  have hS : ∀ u, u ∈ s062U ω ↔ u ∈ ω 0 ∨ u ∈ ω 1 ∨ u ∈ ω 2 ∨ u ∈ ω 3 := fun u => by
    rw [s062_mem_U]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr (Or.inl hi)
      · exact Or.inr (Or.inr (Or.inl hi))
      · exact Or.inr (Or.inr (Or.inr hi))
    · rintro (h | h | h | h) <;> exact ⟨_, h⟩
  set f := s093map cx ch cy cr cq ct ω v xs with hfdef
  have f0 : ∀ u, f u = cy ↔ u ∈ ω 0 := fun u => by
    simp only [f, s093map]
    by_cases h0 : u ∈ ω 0
    · simp [h0]
    · simp only [h0, ite_false, iff_false]
      split_ifs <;> first
        | exact dyr.symm | exact dyq.symm | exact dyt.symm | exact dxy | exact dhy
  have f1 : ∀ u, f u = cr ↔ u ∈ ω 1 := fun u => by
    simp only [f, s093map]
    by_cases h1 : u ∈ ω 1
    · simp [h1, d (by decide : (1 : Fin 4) ≠ 0) h1]
    · simp only [h1, iff_false]
      split_ifs <;> first
        | exact dyr | exact drq.symm | exact drt.symm | exact dxr | exact dhr
        | exact False.elim ‹False›
  have f2 : ∀ u, f u = cq ↔ u ∈ ω 2 := fun u => by
    simp only [f, s093map]
    by_cases h2 : u ∈ ω 2
    · simp [h2, d (by decide : (2 : Fin 4) ≠ 0) h2, d (by decide : (2 : Fin 4) ≠ 1) h2]
    · simp only [h2, iff_false]
      split_ifs <;> first
        | exact dyq | exact drq | exact dqt.symm | exact dxq | exact dhq
        | exact False.elim ‹False›
  have f3 : ∀ u, f u = ct ↔ u ∈ ω 3 := fun u => by
    simp only [f, s093map]
    by_cases h3 : u ∈ ω 3
    · simp [h3, d (by decide : (3 : Fin 4) ≠ 0) h3, d (by decide : (3 : Fin 4) ≠ 1) h3,
        d (by decide : (3 : Fin 4) ≠ 2) h3]
    · simp only [h3, iff_false]
      split_ifs <;> first
        | exact dyt | exact drt | exact dqt | exact dxt | exact dht
        | exact False.elim ‹False›
  have fx : ∀ u, f u = cx ↔ u ∉ s062U ω ∧ xs (u, v) = true := fun u => by
    simp only [f, s093map, hS, not_or]
    by_cases h0 : u ∈ ω 0
    · simp [h0, dxy.symm]
    by_cases h1 : u ∈ ω 1
    · simp [h0, h1, dxr.symm]
    by_cases h2 : u ∈ ω 2
    · simp [h0, h1, h2, dxq.symm]
    by_cases h3 : u ∈ ω 3
    · simp [h0, h1, h2, h3, dxt.symm]
    by_cases hx : xs (u, v) = true
    · simp [h0, h1, h2, h3, hx]
    · simp [h0, h1, h2, h3, hx, dxh.symm]
  have fh : ∀ u, f u = ch ↔ u ∉ s062U ω ∧ xs (u, v) = false := fun u => by
    simp only [f, s093map, hS, not_or]
    by_cases h0 : u ∈ ω 0
    · simp [h0, dhy.symm]
    by_cases h1 : u ∈ ω 1
    · simp [h0, h1, dhr.symm]
    by_cases h2 : u ∈ ω 2
    · simp [h0, h1, h2, dhq.symm]
    by_cases h3 : u ∈ ω 3
    · simp [h0, h1, h2, h3, dht.symm]
    by_cases hx : xs (u, v) = true
    · simp [h0, h1, h2, h3, hx, dxh]
    · simp [h0, h1, h2, h3, hx]
  -- the failure event fails
  simp only [s093Fail, not_exists, not_and, not_or, not_forall, not_not] at hF
  have hF' := hF v hv0
  -- pattern facts
  have pat : ∀ u, u ∈ s062U ω → xs (u, v) = s093val β ω u v := fun u hu =>
    (hH u).1 v (by simp [s093C, hu, hv0])
  have forb : ∀ u a, a ∈ s093F ω u → xs (u, a) = false := fun u a ha => by
    rw [(hH u).1 a (mem_union_left _ ha)]
    have : a ∉ ω 0 := fun h0 => Finset.disjoint_left.1 (s093_F_disj_V hω u) ha h0
    simp [s093val, this]
  have hits : ∀ u (i : Fin 3), i ∈ s093I ω u → ∃ a ∈ s093X ω i, xs (u, a) = true := by
    intro u i hi
    have := (hH u).2 i hi
    simp only [s200N, not_forall] at this
    obtain ⟨a, ha, h⟩ := this
    exact ⟨a, ha, by simpa using h⟩
  have hne : ∀ i : Fin 4, i ≠ 0 → (ω i).Nonempty := fun i hi => by
    rw [← card_pos, s093_card hω]
    fin_cases i <;> simp [s093sz] at hi ⊢ <;> omega
  refine s166_pm RF xs f (fun c => univ.filter fun u => f u = c)
    (fun u c => by simp) ?_ ?_ ?_
  · -- nonempty clusters
    intro c
    rcases H.points c with hc | hc | hc | hc | hc | hc <;> subst hc
    · obtain ⟨a, ha, h1, h2⟩ := (hF' v).1
      exact ⟨a, by simp [(fx a).2 ⟨Finset.mem_compl.1 ha, h2⟩]⟩
    · obtain ⟨a, ha, h1, h2⟩ := (hF' v).2
      exact ⟨a, by simp [(fh a).2 ⟨Finset.mem_compl.1 ha, h2⟩]⟩
    · exact ⟨v, by simp [(f0 v).2 hv0]⟩
    · obtain ⟨u, hu⟩ := hne 1 (by decide); exact ⟨u, by simp [(f1 u).2 hu]⟩
    · obtain ⟨u, hu⟩ := hne 2 (by decide); exact ⟨u, by simp [(f2 u).2 hu]⟩
    · obtain ⟨u, hu⟩ := hne 3 (by decide); exact ⟨u, by simp [(f3 u).2 hu]⟩
  · -- no arrows where the frame has none
    intro a b hab u hu w hw
    simp only [mem_filter, mem_univ, true_and] at hu hw
    subst hu hw
    rcases s093_noArrow H hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩
    · have : w = v := by have := (f0 w).1 h2; rw [hv] at this; simpa using this
      rw [this]; exact ((fh u).1 h1).2
    · have hu := (f1 u).1 h1; have hw := (f2 w).1 h2
      exact forb u w (by simp [s093F, hu, hw])
    · have hu := (f2 u).1 h1; have hw := (f1 w).1 h2
      exact forb u w (by simp [s093F, hu, hw, d (by decide : (2 : Fin 4) ≠ 1) hu])
    · have hu := (f3 u).1 h1; have hw := (f2 w).1 h2
      exact forb u w (by simp [s093F, hu, hw, d (by decide : (3 : Fin 4) ≠ 1) hu,
        d (by decide : (3 : Fin 4) ≠ 2) hu])
    · have hw : w = v := by have := (f0 w).1 h2; rw [hv] at this; simpa using this
      subst hw
      rcases h1 with h1 | h1 | h1 | h1
      · have hu := (f0 u).1 h1
        rw [pat u (s093_mem_S hu)]
        have : β 0 = false := by
          cases e : β 0
          · rfl
          · exact absurd (hβ0.2 e) (by rwa [h1, h2] at hab)
        simp [s093val, hu, hv0, this]
      · have hu := (f1 u).1 h1
        rw [pat u (s093_mem_S hu)]
        have : β 1 = false := by
          cases e : β 1
          · rfl
          · exact absurd (hβ1.2 e) (by rwa [h1, h2] at hab)
        simp [s093val, hu, hv0, this, d (by decide : (1 : Fin 4) ≠ 0) hu]
      · have hu := (f2 u).1 h1
        rw [pat u (s093_mem_S hu)]
        have : β 2 = false := by
          cases e : β 2
          · rfl
          · exact absurd (hβ2.2 e) (by rwa [h1, h2] at hab)
        simp [s093val, hu, hv0, this, d (by decide : (2 : Fin 4) ≠ 0) hu,
          d (by decide : (2 : Fin 4) ≠ 1) hu]
      · have hu := (f3 u).1 h1
        rw [pat u (s093_mem_S hu)]
        have : β 3 = false := by
          cases e : β 3
          · rfl
          · exact absurd (hβ3.2 e) (by rwa [h1, h2] at hab)
        simp [s093val, hv0, this, d (by decide : (3 : Fin 4) ≠ 0) hu,
          d (by decide : (3 : Fin 4) ≠ 1) hu, d (by decide : (3 : Fin 4) ≠ 2) hu]
  · -- arrows where the frame has them
    intro a c hac u hu
    simp only [mem_filter, mem_univ, true_and] at hu ⊢
    subst hu
    rcases H.points c with hc | hc | hc | hc | hc | hc <;> subst hc
    · obtain ⟨w, hw, h1, h2⟩ := (hF' u).1
      exact ⟨w, (fx w).2 ⟨Finset.mem_compl.1 hw, h2⟩, h1⟩
    · obtain ⟨w, hw, h1, h2⟩ := (hF' u).2
      exact ⟨w, (fh w).2 ⟨Finset.mem_compl.1 hw, h2⟩, h1⟩
    · -- `c = y`
      refine ⟨v, (f0 v).2 hv0, ?_⟩
      rcases H.points (f u) with e | e | e | e | e | e
      · exact ((fx u).1 e).2
      · exact absurd (e ▸ hac) H.p1.2.2.2.1
      · have hu := (f0 u).1 e
        rw [pat u (s093_mem_S hu)]
        simp [s093val, hu, hv0, hβ0.1 (e ▸ hac)]
      · have hu := (f1 u).1 e
        rw [pat u (s093_mem_S hu)]
        simp [s093val, hu, hv0, hβ1.1 (e ▸ hac), d (by decide : (1 : Fin 4) ≠ 0) hu]
      · have hu := (f2 u).1 e
        rw [pat u (s093_mem_S hu)]
        simp [s093val, hu, hv0, hβ2.1 (e ▸ hac), d (by decide : (2 : Fin 4) ≠ 0) hu,
          d (by decide : (2 : Fin 4) ≠ 1) hu]
      · have hu := (f3 u).1 e
        rw [pat u (s093_mem_S hu)]
        simp [s093val, hv0, hβ3.1 (e ▸ hac), d (by decide : (3 : Fin 4) ≠ 0) hu,
          d (by decide : (3 : Fin 4) ≠ 1) hu, d (by decide : (3 : Fin 4) ≠ 2) hu]
    · -- `c = r`: `u ∉ Q`
      have hu : u ∉ ω 2 := fun h => by
        have := (f2 u).2 h
        rw [this] at hac
        exact ((H.p2 _ _ (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl))).2
          (Or.inr (Or.inl ⟨rfl, rfl⟩))) hac
      obtain ⟨w, hw, h1⟩ := hits u 0 (by simp [s093I, hu])
      exact ⟨w, (f1 w).2 hw, h1⟩
    · -- `c = q`: `u ∉ R ∪ T`
      have hu1 : u ∉ ω 1 := fun h => by
        have := (f1 u).2 h
        rw [this] at hac
        exact ((H.p2 _ _ (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl)))).2
          (Or.inl ⟨rfl, rfl⟩)) hac
      have hu3 : u ∉ ω 3 := fun h => by
        have := (f3 u).2 h
        rw [this] at hac
        exact ((H.p2 _ _ (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inl rfl)))).2
          (Or.inr (Or.inr ⟨rfl, rfl⟩))) hac
      obtain ⟨w, hw, h1⟩ := hits u 1 (by simp [s093I, hu1, hu3])
      exact ⟨w, (f2 w).2 hw, h1⟩
    · obtain ⟨w, hw, h1⟩ := hits u 2 (by simp [s093I])
      exact ⟨w, (f3 w).2 hw, h1⟩

end Frame

/-! ## The block failure event -/

section Block

variable {q t : ℕ} {ω : Fin 4 → Finset (Fin n)} (β : Fin 4 → Bool)

/-- The block failure event: some point sends no arrow to a point of some block outside `S`
that sees `v`. -/
def s166F93 (r : ℕ) (ω : Fin 4 → Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  ∃ v ∈ ω 0, ∃ w, ∃ i ∈ range (r + 1), ∀ a ∈ part r n i \ s062U ω,
    ¬ (x (w, a) = true ∧ x (a, v) = true)

lemma s166_dep_F93 (r : ℕ) : DependsOn (s166F93 r ω)
    {i | i.2 ∈ s062U ω ∧ (i.2 ∉ ω 0 ∨ i.1 ∈ s062U ω)}ᶜ := by
  intro x y h
  unfold s166F93
  refine exists_congr fun v => and_congr_right fun hv => exists_congr fun w =>
    exists_congr fun i => and_congr_right fun _ => forall₂_congr fun a ha => ?_
  have ha' : a ∉ s062U ω := (mem_sdiff.1 ha).2
  rw [h (w, a) (by simp [ha']), h (a, v) (by simp [ha', hv])]

/-- The block failure event is rare. -/
lemma s166_pr_F93 (r : ℕ) (hω : ω ∈ s062Cfg n (s093sz q t)) {m : ℕ}
    (hm : ∀ i ≤ r, m ≤ (part r n i \ s062U ω).card) :
    pr (1 / 2 : ℝ) (s166F93 r ω) ≤ (r + 1) * (n * (3 / 4 : ℝ) ^ m) := by
  classical
  obtain ⟨v, hv⟩ : ∃ v, ω 0 = {v} := by
    have h1 := s093_card hω 0
    exact card_eq_one.1 (by simpa [s093sz] using h1)
  have hvS : v ∈ s062U ω := s093_mem_S (by rw [hv]; simp : v ∈ ω 0)
  have e : ∀ x, s166F93 r ω x ↔ ∃ w ∈ (univ : Finset (Fin n)), ∃ i ∈ range (r + 1),
      ∀ a ∈ part r n i \ s062U ω, ¬ (x (w, a) = true ∧ x (a, v) = true) := fun x => by
    unfold s166F93; rw [hv]; simp
  rw [pr_congr e]
  refine (pr_exists_le (by norm_num) (by norm_num) _ _).trans ?_
  have h2 : ∀ w ∈ (univ : Finset (Fin n)), pr (1 / 2 : ℝ) (fun x : Fin n × Fin n → Bool =>
      ∃ i ∈ range (r + 1), ∀ a ∈ part r n i \ s062U ω,
        ¬ (x (w, a) = true ∧ x (a, v) = true)) ≤ (r + 1) * (3 / 4 : ℝ) ^ m := by
    intro w _
    refine (pr_exists_le (by norm_num) (by norm_num) _ _).trans ?_
    have h3 : ∀ i ∈ range (r + 1), pr (1 / 2 : ℝ) (fun x : Fin n × Fin n → Bool =>
        ∀ a ∈ part r n i \ s062U ω, ¬ (x (w, a) = true ∧ x (a, v) = true)) ≤
        (3 / 4 : ℝ) ^ m := by
      intro i hi
      rw [s073_pr_noTwo w _ (fun h => (mem_sdiff.1 h).2 hvS) true]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (hm i (Nat.lt_succ_iff.1 (mem_range.1 hi)))
    refine (sum_le_sum h3).trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  refine (sum_le_sum h2).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- **The two failure events are independent of `H_ω` and rare.** -/
theorem s166_pr_H_fail93 (r : ℕ) (hω : ω ∈ s062Cfg n (s093sz q t)) {m : ℕ}
    (hm : ∀ i ≤ r, m ≤ (part r n i \ s062U ω).card) :
    pr (1 / 2 : ℝ) (fun x => s093H β ω x ∧ (s093Fail ω x ∨ s166F93 r ω x)) ≤
      pr (1 / 2 : ℝ) (s093H β ω) * (2 * (n * (3 / 4 : ℝ) ^ (n - (s062U ω).card)) +
        (r + 1) * (n * (3 / 4 : ℝ) ^ m)) := by
  have hp := pr_nonneg (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (s093H β ω)
  have h1 := s093_pr_H_fail β hω
  have h2 : pr (1 / 2 : ℝ) (fun x => s093H β ω x ∧ s166F93 r ω x) ≤
      pr (1 / 2 : ℝ) (s093H β ω) * ((r + 1) * (n * (3 / 4 : ℝ) ^ m)) := by
    rw [pr_and (s093_dep_H β hω) (s166_dep_F93 r) disjoint_compl_right]
    exact mul_le_mul_of_nonneg_left (s166_pr_F93 r hω hm) hp
  have h3 : pr (1 / 2 : ℝ) (fun x => s093H β ω x ∧ (s093Fail ω x ∨ s166F93 r ω x)) ≤
      pr (1 / 2 : ℝ) (fun x => s093H β ω x ∧ s093Fail ω x) +
        pr (1 / 2 : ℝ) (fun x => s093H β ω x ∧ s166F93 r ω x) :=
    (pr_mono (by norm_num) (by norm_num) fun x hx => by tauto).trans
      (pr_or_le (by norm_num) (by norm_num) _ _)
  rw [mul_add]
  linarith

end Block

/-! ## The partition with further complete points, and Paley–Zygmund -/

section Plus

variable {X : Type*} {RF : X → X → Prop} {cx ch cy cr cq ct : X}

/-- **A configuration of Theorem 93 gives an `ℱ^{+r}`-partition**, when neither the failure
event nor the block failure event holds. -/
theorem s166_plus93 (H : S093Hyp RF cx ch cy cr cq ct) (r : ℕ) {β : Fin 4 → Bool}
    (hβ0 : RF cy cy ↔ β 0 = true) (hβ1 : RF cr cy ↔ β 1 = true) (hβ2 : RF cq cy ↔ β 2 = true)
    (hβ3 : RF ct cy ↔ β 3 = true) {k s : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s)
    {ω : Fin 4 → Finset (Fin n)} (hω : ω ∈ s062Cfg n (s093sz k s))
    {xs : Fin n × Fin n → Bool} (hH : s093H β ω xs) (hF : ¬ s093Fail ω xs)
    (hB : ¬ s166F93 r ω xs) :
    MapsOnto (fun u w : Fin n => xs (u, w) = true) (s081Plus RF r) := by
  classical
  obtain ⟨v, hv⟩ : ∃ v, ω 0 = {v} := by
    have h1 := s093_card hω 0
    exact card_eq_one.1 (by simpa [s093sz] using h1)
  have hv0 : v ∈ ω 0 := by rw [hv]; simp
  obtain ⟨hsurj, hpm⟩ := s166_partition93 H hβ0 hβ1 hβ2 hβ3 hk hs hω hv hH hF
  refine s081_mapsOnto_plus H.central r _ hsurj hpm (s081blk r) fun u i => ?_
  simp only [s166F93, not_exists, not_and, not_forall, not_not] at hB
  obtain ⟨w, hw, h1, h2⟩ := hB v hv0 u (s081res i)
    (mem_range.2 (Nat.lt_succ_iff.2 (s081res_le i)))
  rw [mem_sdiff] at hw
  refine ⟨w, h1, ?_, s081blk_eq hw.1⟩
  have hwi : ∀ j : Fin 4, w ∉ ω j := fun j hj => hw.2 (s093_mem_S hj)
  simp [s093map, hwi 0, hwi 1, hwi 2, hwi 3, h2]

open Classical in
/-- **The probability of an `ℱ^{+r}`-partition at a fixed size**:
`Pr(𝒢_n ↠ ℱ^{+r}) E[W²] ≥ (E[W] (1 - φ))²`, with `φ` at least
`2n (3/4)^{n - |S|} + (r+1) n (3/4)^{⌊n/(r+1)⌋ - |S|}`. -/
theorem s166_prob_ge93 (H : S093Hyp RF cx ch cy cr cq ct) (r : ℕ) {β : Fin 4 → Bool}
    (hβ0 : RF cy cy ↔ β 0 = true) (hβ1 : RF cr cy ↔ β 1 = true) (hβ2 : RF cq cy ↔ β 2 = true)
    (hβ3 : RF ct cy ↔ β 3 = true) {q : ℕ} (hq : 1 ≤ q) {I : Finset ℕ} (hI : ∀ t ∈ I, 1 ≤ t)
    {φ : ℝ} (hφ : ∀ t ∈ I, 2 * (n * (3 / 4 : ℝ) ^ (n - ((q + 1) + q + t + 1))) +
      ((r : ℝ) + 1) * (n * (3 / 4 : ℝ) ^ (n / (r + 1) - ((q + 1) + q + t + 1))) ≤ φ)
    (hφ1 : φ ≤ 1) :
    (ex (1 / 2 : ℝ) (s093W (n := n) β q I) * (1 - φ)) ^ 2 ≤
      prob (1 / 2 : ℝ) (fun E : Config n => Modal.MapsOnto (rel E) (s081Plus RF r)) *
        ex (1 / 2 : ℝ) (fun x => s093W (n := n) β q I x ^ 2) := by
  set W' : (Fin n × Fin n → Bool) → ℝ := fun x =>
    ∑ ω ∈ s093Cs n q I, if s093H β ω x ∧ ¬ (s093Fail ω x ∨ s166F93 r ω x) then 1 else 0
    with hW'
  have hW'0 : ∀ x, 0 ≤ W' x := fun x => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hW'W : ∀ x, W' x ≤ s093W β q I x := fun x =>
    Finset.sum_le_sum fun ω _ => by
      by_cases h1 : s093H β ω x <;> by_cases h2 : (s093Fail ω x ∨ s166F93 r ω x) <;>
        simp [h1, h2]
  -- `W' > 0` gives a partition
  have hprob : pr (1 / 2 : ℝ) (fun x => W' x ≠ 0) ≤
      prob (1 / 2 : ℝ) (fun E : Config n => Modal.MapsOnto (rel E) (s081Plus RF r)) := by
    rw [prob_eq_pr]
    refine pr_mono (by norm_num) (by norm_num) fun x hx => ?_
    obtain ⟨ω, hω, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    have hc : s093H β ω x ∧ ¬ (s093Fail ω x ∨ s166F93 r ω x) := by
      by_contra h; exact hne (ite_eq_right_iff.2 fun h' => absurd h' h)
    obtain ⟨t, ht, hωt⟩ := s093_mem_Cs.1 hω
    exact s166_plus93 H r hβ0 hβ1 hβ2 hβ3 hq (hI t ht) hωt hc.1 (fun h => hc.2 (Or.inl h))
      (fun h => hc.2 (Or.inr h))
  -- `E[W'] ≥ E[W] (1 - φ)`
  have hEW' : ex (1 / 2 : ℝ) (s093W (n := n) β q I) * (1 - φ) ≤ ex (1 / 2 : ℝ) W' := by
    have e : ex (1 / 2 : ℝ) W' = ∑ ω ∈ s093Cs n q I,
        pr (1 / 2 : ℝ) (fun x => s093H β ω x ∧ ¬ (s093Fail ω x ∨ s166F93 r ω x)) := by
      unfold ex
      simp_rw [hW', Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun ω _ => s093_sum_ind _
    rw [e, s093_ex_W, Finset.sum_mul]
    refine Finset.sum_le_sum fun ω hω => ?_
    obtain ⟨t, ht, hωt⟩ := s093_mem_Cs.1 hω
    have h1 := s166_pr_H_fail93 β r hωt (m := n / (r + 1) - ((q + 1) + q + t + 1))
      (fun i hi => by
        have := s166_card_blk (n := n) hi (s062U ω)
        rw [s093_card_S hωt] at this
        omega)
    rw [s093_card_S hωt] at h1
    have h2 := s200_pr_and_not (p := (1 / 2 : ℝ)) (s093H β ω)
      (fun x => s093Fail ω x ∨ s166F93 r ω x)
    have hp := pr_nonneg (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (s093H β ω)
    have := mul_le_mul_of_nonneg_left (hφ t ht) hp
    linarith
  have hpz := s093_pz W'
  have hsq : ex (1 / 2 : ℝ) (fun x => W' x ^ 2) ≤
      ex (1 / 2 : ℝ) (fun x => s093W (n := n) β q I x ^ 2) :=
    Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hW'0 x) (hW'W x) 2) (s093_wt_nonneg x)
  have hEW0 : 0 ≤ ex (1 / 2 : ℝ) (s093W (n := n) β q I) * (1 - φ) := by
    rw [s093_ex_W]
    exact mul_nonneg (Finset.sum_nonneg fun _ _ => pr_nonneg (by norm_num) (by norm_num) _)
      (by linarith)
  have hP0 := pr_nonneg (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (fun x => W' x ≠ 0)
  have hE20 : 0 ≤ ex (1 / 2 : ℝ) (fun x => s093W (n := n) β q I x ^ 2) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (s093_wt_nonneg x) (sq_nonneg _)
  calc (ex (1 / 2 : ℝ) (s093W (n := n) β q I) * (1 - φ)) ^ 2 ≤ ex (1 / 2 : ℝ) W' ^ 2 :=
        pow_le_pow_left₀ hEW0 hEW' 2
    _ ≤ ex (1 / 2 : ℝ) (fun x => W' x ^ 2) * pr (1 / 2 : ℝ) (fun x => W' x ≠ 0) := hpz
    _ ≤ ex (1 / 2 : ℝ) (fun x => s093W (n := n) β q I x ^ 2) *
          prob (1 / 2 : ℝ) (fun E : Config n => Modal.MapsOnto (rel E) (s081Plus RF r)) :=
        mul_le_mul hsq hprob hP0 hE20
    _ = _ := mul_comm _ _

end Plus

end Modal.Random
