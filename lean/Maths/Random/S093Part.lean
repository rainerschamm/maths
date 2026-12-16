import Maths.Random.S093Second
import Maths.Statements.S017
import Maths.Random.S059Tools

/-!
# S93, part 12: a configuration gives a partition; the failure event; Paley–Zygmund

* `S093Hyp RF x h y r q t`: the hypotheses (P1)–(P3) of Theorem 93 (a central point `x`, and
  non-central points `h, y, r, q', t`; `h` a host for `y`; among `h, r, q', t` the only absent
  arrows are `r → q'`, `q' → r`, `t → q'`; `y → r, q', t`).
* `s093Fail`: some point sends no arrow to the points outside `S` that see `v`, or none to those
  that miss `v` (the book's event `¬E_*`, for this configuration only). It is independent of
  `H_ω` and has probability at most `2n (3/4)^{n - |S|}` (`s093_pr_H_fail`).
* `s093_partition`: `H_ω ∧ ¬Fail_ω` gives an `ℱ`-partition (Lemma 38, `s059_mapsOnto`), with
  `β` the arrows `y → y`, `r → y`, `q' → y`, `t → y` of `ℱ`.
* `s093_pz`: `Pr(f ≠ 0) E[f²] ≥ E[f]²` (Cauchy–Schwarz).
-/

namespace Modal.Random

open Finset

variable {n : ℕ}

/-- The hypotheses (P1)–(P3) of Theorem 93. -/
structure S093Hyp {X : Type*} (RF : X → X → Prop) (x h y r q t : X) : Prop where
  points : ∀ z, z = x ∨ z = h ∨ z = y ∨ z = r ∨ z = q ∨ z = t
  central : Modal.IsCentral RF x
  distinct : x ≠ h ∧ x ≠ y ∧ x ≠ r ∧ x ≠ q ∧ x ≠ t ∧ h ≠ y ∧ h ≠ r ∧ h ≠ q ∧ h ≠ t ∧
    y ≠ r ∧ y ≠ q ∧ y ≠ t ∧ r ≠ q ∧ r ≠ t ∧ q ≠ t
  /-- (P1) `h` is a host for `y`. -/
  p1 : s017IsHost RF x h y
  /-- (P2) among `h, r, q', t` the only absent arrows are `r → q'`, `q' → r`, `t → q'`. -/
  p2 : ∀ u v, (u = h ∨ u = r ∨ u = q ∨ u = t) → (v = h ∨ v = r ∨ v = q ∨ v = t) →
    (¬ RF u v ↔ (u = r ∧ v = q) ∨ (u = q ∧ v = r) ∨ (u = t ∧ v = q))
  /-- (P3) `y → r`, `y → q'`, `y → t`. -/
  p3 : RF y r ∧ RF y q ∧ RF y t

/-- The failure event. -/
def s093Fail (ω : Fin 4 → Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  ∃ v ∈ ω 0, ∃ w, (∀ a ∈ (s062U ω)ᶜ, ¬ (x (w, a) = true ∧ x (a, v) = true)) ∨
    (∀ a ∈ (s062U ω)ᶜ, ¬ (x (w, a) = true ∧ x (a, v) = false))

/-! ## The failure event -/

section Fail

variable {q t : ℕ} {ω : Fin 4 → Finset (Fin n)} (β : Fin 4 → Bool)

lemma s093_dep_H (hω : ω ∈ s062Cfg n (s093sz q t)) : DependsOn (s093H β ω)
    {i | i.2 ∈ s062U ω ∧ (i.2 ∉ ω 0 ∨ i.1 ∈ s062U ω)} := by
  intro x y h
  refine forall_congr' fun u => and_congr ?_ ?_
  · refine forall₂_congr fun a ha => ?_
    rw [h (u, a) ⟨?_, ?_⟩]
    · have := s093_C_sub (ω := ω) u ha
      simp only [mem_union] at this
      rcases this with (h1 | h1) | h1 <;> exact s093_mem_S h1
    · by_cases ha0 : a ∈ ω 0
      · right
        unfold s093C at ha
        rcases mem_union.1 ha with h1 | h1
        · exfalso
          exact Finset.disjoint_left.1 (s093_F_disj_V hω u) h1 ha0
        · split_ifs at h1 with hS
          · exact hS
          · simp at h1
      · left; exact ha0
  · refine forall₂_congr fun i hi => not_congr (forall₂_congr fun a ha => ?_)
    have haS : a ∈ s062U ω := s093_X_sub ω i ha
    have ha0 : a ∉ ω 0 := by
      fin_cases i
      · exact s093_not_mem hω (by decide : (1 : Fin 4) ≠ 0) ha
      · exact s093_not_mem hω (by decide : (2 : Fin 4) ≠ 0) ha
      · exact s093_not_mem hω (by decide : (3 : Fin 4) ≠ 0) ha
    rw [h (u, a) ⟨haS, Or.inl ha0⟩]

lemma s093_dep_Fail : DependsOn (s093Fail ω)
    {i | i.2 ∈ s062U ω ∧ (i.2 ∉ ω 0 ∨ i.1 ∈ s062U ω)}ᶜ := by
  intro x y h
  unfold s093Fail
  refine exists_congr fun v => and_congr_right fun hv => exists_congr fun w =>
    or_congr (forall₂_congr fun a ha => ?_) (forall₂_congr fun a ha => ?_) <;>
  · have ha' : a ∉ s062U ω := Finset.mem_compl.1 ha
    rw [h (w, a) (by simp [ha']), h (a, v) (by simp [ha', hv])]

/-- **The failure event is independent of `H_ω` and rare.** -/
theorem s093_pr_H_fail (hω : ω ∈ s062Cfg n (s093sz q t)) :
    pr (1 / 2 : ℝ) (fun x => s093H β ω x ∧ s093Fail ω x) ≤
      pr (1 / 2 : ℝ) (s093H β ω) * (2 * (n * (3 / 4 : ℝ) ^ (n - (s062U ω).card))) := by
  rw [pr_and (s093_dep_H β hω) s093_dep_Fail disjoint_compl_right]
  refine mul_le_mul_of_nonneg_left ?_ (pr_nonneg (by norm_num) (by norm_num) _)
  obtain ⟨v, hv⟩ : ∃ v, ω 0 = {v} := by
    have := s093_card hω 0; simp [s093sz] at this
    exact card_eq_one.1 this
  have hvS : v ∉ (s062U ω)ᶜ := by
    rw [Finset.mem_compl, not_not]; exact s093_mem_S (by rw [hv]; simp : v ∈ ω 0)
  have hc : ((s062U ω)ᶜ).card = n - (s062U ω).card := by
    rw [Finset.card_compl, Fintype.card_fin]
  have e : ∀ x, s093Fail ω x ↔
      (∃ w, ∀ a ∈ (s062U ω)ᶜ, ¬ (x (w, a) = true ∧ x (a, v) = true)) ∨
      (∃ w, ∀ a ∈ (s062U ω)ᶜ, ¬ (x (w, a) = true ∧ x (a, v) = false)) := fun x => by
    unfold s093Fail; rw [hv]; simp only [mem_singleton, exists_eq_left]
    exact exists_or
  rw [pr_congr e]
  have o := pr_or_le (ι := Fin n × Fin n) (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    (fun x => ∃ w, ∀ a ∈ (s062U ω)ᶜ, ¬ (x (w, a) = true ∧ x (a, v) = true))
    (fun x => ∃ w, ∀ a ∈ (s062U ω)ᶜ, ¬ (x (w, a) = true ∧ x (a, v) = false))
  have h2 := pr_exists_le (ι := Fin n × Fin n) (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    (univ : Finset (Fin n))
    (fun w x => ∀ a ∈ (s062U ω)ᶜ, ¬ (x (w, a) = true ∧ x (a, v) = true))
  have h3 := pr_exists_le (ι := Fin n × Fin n) (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    (univ : Finset (Fin n))
    (fun w x => ∀ a ∈ (s062U ω)ᶜ, ¬ (x (w, a) = true ∧ x (a, v) = false))
  simp only [Finset.mem_univ, true_and] at h2 h3
  rw [Finset.sum_congr rfl fun w _ => s073_pr_noTwo w _ hvS true] at h2
  rw [Finset.sum_congr rfl fun w _ => s073_pr_noTwo w _ hvS false] at h3
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hc] at h2 h3
  linarith

end Fail

/-! ## The frame -/

section Frame

variable {X : Type*} {RF : X → X → Prop} {cx ch cy cr cq ct : X}

/-- The absent arrows of the frame. -/
lemma s093_noArrow (H : S093Hyp RF cx ch cy cr cq ct) {a b : X} (hab : ¬ RF a b) :
    (a = ch ∧ b = cy) ∨ (a = cr ∧ b = cq) ∨ (a = cq ∧ b = cr) ∨ (a = ct ∧ b = cq) ∨
      (b = cy ∧ (a = cy ∨ a = cr ∨ a = cq ∨ a = ct)) := by
  have cen := H.central
  obtain ⟨-, -, -, -, hhost1, hhost2⟩ := H.p1
  have hax : a ≠ cx := fun e => hab (e ▸ (cen.2 b).1)
  rcases H.points b with hb | hb | hb | hb | hb | hb <;> subst hb
  · exact absurd (cen.2 a).2 hab
  · exact absurd (hhost2 a hax) hab
  · rcases H.points a with ha | ha | ha | ha | ha | ha <;> subst ha
    · exact absurd rfl hax
    · left; exact ⟨rfl, rfl⟩
    all_goals (right; right; right; right; exact ⟨rfl, by tauto⟩)
  all_goals
    rcases H.points a with ha | ha | ha | ha | ha | ha <;> subst ha
    all_goals first
      | exact absurd rfl hax
      | exact absurd H.p3.1 hab
      | exact absurd H.p3.2.1 hab
      | exact absurd H.p3.2.2 hab
      | (have := (H.p2 _ _ (by tauto) (by tauto)).1 hab; tauto)

open Classical in
/-- The map of the partition. -/
noncomputable def s093map (cx ch cy cr cq ct : X) (ω : Fin 4 → Finset (Fin n)) (v : Fin n)
    (xs : Fin n × Fin n → Bool) (u : Fin n) : X :=
  if u ∈ ω 0 then cy else if u ∈ ω 1 then cr else if u ∈ ω 2 then cq else if u ∈ ω 3 then ct
    else if xs (u, v) = true then cx else ch

/-- **A configuration gives a partition.** -/
theorem s093_partition (H : S093Hyp RF cx ch cy cr cq ct) {β : Fin 4 → Bool}
    (hβ0 : RF cy cy ↔ β 0 = true) (hβ1 : RF cr cy ↔ β 1 = true) (hβ2 : RF cq cy ↔ β 2 = true)
    (hβ3 : RF ct cy ↔ β 3 = true) {k s : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s)
    {ω : Fin 4 → Finset (Fin n)} (hω : ω ∈ s062Cfg n (s093sz k s))
    {xs : Fin n × Fin n → Bool} (hH : s093H β ω xs) (hF : ¬ s093Fail ω xs) :
    Modal.MapsOnto (fun u w : Fin n => xs (u, w) = true) RF := by
  classical
  obtain ⟨dxh, dxy, dxr, dxq, dxt, dhy, dhr, dhq, dht, dyr, dyq, dyt, drq, drt, dqt⟩ :=
    H.distinct
  obtain ⟨v, hv⟩ : ∃ v, ω 0 = {v} := by
    have := s093_card hω 0; simp [s093sz] at this
    exact card_eq_one.1 this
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
  refine s059_mapsOnto RF xs f (fun c => univ.filter fun u => f u = c)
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
        simp [s093val, hu, hv0, this, d (by decide : (3 : Fin 4) ≠ 0) hu,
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
        simp [s093val, hu, hv0, hβ3.1 (e ▸ hac), d (by decide : (3 : Fin 4) ≠ 0) hu,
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

/-! ## Paley–Zygmund and the bound at a fixed size -/

section PZ

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Cauchy–Schwarz**: `E[f]² ≤ E[f²] Pr(f ≠ 0)`. -/
theorem s093_pz (f : (ι → Bool) → ℝ) :
    ex (1 / 2 : ℝ) f ^ 2 ≤
      ex (1 / 2 : ℝ) (fun x => f x ^ 2) * pr (1 / 2 : ℝ) (fun x => f x ≠ 0) := by
  classical
  unfold ex pr
  have hw := fun x => s093_wt_nonneg (ι := ι) x
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul _ (fun x _ => mul_nonneg (hw x) (sq_nonneg _))
    (fun x _ => by split_ifs <;> norm_num; exact hw x) fun x _ => ?_
  split_ifs with h
  · ring
  · push Not at h; rw [h]; ring

end PZ

section Fixed

variable {X : Type*} {RF : X → X → Prop} {cx ch cy cr cq ct : X}

open Classical in
/-- **The probability of a partition at a fixed size**:
`Pr(𝒢_n ↠ ℱ) E[W²] ≥ (E[W] (1 - φ))²`, `φ ≥ 2n (3/4)^{n - |S|}`. -/
theorem s093_prob_ge (H : S093Hyp RF cx ch cy cr cq ct) {β : Fin 4 → Bool}
    (hβ0 : RF cy cy ↔ β 0 = true) (hβ1 : RF cr cy ↔ β 1 = true) (hβ2 : RF cq cy ↔ β 2 = true)
    (hβ3 : RF ct cy ↔ β 3 = true) {q : ℕ} (hq : 1 ≤ q) {I : Finset ℕ} (hI : ∀ t ∈ I, 1 ≤ t)
    {φ : ℝ} (hφ : ∀ t ∈ I, 2 * (n * (3 / 4 : ℝ) ^ (n - ((q + 1) + q + t + 1))) ≤ φ)
    (hφ1 : φ ≤ 1) :
    (ex (1 / 2 : ℝ) (s093W (n := n) β q I) * (1 - φ)) ^ 2 ≤
      prob (1 / 2 : ℝ) (fun E : Config n => Modal.MapsOnto (rel E) RF) *
        ex (1 / 2 : ℝ) (fun x => s093W (n := n) β q I x ^ 2) := by
  set W' : (Fin n × Fin n → Bool) → ℝ := fun x =>
    ∑ ω ∈ s093Cs n q I, if s093H β ω x ∧ ¬ s093Fail ω x then 1 else 0 with hW'
  have hW'0 : ∀ x, 0 ≤ W' x := fun x => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hW'W : ∀ x, W' x ≤ s093W β q I x := fun x =>
    Finset.sum_le_sum fun ω _ => by
      by_cases h1 : s093H β ω x <;> by_cases h2 : s093Fail ω x <;> simp [h1, h2]
  -- `W' > 0` gives a partition
  have hprob : pr (1 / 2 : ℝ) (fun x => W' x ≠ 0) ≤
      prob (1 / 2 : ℝ) (fun E : Config n => Modal.MapsOnto (rel E) RF) := by
    rw [prob_eq_pr]
    refine pr_mono (by norm_num) (by norm_num) fun x hx => ?_
    obtain ⟨ω, hω, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    have hc : s093H β ω x ∧ ¬ s093Fail ω x := by
      by_contra h; simp [h] at hne
    obtain ⟨t, ht, hωt⟩ := s093_mem_Cs.1 hω
    exact s093_partition H hβ0 hβ1 hβ2 hβ3 hq (hI t ht) hωt hc.1 hc.2
  -- `E[W'] ≥ E[W] (1 - φ)`
  have hEW' : ex (1 / 2 : ℝ) (s093W (n := n) β q I) * (1 - φ) ≤ ex (1 / 2 : ℝ) W' := by
    have e : ex (1 / 2 : ℝ) W' = ∑ ω ∈ s093Cs n q I,
        pr (1 / 2 : ℝ) (fun x => s093H β ω x ∧ ¬ s093Fail ω x) := by
      unfold ex
      simp_rw [hW', Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun ω _ => s093_sum_ind _
    rw [e, s093_ex_W, Finset.sum_mul]
    refine Finset.sum_le_sum fun ω hω => ?_
    obtain ⟨t, ht, hωt⟩ := s093_mem_Cs.1 hω
    have h1 := s093_pr_H_fail β hωt
    rw [s093_card_S hωt] at h1
    have h2 := s200_pr_and_not (p := (1 / 2 : ℝ)) (s093H β ω) (s093Fail ω)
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
          prob (1 / 2 : ℝ) (fun E : Config n => Modal.MapsOnto (rel E) RF) :=
        mul_le_mul hsq hprob hP0 hE20
    _ = _ := mul_comm _ _

end Fixed

end Modal.Random
