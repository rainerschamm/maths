import Maths.Random.S090Sharp
import Maths.Random.S092Cycle

/-!
# S92: the definition of Theorem 90 without the requirement (S)

`S090Data.ValidE` is `S090Data.Valid` (`Maths/Random/S090Defs.lean`) without its last field
`req` (the strict inequality (S)); `S090Data.Valid.toE` forgets `req`. The lemmas of
`Maths/Random/S090Defs.lean` and `Maths/Random/S090Expo.lean` that take a `Valid` hypothesis do
not use `req`; they are repeated here verbatim for `ValidE` (namespace `S090Data.ValidE`), so
that the sum over the sizes of Theorem 90 can be applied to a set that is sharply bounded with
equality (Theorem 92). Only the name of the hypothesis's type differs from the originals.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Modal.Random

open Finset

section validE

variable {V : Type*} [Fintype V] [DecidableEq V] {RF : V → V → Prop} [DecidableRel RF]

namespace S090Data

variable (d : S090Data V)

variable (RF) in
/-- The conditions of `def:sharply-bounded-with-leaves` for the choices `d`, for `p`,
without the requirement (S) (`S090Data.Valid` without its field `req`). -/
structure ValidE (p : ℝ) (S : Finset V) : Prop where
  core_sub : d.R0 ⊆ s088Forced RF S
  cycles : s088CycleCover RF d.R0 d.σ
  roles : d.Lf ∪ d.U ∪ d.Pd = S \ d.R0
  disj_LU : Disjoint d.Lf d.U
  disj_LP : Disjoint d.Lf d.Pd
  disj_UP : Disjoint d.U d.Pd
  leaf : ∀ u ∈ d.Lf, d.α u ∈ d.R0
  pend : ∀ u ∈ d.U, d.α u ∈ s088Forced RF S ∧ d.α u ∉ d.R0 ∧ d.α u ≠ u
  pend_inj : Set.InjOn d.α d.U
  pend_noReturn : s088NoReturn d.U d.α
  own_mem : ∀ u ∈ d.Lf ∪ d.U, d.own u = (u, d.α u) ∨ d.own u = (d.α u, u)
  own_abs : ∀ u ∈ d.Lf ∪ d.U, ¬ RF (d.own u).1 (d.own u).2
  given : ∀ e ∈ d.Gv, e.1 ∈ S ∧ e.2 ∈ S ∧ ¬ RF e.1 e.2 ∧ ¬ (e.1 ∈ d.R0 ∧ e.2 ∈ d.R0) ∧
    ∀ w ∈ d.Lf ∪ d.U, e ≠ d.own w
  rcv_end : ∀ e ∈ d.Gv, d.rcv e = e.1 ∨ d.rcv e = e.2
  rcv_ok : ∀ e ∈ d.Gv, d.rcv e ∈ d.Lf ∨
    (d.rcv e ∈ d.Pd ∧ s090other e (d.rcv e) ∈ s088Forced RF S)
  paid_two : ∀ u ∈ d.Pd, 2 ≤ d.dcnt u
  Mg_sub : d.Mg ⊆ d.R0
  merged : ∀ t ∈ d.Mg,
    2 ≤ (s090leaves d.Lf d.α t).card ∧
    (∀ l ∈ s090leaves d.Lf d.α t, l ∈ s088Forced RF S ∧ ∀ w ∈ d.U, d.α w ≠ l) ∧
    ((∀ l ∈ s090leaves d.Lf d.α t, d.own l = (l, t)) ∨
      (∀ l ∈ s090leaves d.Lf d.α t, d.own l = (t, l))) ∧
    (∀ e ∈ d.Gv, (e.1 ∈ s090leaves d.Lf d.α t ∨ e.2 ∈ s090leaves d.Lf d.α t) →
      d.rcv e ∈ d.Pd ∧
      (d.rcv e = e.2 → ∀ l ∈ s090leaves d.Lf d.α t, (l, e.2) ∈ d.Gv ∧ d.rcv (l, e.2) = e.2) ∧
      (d.rcv e = e.1 → ∀ l ∈ s090leaves d.Lf d.α t, (e.1, l) ∈ d.Gv ∧ d.rcv (e.1, l) = e.1)) ∧
    d.rep t ∈ s090leaves d.Lf d.α t ∧ 1 ≤ d.J t ∧ (1 - p) ^ d.J t ≤ 1 / 2
  cost : ∀ t ∈ d.R0,
    (t ∈ d.Mg ∧ d.δ t = s090lg (1 - p) (s090zeta (s090leaves d.Lf d.α t).card)) ∨
    (t ∉ d.Mg ∧
      ((s090leaves d.Lf d.α t = ∅ ∧ d.δ t = 0) ∨
       (d.Θ (1 - p) t < 1 ∧ d.δ t = s090lg (1 - p) (1 / (1 - d.Θ (1 - p) t))) ∨
       (∃ l, s090leaves d.Lf d.α t = {l} ∧ l ∈ s088Forced RF S ∧
          (∃ w ∈ d.U, d.α w = l ∧ w ∈ s088Forced RF S) ∧ d.δ t = s090lg (1 - p) 4) ∨
       (∃ l, s090leaves d.Lf d.α t = {l} ∧ l ∈ s088Forced RF S ∧
          1 ≤ d.dcnt l + d.mcnt l ∧ (1 - p) ^ (d.dcnt l + d.mcnt l) ≤ 1 / 2 ∧
          d.δ t = s090lg (1 - p) 4 - d.dcnt l)))


variable {d} {p : ℝ} {S : Finset V} in
/-- `Valid` without `req`. -/
theorem Valid.toE (hd : d.Valid RF p S) : d.ValidE RF p S :=
  { core_sub := hd.core_sub, cycles := hd.cycles, roles := hd.roles, disj_LU := hd.disj_LU,
    disj_LP := hd.disj_LP, disj_UP := hd.disj_UP, leaf := hd.leaf, pend := hd.pend,
    pend_inj := hd.pend_inj, pend_noReturn := hd.pend_noReturn, own_mem := hd.own_mem,
    own_abs := hd.own_abs, given := hd.given, rcv_end := hd.rcv_end, rcv_ok := hd.rcv_ok,
    paid_two := hd.paid_two, Mg_sub := hd.Mg_sub, merged := hd.merged, cost := hd.cost }

end S090Data

end validE

section merge2

variable {V : Type*} [Fintype V] [DecidableEq V] {RF : V → V → Prop} [DecidableRel RF]

namespace S090Data.ValidE

variable {d : S090Data V} {p : ℝ} {S : Finset V} (hd : d.ValidE RF p S)
include hd

lemma lf_sub : d.Lf ⊆ S \ d.R0 := hd.roles ▸ Finset.subset_union_left.trans
  Finset.subset_union_left
lemma u_sub : d.U ⊆ S \ d.R0 := hd.roles ▸ Finset.subset_union_right.trans
  Finset.subset_union_left
lemma pd_sub : d.Pd ⊆ S \ d.R0 := hd.roles ▸ Finset.subset_union_right
lemma lf_S {u : V} (h : u ∈ d.Lf) : u ∈ S := (Finset.mem_sdiff.1 (hd.lf_sub h)).1
lemma u_S {u : V} (h : u ∈ d.U) : u ∈ S := (Finset.mem_sdiff.1 (hd.u_sub h)).1
lemma pd_S {u : V} (h : u ∈ d.Pd) : u ∈ S := (Finset.mem_sdiff.1 (hd.pd_sub h)).1
lemma lf_R0 {u : V} (h : u ∈ d.Lf) : u ∉ d.R0 := (Finset.mem_sdiff.1 (hd.lf_sub h)).2
lemma u_R0 {u : V} (h : u ∈ d.U) : u ∉ d.R0 := (Finset.mem_sdiff.1 (hd.u_sub h)).2
lemma pd_R0 {u : V} (h : u ∈ d.Pd) : u ∉ d.R0 := (Finset.mem_sdiff.1 (hd.pd_sub h)).2
lemma R0_S {u : V} (h : u ∈ d.R0) : u ∈ S :=
  (Finset.mem_filter.1 (hd.core_sub h)).1
lemma ML_lf {u : V} (h : u ∈ d.ML) : u ∈ d.Lf := (Finset.mem_filter.1 h).1
lemma rep_mem {t : V} (ht : t ∈ d.Mg) : d.rep t ∈ s090leaves d.Lf d.α t :=
  (hd.merged t ht).2.2.2.2.1
lemma rep_alpha {t : V} (ht : t ∈ d.Mg) : d.α (d.rep t) = t :=
  (Finset.mem_filter.1 (hd.rep_mem ht)).2
lemma reps_rep {v : V} (hv : v ∈ d.Reps) : ∃ t ∈ d.Mg, v = d.rep t ∧ d.α v = t := by
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hv
  exact ⟨t, ht, rfl, hd.rep_alpha ht⟩
lemma leaves_ML {t l : V} (ht : t ∈ d.Mg) (hl : l ∈ s090leaves d.Lf d.α t) : l ∈ d.ML := by
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hl
  exact Finset.mem_filter.2 ⟨h1, by rw [h2]; exact ht⟩
lemma ML_leaves {l : V} (hl : l ∈ d.ML) : d.α l ∈ d.Mg ∧ l ∈ s090leaves d.Lf d.α (d.α l) := by
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hl
  exact ⟨h2, Finset.mem_filter.2 ⟨h1, rfl⟩⟩
lemma phi_eq {n : ℕ} (P : V → Finset (Fin n)) {v : V} (h : v ∉ d.ML) : d.Phi P v = P v :=
  S090Data.phi_of_not_ML (fun t ht => hd.rep_mem ht) P h
lemma phi_rep {n : ℕ} (P : V → Finset (Fin n)) {t : V} (ht : t ∈ d.Mg) :
    d.Phi P (d.rep t) = (s090leaves d.Lf d.α t).biUnion P := by
  have : d.rep t ∈ d.Reps := Finset.mem_image_of_mem _ ht
  simp [S090Data.Phi, this, hd.rep_alpha ht]

/-- `Φ P` covers the same points. -/
lemma phi_biUnion {n : ℕ} (P : V → Finset (Fin n)) : S.biUnion (d.Phi P) = S.biUnion P := by
  ext z
  simp only [Finset.mem_biUnion]
  constructor
  · rintro ⟨v, hv, hz⟩
    by_cases hR : v ∈ d.Reps
    · obtain ⟨t, ht, rfl, -⟩ := hd.reps_rep hR
      rw [hd.phi_rep P ht, Finset.mem_biUnion] at hz
      obtain ⟨l, hl, hz⟩ := hz
      exact ⟨l, hd.lf_S (Finset.mem_filter.1 hl).1, hz⟩
    · by_cases hM : v ∈ d.ML
      · simp [S090Data.Phi, hR, hM] at hz
      · exact ⟨v, hv, by rwa [hd.phi_eq P hM] at hz⟩
  · rintro ⟨v, hv, hz⟩
    by_cases hM : v ∈ d.ML
    · obtain ⟨hMg, hl⟩ := hd.ML_leaves hM
      refine ⟨d.rep (d.α v), hd.lf_S (Finset.mem_filter.1 (hd.rep_mem hMg)).1, ?_⟩
      rw [hd.phi_rep P hMg, Finset.mem_biUnion]
      exact ⟨v, hl, hz⟩
    · exact ⟨v, hv, by rwa [hd.phi_eq P hM]⟩

/-- `Φ P` is a configuration: its clusters are disjoint on `S`. -/
lemma phi_disj {n : ℕ} {P : V → Finset (Fin n)} (hP : s088Disj S P) :
    s088Disj S (d.Phi P) := by
  -- every point of `Φ P v` lies in some `P w` with `w ∈ S`, `w` in the class of `v`
  have hcls : ∀ v ∈ S, ∀ z ∈ d.Phi P v, ∃ w ∈ S, z ∈ P w ∧
      (if v ∈ d.ML then w ∈ d.ML ∧ d.α w = d.α v else w = v) := by
    intro v hv z hz
    by_cases hR : v ∈ d.Reps
    · obtain ⟨t, ht, rfl, hαv⟩ := hd.reps_rep hR
      rw [hd.phi_rep P ht, Finset.mem_biUnion] at hz
      obtain ⟨l, hl, hz⟩ := hz
      have hM : d.rep t ∈ d.ML := hd.leaves_ML ht (hd.rep_mem ht)
      refine ⟨l, hd.lf_S (Finset.mem_filter.1 hl).1, hz, ?_⟩
      simp only [hM, ↓reduceIte]; rw [hαv]
      exact ⟨hd.leaves_ML ht hl, (Finset.mem_filter.1 hl).2⟩
    · by_cases hM : v ∈ d.ML
      · simp [S090Data.Phi, hR, hM] at hz
      · rw [hd.phi_eq P hM] at hz
        exact ⟨v, hv, hz, by simp [hM]⟩
  intro v hv w hw hvw
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  obtain ⟨a, ha, hza, hca⟩ := hcls v hv z hz1
  obtain ⟨b, hb, hzb, hcb⟩ := hcls w hw z hz2
  have hab : a = b := by
    by_contra hne
    exact Finset.disjoint_left.1 (hP a ha b hb hne) hza hzb
  subst hab
  by_cases hvM : v ∈ d.ML <;> by_cases hwM : w ∈ d.ML <;>
    simp only [hvM, hwM, ↓reduceIte] at hca hcb
  · -- both merged: then both are representatives of the same core point
    have hvR : v ∈ d.Reps := by
      by_contra h
      simp [S090Data.Phi, h, hvM] at hz1
    have hwR : w ∈ d.Reps := by
      by_contra h
      simp [S090Data.Phi, h, hwM] at hz2
    obtain ⟨t, -, rfl, hαv⟩ := hd.reps_rep hvR
    obtain ⟨t', -, rfl, hαw⟩ := hd.reps_rep hwR
    apply hvw
    rw [← hαv, ← hca.2, hcb.2, hαw]
  · exact hwM (hcb ▸ hca.1)
  · exact hvM (hca ▸ hcb.1)
  · exact hvw (hca.symm.trans hcb)

/-- The size of the cluster of a representative. -/
lemma phi_card_rep {n : ℕ} {P : V → Finset (Fin n)} (hP : s088Disj S P) {t : V}
    (ht : t ∈ d.Mg) :
    (d.Phi P (d.rep t)).card = ∑ l ∈ s090leaves d.Lf d.α t, (P l).card := by
  rw [hd.phi_rep P ht, Finset.card_biUnion]
  intro l hl l' hl' hne
  exact hP l (hd.lf_S (Finset.mem_filter.1 hl).1) l' (hd.lf_S (Finset.mem_filter.1 hl').1) hne

end S090Data.ValidE

end merge2

section merge3

variable {V : Type*} [Fintype V] [DecidableEq V] {RF : V → V → Prop} [DecidableRel RF]

namespace S090Data.ValidE

variable {d : S090Data V} {p : ℝ} {S : Finset V} (hd : d.ValidE RF p S)
include hd

lemma lf_not_pd {u : V} (h : u ∈ d.Lf) : u ∉ d.Pd := fun h' =>
  Finset.disjoint_left.1 hd.disj_LP h h'
lemma lf_not_u {u : V} (h : u ∈ d.Lf) : u ∉ d.U := fun h' =>
  Finset.disjoint_left.1 hd.disj_LU h h'
lemma forced_S {u : V} (h : u ∈ s088Forced RF S) : u ∈ S := (Finset.mem_filter.1 h).1

/-- The pairs of `Dp`: ordinary absent pairs with no end a merged leaf, or the pairs of a
representative standing for all the leaves of its core point. -/
lemma dp_cases {e : V × V} (he : e ∈ d.Dp RF) :
    (e.1 ∉ d.ML ∧ e.2 ∉ d.ML ∧ e.1 ∈ S ∧ e.2 ∈ S ∧ ¬ RF e.1 e.2) ∨
    (∃ t ∈ d.Mg, e.1 = d.rep t ∧ e.2 ∉ d.ML ∧ e.2 ∈ S ∧
      ∀ l ∈ s090leaves d.Lf d.α t, ¬ RF l e.2) ∨
    (∃ t ∈ d.Mg, e.2 = d.rep t ∧ e.1 ∉ d.ML ∧ e.1 ∈ S ∧
      ∀ l ∈ s090leaves d.Lf d.α t, ¬ RF e.1 l) := by
  have hR0ML : ∀ x ∈ d.R0, x ∉ d.ML := fun x hx h => hd.lf_R0 (hd.ML_lf h) hx
  simp only [S090Data.Dp, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at he
  rcases he with ((⟨x, hx, rfl⟩ | ⟨w, hw, rfl⟩) | ⟨t, ht, rfl⟩) | ⟨hG, h1, h2⟩
  · left
    have hσ := (hd.cycles x hx).1
    have hab := s088_cp_absent RF hd.cycles hx
    rcases s088pp_mem RF d.σ x with h | h <;> rw [h] at hab ⊢
    · exact ⟨hR0ML x hx, hR0ML _ hσ, hd.R0_S hx, hd.R0_S hσ, hab⟩
    · exact ⟨hR0ML _ hσ, hR0ML x hx, hd.R0_S hσ, hd.R0_S hx, hab⟩
  · left
    have hwLU : w ∈ d.Lf ∪ d.U := by
      rcases hw with hw | hw
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.1 hw).1
      · exact Finset.mem_union_right _ hw
    have hwML : w ∉ d.ML := by
      rcases hw with hw | hw
      · exact (Finset.mem_sdiff.1 hw).2
      · exact fun h => hd.lf_not_u (hd.ML_lf h) hw
    have hwS : w ∈ S := by
      rcases Finset.mem_union.1 hwLU with h | h
      · exact hd.lf_S h
      · exact hd.u_S h
    have hαML : d.α w ∉ d.ML := by
      rcases hw with hw | hw
      · exact hR0ML _ (hd.leaf w (Finset.mem_sdiff.1 hw).1)
      · intro h
        obtain ⟨hMg, hl⟩ := hd.ML_leaves h
        exact ((hd.merged _ hMg).2.1 _ hl).2 w hw rfl
    have hαS : d.α w ∈ S := by
      rcases hw with hw | hw
      · exact hd.R0_S (hd.leaf w (Finset.mem_sdiff.1 hw).1)
      · exact hd.forced_S (hd.pend w hw).1
    have hab := hd.own_abs w hwLU
    rcases hd.own_mem w hwLU with h | h <;> rw [h] at hab ⊢
    · exact ⟨hwML, hαML, hwS, hαS, hab⟩
    · exact ⟨hαML, hwML, hαS, hwS, hab⟩
  · have hm := hd.merged t ht
    have htS : t ∈ S := hd.R0_S (hd.Mg_sub ht)
    have htML : t ∉ d.ML := hR0ML t (hd.Mg_sub ht)
    rcases hm.2.2.1 with hdir | hdir
    · right; left
      refine ⟨t, ht, ?_⟩
      rw [hdir _ (hd.rep_mem ht)]
      refine ⟨rfl, htML, htS, fun l hl => ?_⟩
      have := hd.own_abs l (Finset.mem_union_left _ (Finset.mem_filter.1 hl).1)
      rwa [hdir l hl] at this
    · right; right
      refine ⟨t, ht, ?_⟩
      rw [hdir _ (hd.rep_mem ht)]
      refine ⟨rfl, htML, htS, fun l hl => ?_⟩
      have := hd.own_abs l (Finset.mem_union_left _ (Finset.mem_filter.1 hl).1)
      rwa [hdir l hl] at this
  · obtain ⟨hS1, hS2, hab, -, -⟩ := hd.given e hG
    by_cases hM1 : e.1 ∈ d.ML
    · right; left
      have hR : e.1 ∈ d.Reps := by
        by_contra h; exact h1 (Finset.mem_sdiff.2 ⟨hM1, h⟩)
      obtain ⟨t, ht, he1, -⟩ := hd.reps_rep hR
      have hl : e.1 ∈ s090leaves d.Lf d.α t := he1 ▸ hd.rep_mem ht
      obtain ⟨hpd, h2', h1'⟩ := (hd.merged t ht).2.2.2.1 e hG (Or.inl hl)
      have hr2 : d.rcv e = e.2 := by
        rcases hd.rcv_end e hG with h | h
        · exact absurd (h ▸ hpd) (hd.lf_not_pd (Finset.mem_filter.1 hl).1)
        · exact h
      refine ⟨t, ht, he1, fun h => hd.lf_not_pd (hd.ML_lf h) (hr2 ▸ hpd), hS2,
        fun l hl' => (hd.given _ (h2' hr2 l hl').1).2.2.1⟩
    · by_cases hM2 : e.2 ∈ d.ML
      · right; right
        have hR : e.2 ∈ d.Reps := by
          by_contra h; exact h2 (Finset.mem_sdiff.2 ⟨hM2, h⟩)
        obtain ⟨t, ht, he2, -⟩ := hd.reps_rep hR
        have hl : e.2 ∈ s090leaves d.Lf d.α t := he2 ▸ hd.rep_mem ht
        obtain ⟨hpd, h2', h1'⟩ := (hd.merged t ht).2.2.2.1 e hG (Or.inr hl)
        have hr1 : d.rcv e = e.1 := by
          rcases hd.rcv_end e hG with h | h
          · exact h
          · exact absurd (h ▸ hpd) (hd.lf_not_pd (Finset.mem_filter.1 hl).1)
        refine ⟨t, ht, he2, hM1, hS1, fun l hl' => (hd.given _ (h1' hr1 l hl').1).2.2.1⟩
      · left; exact ⟨hM1, hM2, hS1, hS2, hab⟩

/-- The pairs of `Dp` are absent arrows between small points. -/
lemma dp_abs {e : V × V} (he : e ∈ d.Dp RF) : e.1 ∈ S ∧ e.2 ∈ S ∧ ¬ RF e.1 e.2 := by
  rcases hd.dp_cases he with h | ⟨t, ht, h1, -, h2, h3⟩ | ⟨t, ht, h1, -, h2, h3⟩
  · exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  · rw [h1]
    exact ⟨hd.lf_S (Finset.mem_filter.1 (hd.rep_mem ht)).1, h2, h3 _ (hd.rep_mem ht)⟩
  · rw [h1]
    exact ⟨h2, hd.lf_S (Finset.mem_filter.1 (hd.rep_mem ht)).1, h3 _ (hd.rep_mem ht)⟩

/-- The pairs of `Pinsp` are arrows `t → u` between small points, neither a merged leaf. -/
lemma pins_mem {e : V × V} (he : e ∈ d.Pinsp RF S) :
    e.1 ∈ s088Forced RF S ∧ e.1 ∉ d.ML ∧ e.2 ∈ d.Pd ∧ RF e.1 e.2 := by
  simp only [S090Data.Pinsp, Finset.mem_biUnion, Finset.mem_image] at he
  obtain ⟨u, hu, t, ht, rfl⟩ := he
  simp only [S090Data.pins, Finset.mem_filter, Finset.mem_sdiff] at ht
  exact ⟨ht.1.1, ht.1.2, hu, ht.2.2⟩

lemma dp_sub : d.Dp RF ⊆ S ×ˢ S := fun e he =>
  Finset.mem_product.2 ⟨(hd.dp_abs he).1, (hd.dp_abs he).2.1⟩

lemma pins_sub : d.Pinsp RF S ⊆ S ×ˢ S := fun e he =>
  Finset.mem_product.2 ⟨hd.forced_S (hd.pins_mem he).1, hd.pd_S (hd.pins_mem he).2.2.1⟩

lemma dp_pins_disj : Disjoint (d.Dp RF) (d.Pinsp RF S) :=
  Finset.disjoint_left.2 fun _ h1 h2 => (hd.dp_abs h1).2.2 (hd.pins_mem h2).2.2.2

lemma rp_sub : d.Rp RF S ⊆ S := fun _ h => hd.forced_S (Finset.mem_sdiff.1 h).1

/-- **The event for `Φ P`.** If the clusters `P` satisfy (N1)–(N4), then `Φ P` satisfies
(N1) for the pairs `Dp`, the forcing at the points `Rp`, and (N4) for the pins `Pinsp`. -/
lemma phi_event (hS : ¬ s088Excluded RF S) {n B' : ℕ} {P : V → Finset (Fin n)}
    {E : Config n} (hEv : s088Ev RF S P B' E) (hN4 : s090N4 RF S P E) :
    (∀ cu ∈ d.Dp RF, ∀ a ∈ d.Phi P cu.1, ∀ b ∈ d.Phi P cu.2, E a b = false) ∧
    (∀ z, z ∉ S.biUnion (d.Phi P) → ∀ t ∈ d.Rp RF S, ∃ v ∈ d.Phi P t, E z v = true) ∧
    (∀ tu ∈ d.Pinsp RF S, ∀ a ∈ d.Phi P tu.1, ∃ b ∈ d.Phi P tu.2, E a b = true) := by
  refine ⟨fun cu hcu a ha b hb => ?_, fun z hz t ht => ?_, fun tu htu a ha => ?_⟩
  · rcases hd.dp_cases hcu with ⟨h1, h2, h3, h4, h5⟩ | ⟨t, ht, h1, h2, h3, h4⟩ |
      ⟨t, ht, h1, h2, h3, h4⟩
    · rw [hd.phi_eq P h1] at ha
      rw [hd.phi_eq P h2] at hb
      exact hEv.1 _ h3 _ h4 h5 a ha b hb
    · rw [h1, hd.phi_rep P ht, Finset.mem_biUnion] at ha
      obtain ⟨l, hl, ha⟩ := ha
      rw [hd.phi_eq P h2] at hb
      exact hEv.1 l (hd.lf_S (Finset.mem_filter.1 hl).1) _ h3 (h4 l hl) a ha b hb
    · rw [h1, hd.phi_rep P ht, Finset.mem_biUnion] at hb
      obtain ⟨l, hl, hb⟩ := hb
      rw [hd.phi_eq P h2] at ha
      exact hEv.1 _ h3 l (hd.lf_S (Finset.mem_filter.1 hl).1) (h4 l hl) a ha b hb
  · rw [hd.phi_biUnion P] at hz
    obtain ⟨htF, htML⟩ := Finset.mem_sdiff.1 ht
    obtain ⟨htS, htf⟩ := Finset.mem_filter.1 htF
    obtain ⟨a, ha, hpat, -⟩ := hEv.2.1 z hz
    have hat : RF a t := by
      by_contra hat
      exact hS (Or.inr (Or.inr ⟨t, htS, htf, a, ha, Or.inl hat⟩))
    rw [hd.phi_eq P htML]
    exact (hpat t htS).2 hat
  · obtain ⟨h1, h2, h3, h4⟩ := hd.pins_mem htu
    have h2' : tu.2 ∉ d.ML := fun h => hd.lf_not_pd (hd.ML_lf h) h3
    rw [hd.phi_eq P h2] at ha
    rw [hd.phi_eq P h2']
    exact hN4 _ (hd.forced_S h1) _ (hd.pd_S h3) h4 a ha

end S090Data.ValidE

end merge3

section union

variable {V : Type*} [Fintype V] [DecidableEq V] {RF : V → V → Prop} [DecidableRel RF]

namespace S090Data.ValidE

variable {d : S090Data V} {p : ℝ} {S : Finset V} (hd : d.ValidE RF p S)
include hd

open Classical in
/-- **The union bound for the good configurations**, with the merged clusters counted through
their unions. -/
theorem good_union (hp0 : 0 < p) (hp1 : p < 1) (hS : ¬ s088Excluded RF S)
    {n b B' K1 : ℕ} {τ : ℝ} (hτ : (n : ℝ) * (1 - p) ^ K1 ≤ τ) (hn : 1 ≤ n)
    (hfac : (Fintype.card V : ℝ) * (Fintype.card V * b) * (τ / n) ≤ Real.log 2) :
    prob p (fun E : Config n => ∃ P ∈ (s088Configs n b S).filter
        (fun P => ∀ t ∈ s088Forced RF S, K1 ≤ (P t).card),
        s088Ev RF S P B' E ∧ s090N4 RF S P E) ≤
      ∑ k ∈ Fintype.piFinset (d.box RF S K1 b),
        (∏ t, (n.choose (k t) : ℝ)) * (2 * d.W RF S p n k) := by
  set good := (s088Configs n b S).filter (fun P => ∀ t ∈ s088Forced RF S, K1 ≤ (P t).card)
  have hW0 : ∀ k, 0 ≤ 2 * d.W RF S p n k := by
    intro k
    have : ∀ m : ℕ, 0 ≤ 1 - (1 - p) ^ m := fun m => by
      have := pow_le_one₀ (n := m) (by linarith : (0 : ℝ) ≤ 1 - p) (by linarith); linarith
    unfold S090Data.W
    have h1 : (0 : ℝ) ≤ 1 - p := by linarith
    have h2 : 0 ≤ ∏ tu ∈ d.Pinsp RF S, (1 - (1 - p) ^ k tu.2) ^ k tu.1 :=
      Finset.prod_nonneg fun tu _ => pow_nonneg (this _) _
    positivity
  -- each `Φ P` of a good `P`
  have hone : ∀ P ∈ good, prob p (fun E : Config n =>
      (∀ cu ∈ d.Dp RF, ∀ a ∈ d.Phi P cu.1, ∀ b ∈ d.Phi P cu.2, E a b = false) ∧
      (∀ z, z ∉ S.biUnion (d.Phi P) → ∀ t ∈ d.Rp RF S, ∃ v ∈ d.Phi P t, E z v = true) ∧
      (∀ tu ∈ d.Pinsp RF S, ∀ a ∈ d.Phi P tu.1, ∃ b ∈ d.Phi P tu.2, E a b = true)) ≤
        2 * d.W RF S p n (fun t => (d.Phi P t).card) := by
    intro P hP
    obtain ⟨hPc, hPg⟩ := Finset.mem_filter.1 hP
    have hdisj : s088Disj S P := (Finset.mem_filter.1 hPc).2
    have hU : (S.biUnion (d.Phi P)).card ≤ Fintype.card V * b := by
      rw [hd.phi_biUnion P]; exact s088_card_U hPc
    have hRc : ((d.Rp RF S).card : ℝ) ≤ Fintype.card V := by
      exact_mod_cast Finset.card_le_univ _
    have hfac' : ((d.Rp RF S).card : ℝ) * ((Fintype.card V * b : ℕ) : ℝ) * (τ / n) ≤
        Real.log 2 := by
      have hτ0 : 0 ≤ τ / n := div_nonneg (le_trans (by positivity) hτ) (by positivity)
      push_cast
      refine le_trans ?_ hfac
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hRc (by positivity)) hτ0
    exact s090_good_core hp0 hp1 hτ hn S (d.Rp RF S) (d.Dp RF) (d.Pinsp RF S) (d.Phi P)
      (hd.phi_disj hdisj) hd.rp_sub hd.dp_sub hd.pins_sub hd.dp_pins_disj hU hfac'
      (fun t ht => by
        rw [hd.phi_eq P (Finset.mem_sdiff.1 ht).2]; exact hPg t (Finset.mem_sdiff.1 ht).1)
  -- the image lies in the box
  have hbox : ∀ P ∈ good, d.Phi P ∈ Fintype.piFinset fun v =>
      (univ : Finset (Finset (Fin n))).filter fun X => X.card ∈ d.box RF S K1 b v := by
    intro P hP
    obtain ⟨hPc, hPg⟩ := Finset.mem_filter.1 hP
    have hdisj : s088Disj S P := (Finset.mem_filter.1 hPc).2
    have hPbox := Fintype.mem_piFinset.1 (Finset.mem_filter.1 hPc).1
    rw [Fintype.mem_piFinset]
    intro v
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    unfold S090Data.box
    by_cases hR : v ∈ d.Reps
    · obtain ⟨t, ht, rfl, hαv⟩ := hd.reps_rep hR
      simp only [hR, ↓reduceIte]
      rw [hαv, hd.phi_card_rep hdisj ht, Finset.mem_Icc]
      have hlb : ∀ l ∈ s090leaves d.Lf d.α t, K1 ≤ (P l).card ∧ (P l).card ≤ b := by
        intro l hl
        have hlS := hd.lf_S (Finset.mem_filter.1 hl).1
        have := hPbox l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hlS, ↓reduceIte,
          Finset.mem_Icc] at this
        exact ⟨hPg l ((hd.merged t ht).2.1 l hl).1, this.2⟩
      constructor
      · calc (s090leaves d.Lf d.α t).card * K1 = ∑ _l ∈ s090leaves d.Lf d.α t, K1 := by
              simp
          _ ≤ _ := Finset.sum_le_sum fun l hl => (hlb l hl).1
      · calc ∑ l ∈ s090leaves d.Lf d.α t, (P l).card ≤ ∑ _l ∈ s090leaves d.Lf d.α t, b :=
              Finset.sum_le_sum fun l hl => (hlb l hl).2
          _ = _ := by simp
    · simp only [hR, ↓reduceIte]
      by_cases hM : v ∈ d.ML
      · simp [S090Data.Phi, hR, hM]
      · simp only [hM, ↓reduceIte]
        rw [hd.phi_eq P hM]
        have := hPbox v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
        simp only [s088gBx]
        by_cases hvS : v ∈ S
        · simp only [hvS, ↓reduceIte, Finset.mem_Icc] at this ⊢
          split_ifs with hF
          · exact Finset.mem_Icc.2 ⟨hPg v hF, this.2⟩
          · exact Finset.mem_Icc.2 this
        · simpa [hvS] using this
  calc prob p (fun E : Config n => ∃ P ∈ good, s088Ev RF S P B' E ∧ s090N4 RF S P E)
      ≤ prob p (fun E : Config n => ∃ Q ∈ good.image d.Phi,
          (∀ cu ∈ d.Dp RF, ∀ a ∈ Q cu.1, ∀ b ∈ Q cu.2, E a b = false) ∧
          (∀ z, z ∉ S.biUnion Q → ∀ t ∈ d.Rp RF S, ∃ v ∈ Q t, E z v = true) ∧
          (∀ tu ∈ d.Pinsp RF S, ∀ a ∈ Q tu.1, ∃ b ∈ Q tu.2, E a b = true)) := by
        refine prob_mono hp0.le hp1.le fun E ⟨P, hP, hEv, hN4⟩ => ⟨d.Phi P,
          Finset.mem_image_of_mem _ hP, hd.phi_event hS hEv hN4⟩
    _ ≤ ∑ Q ∈ good.image d.Phi, prob p (fun E : Config n =>
          (∀ cu ∈ d.Dp RF, ∀ a ∈ Q cu.1, ∀ b ∈ Q cu.2, E a b = false) ∧
          (∀ z, z ∉ S.biUnion Q → ∀ t ∈ d.Rp RF S, ∃ v ∈ Q t, E z v = true) ∧
          (∀ tu ∈ d.Pinsp RF S, ∀ a ∈ Q tu.1, ∃ b ∈ Q tu.2, E a b = true)) :=
        prob_exists_le hp0.le hp1.le _ _
    _ ≤ ∑ Q ∈ good.image d.Phi, 2 * d.W RF S p n (fun t => (Q t).card) := by
        refine Finset.sum_le_sum fun Q hQ => ?_
        obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hQ
        exact hone P hP
    _ ≤ ∑ Q ∈ Fintype.piFinset (fun v => (univ : Finset (Finset (Fin n))).filter
          fun X => X.card ∈ d.box RF S K1 b v), 2 * d.W RF S p n (fun t => (Q t).card) :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun Q hQ => by
          obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hQ
          exact hbox P hP) (fun _ _ _ => hW0 _)
    _ = _ := s088_sum_by_sizes (d.box RF S K1 b) (fun k => 2 * d.W RF S p n k)

end S090Data.ValidE

end union

section expo

variable {V : Type*} [Fintype V] [DecidableEq V] {RF : V → V → Prop} [DecidableRel RF]

namespace S090Data.ValidE

variable {d : S090Data V} {p : ℝ} {S : Finset V} (hd : d.ValidE RF p S)
include hd

lemma rep_inj {t t' : V} (ht : t ∈ d.Mg) (ht' : t' ∈ d.Mg) (h : d.rep t = d.rep t') :
    t = t' := by
  rw [← hd.rep_alpha ht, ← hd.rep_alpha ht', h]

lemma rh_ML {v : V} (hv : v ∈ d.ML) : d.rh v ∈ d.ML := by
  obtain ⟨hMg, -⟩ := hd.ML_leaves hv
  simp only [S090Data.rh, hv, ↓reduceIte]
  exact hd.leaves_ML hMg (hd.rep_mem hMg)

lemma rh_not_ML {v : V} (hv : v ∉ d.ML) : d.rh v = v := by simp [S090Data.rh, hv]

lemma pd_not_ML {u : V} (hu : u ∈ d.Pd) : u ∉ d.ML := fun h => hd.lf_not_pd (hd.ML_lf h) hu

lemma reps_not_NR {v : V} (hv : v ∈ d.Reps) : v ∉ d.NR := fun h => (Finset.mem_sdiff.1 h).2 hv

/-- A given pair with an end at a merged leaf of `t` is given to the other end, a paid
point. -/
lemma given_ML1 {e : V × V} (he : e ∈ d.Gv) {t : V} (ht : t ∈ d.Mg)
    (h1 : e.1 ∈ s090leaves d.Lf d.α t) :
    d.rcv e = e.2 ∧ e.2 ∈ d.Pd ∧ ∀ l ∈ s090leaves d.Lf d.α t, (l, e.2) ∈ d.Gv ∧
      d.rcv (l, e.2) = e.2 := by
  obtain ⟨hpd, h2', -⟩ := (hd.merged t ht).2.2.2.1 e he (Or.inl h1)
  have hr : d.rcv e = e.2 := by
    rcases hd.rcv_end e he with h | h
    · exact absurd (h ▸ hpd) (hd.lf_not_pd (Finset.mem_filter.1 h1).1)
    · exact h
  exact ⟨hr, hr ▸ hpd, h2' hr⟩

lemma given_ML2 {e : V × V} (he : e ∈ d.Gv) {t : V} (ht : t ∈ d.Mg)
    (h2 : e.2 ∈ s090leaves d.Lf d.α t) :
    d.rcv e = e.1 ∧ e.1 ∈ d.Pd ∧ ∀ l ∈ s090leaves d.Lf d.α t, (e.1, l) ∈ d.Gv ∧
      d.rcv (e.1, l) = e.1 := by
  obtain ⟨hpd, -, h1'⟩ := (hd.merged t ht).2.2.2.1 e he (Or.inr h2)
  have hr : d.rcv e = e.1 := by
    rcases hd.rcv_end e he with h | h
    · exact h
    · exact absurd (h ▸ hpd) (hd.lf_not_pd (Finset.mem_filter.1 h2).1)
  exact ⟨hr, hr ▸ hpd, h1' hr⟩

/-- `π e = (rh e.1, rh e.2)` maps the given pairs to the kept ones. -/
lemma pi_mem {e : V × V} (he : e ∈ d.Gv) : (d.rh e.1, d.rh e.2) ∈ d.Dg := by
  unfold S090Data.Dg
  by_cases h1 : e.1 ∈ d.ML
  · obtain ⟨hMg, hl⟩ := hd.ML_leaves h1
    obtain ⟨-, hpd, hfam⟩ := hd.given_ML1 he hMg hl
    have h2 : e.2 ∉ d.ML := hd.pd_not_ML hpd
    simp only [S090Data.rh, h1, h2, ↓reduceIte, Finset.mem_filter]
    refine ⟨(hfam _ (hd.rep_mem hMg)).1, hd.reps_not_NR (Finset.mem_image_of_mem _ hMg),
      fun h => h2 (Finset.mem_sdiff.1 h).1⟩
  · by_cases h2 : e.2 ∈ d.ML
    · obtain ⟨hMg, hl⟩ := hd.ML_leaves h2
      obtain ⟨-, hpd, hfam⟩ := hd.given_ML2 he hMg hl
      simp only [S090Data.rh, h1, h2, ↓reduceIte, Finset.mem_filter]
      refine ⟨(hfam _ (hd.rep_mem hMg)).1, fun h => h1 (Finset.mem_sdiff.1 h).1,
        hd.reps_not_NR (Finset.mem_image_of_mem _ hMg)⟩
    · simp only [S090Data.rh, h1, h2, ↓reduceIte, Finset.mem_filter]
      exact ⟨he, fun h => h1 (Finset.mem_sdiff.1 h).1, fun h => h2 (Finset.mem_sdiff.1 h).1⟩

/-- **One kept pair** pays the charges of the given pairs it stands for, and its surplus. -/
lemma pair_le {K1 : ℕ} {k : V → ℕ} (hk : d.Sizes RF S K1 k) {e' : V × V} (he' : e' ∈ d.Dg) :
    ∑ e ∈ d.Gv.filter (fun e => (d.rh e.1, d.rh e.2) = e'), d.chg K1 k e +
      d.extra K1 k e' ≤ k e'.1 * k e'.2 := by
  obtain ⟨heG, hn1, hn2⟩ := Finset.mem_filter.1 he'
  obtain ⟨hS1, hS2, -, -, -⟩ := hd.given e' heG
  by_cases h1 : e'.1 ∈ d.ML
  · -- `e' = (rep t, u)`
    have hR : e'.1 ∈ d.Reps := by by_contra h; exact hn1 (Finset.mem_sdiff.2 ⟨h1, h⟩)
    obtain ⟨t, ht, he1, -⟩ := hd.reps_rep hR
    have hl1 : e'.1 ∈ s090leaves d.Lf d.α t := he1 ▸ hd.rep_mem ht
    obtain ⟨hr, hpd, -⟩ := hd.given_ML1 heG ht hl1
    set u := e'.2
    have huML : u ∉ d.ML := hd.pd_not_ML hpd
    have hfib : ∀ e ∈ d.Gv.filter (fun e => (d.rh e.1, d.rh e.2) = e'),
        e.1 ∈ s090leaves d.Lf d.α t ∧ e.2 = u ∧ d.chg K1 k e = K1 * k u := by
      intro e he
      obtain ⟨heG', hpi⟩ := Finset.mem_filter.1 he
      have hpi1 : d.rh e.1 = e'.1 := congrArg Prod.fst hpi
      have hpi2 : d.rh e.2 = u := congrArg Prod.snd hpi
      have he1ML : e.1 ∈ d.ML := by
        by_contra h; rw [hd.rh_not_ML h] at hpi1; exact h (hpi1 ▸ h1)
      have he2ML : e.2 ∉ d.ML := fun h => huML (hpi2 ▸ hd.rh_ML h)
      rw [hd.rh_not_ML he2ML] at hpi2
      obtain ⟨hMg, hl⟩ := hd.ML_leaves he1ML
      have hαt : d.α e.1 = t := by
        simp only [S090Data.rh, he1ML, ↓reduceIte] at hpi1
        exact hd.rep_inj hMg ht (hpi1.trans he1)
      rw [hαt] at hl
      obtain ⟨hr', hpd', -⟩ := hd.given_ML1 heG' ht hl
      refine ⟨hl, hpi2, ?_⟩
      simp only [S090Data.chg, hr', hpi2, hpd, ↓reduceIte]
    have hcard : (d.Gv.filter (fun e => (d.rh e.1, d.rh e.2) = e')).card ≤
        (s090leaves d.Lf d.α t).card := by
      refine Finset.card_le_card_of_injOn (fun e => e.1) (fun e he => (hfib e he).1) ?_
      intro e he e2 he2 h
      exact Prod.ext h (((hfib e he).2.1).trans ((hfib e2 he2).2.1).symm)
    have hsum : ∑ e ∈ d.Gv.filter (fun e => (d.rh e.1, d.rh e.2) = e'), d.chg K1 k e =
        (d.Gv.filter (fun e => (d.rh e.1, d.rh e.2) = e')).card * (K1 * k u) := by
      rw [Finset.sum_congr rfl fun e he => (hfib e he).2.2, Finset.sum_const, smul_eq_mul]
    -- the surplus
    have hext : d.extra K1 k e' = k e'.1 - (s090leaves d.Lf d.α t).card * K1 := by
      unfold S090Data.extra
      have hA : ∑ l ∈ d.Lf \ d.ML, (if d.rcv e' ∈ d.Pd ∧ s090other e' (d.rcv e') = l then
          k l - K1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun l hl => if_neg fun ⟨_, ho⟩ => ?_
        have : s090other e' (d.rcv e') = e'.1 := by
          rw [hr]; unfold s090other; split_ifs with h; exacts [h, rfl]
        exact (Finset.mem_sdiff.1 hl).2 (ho ▸ this ▸ h1)
      have hB : ∑ t' ∈ d.Mg, (if e'.1 = d.rep t' ∨ e'.2 = d.rep t' then
          k (d.rep t') - (s090leaves d.Lf d.α t').card * K1 else 0) =
          k e'.1 - (s090leaves d.Lf d.α t).card * K1 := by
        rw [Finset.sum_eq_single t]
        · simp only [he1, true_or, ↓reduceIte]
        · intro t' ht' hne
          refine if_neg fun h => ?_
          rcases h with h | h
          · exact hne (hd.rep_inj ht' ht (h.symm.trans he1))
          · have h' : u = d.rep t' := h
            exact huML (h' ▸ hd.leaves_ML ht' (hd.rep_mem ht'))
        · intro h; exact absurd ht h
      rw [hA, hB, zero_add]
    rw [hsum, hext]
    have hz := hk.rep t ht
    rw [← he1] at hz
    have hu1 : 1 ≤ k u := hk.small u hS2 huML
    have h3 : (d.Gv.filter (fun e => (d.rh e.1, d.rh e.2) = e')).card * (K1 * k u) ≤
        (s090leaves d.Lf d.α t).card * K1 * k u := by
      rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcard)
    have h4 : (s090leaves d.Lf d.α t).card * K1 * k u + (k e'.1 -
        (s090leaves d.Lf d.α t).card * K1) ≤ k e'.1 * k u := by
      set m := (s090leaves d.Lf d.α t).card * K1
      obtain ⟨z, hz'⟩ := Nat.exists_eq_add_of_le hz
      rw [hz', Nat.add_sub_cancel_left]
      nlinarith
    omega
  · by_cases h2 : e'.2 ∈ d.ML
    · -- `e' = (u, rep t)`
      have hR : e'.2 ∈ d.Reps := by by_contra h; exact hn2 (Finset.mem_sdiff.2 ⟨h2, h⟩)
      obtain ⟨t, ht, he2, -⟩ := hd.reps_rep hR
      have hl2 : e'.2 ∈ s090leaves d.Lf d.α t := he2 ▸ hd.rep_mem ht
      obtain ⟨hr, hpd, -⟩ := hd.given_ML2 heG ht hl2
      set u := e'.1
      have huML : u ∉ d.ML := hd.pd_not_ML hpd
      have hfib : ∀ e ∈ d.Gv.filter (fun e => (d.rh e.1, d.rh e.2) = e'),
          e.2 ∈ s090leaves d.Lf d.α t ∧ e.1 = u ∧ d.chg K1 k e = K1 * k u := by
        intro e he
        obtain ⟨heG', hpi⟩ := Finset.mem_filter.1 he
        have hpi1 : d.rh e.1 = u := congrArg Prod.fst hpi
        have hpi2 : d.rh e.2 = e'.2 := congrArg Prod.snd hpi
        have he2ML : e.2 ∈ d.ML := by
          by_contra h; rw [hd.rh_not_ML h] at hpi2; exact h (hpi2 ▸ h2)
        have he1ML : e.1 ∉ d.ML := fun h => huML (hpi1 ▸ hd.rh_ML h)
        rw [hd.rh_not_ML he1ML] at hpi1
        obtain ⟨hMg, hl⟩ := hd.ML_leaves he2ML
        have hαt : d.α e.2 = t := by
          simp only [S090Data.rh, he2ML, ↓reduceIte] at hpi2
          exact hd.rep_inj hMg ht (hpi2.trans he2)
        rw [hαt] at hl
        obtain ⟨hr', hpd', -⟩ := hd.given_ML2 heG' ht hl
        refine ⟨hl, hpi1, ?_⟩
        simp only [S090Data.chg, hr', hpi1, hpd, ↓reduceIte]
      have hcard : (d.Gv.filter (fun e => (d.rh e.1, d.rh e.2) = e')).card ≤
          (s090leaves d.Lf d.α t).card := by
        refine Finset.card_le_card_of_injOn (fun e => e.2) (fun e he => (hfib e he).1) ?_
        intro e he e2 he2 h
        exact Prod.ext (((hfib e he).2.1).trans ((hfib e2 he2).2.1).symm) h
      have hsum : ∑ e ∈ d.Gv.filter (fun e => (d.rh e.1, d.rh e.2) = e'), d.chg K1 k e =
          (d.Gv.filter (fun e => (d.rh e.1, d.rh e.2) = e')).card * (K1 * k u) := by
        rw [Finset.sum_congr rfl fun e he => (hfib e he).2.2, Finset.sum_const, smul_eq_mul]
      have hext : d.extra K1 k e' = k e'.2 - (s090leaves d.Lf d.α t).card * K1 := by
        unfold S090Data.extra
        have hA : ∑ l ∈ d.Lf \ d.ML, (if d.rcv e' ∈ d.Pd ∧ s090other e' (d.rcv e') = l then
            k l - K1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun l hl => if_neg fun ⟨_, ho⟩ => ?_
          have : s090other e' (d.rcv e') = e'.2 := by
            rw [hr]; unfold s090other; split_ifs with h; exacts [rfl, absurd rfl h]
          exact (Finset.mem_sdiff.1 hl).2 (ho ▸ this ▸ h2)
        have hB : ∑ t' ∈ d.Mg, (if e'.1 = d.rep t' ∨ e'.2 = d.rep t' then
            k (d.rep t') - (s090leaves d.Lf d.α t').card * K1 else 0) =
            k e'.2 - (s090leaves d.Lf d.α t).card * K1 := by
          rw [Finset.sum_eq_single t]
          · simp only [he2, or_true, ↓reduceIte]
          · intro t' ht' hne
            refine if_neg fun h => ?_
            rcases h with h | h
            · have h' : u = d.rep t' := h
              exact huML (h' ▸ hd.leaves_ML ht' (hd.rep_mem ht'))
            · exact hne (hd.rep_inj ht' ht (h.symm.trans he2))
          · intro h; exact absurd ht h
        rw [hA, hB, zero_add]
      rw [hsum, hext]
      have hz := hk.rep t ht
      rw [← he2] at hz
      have hu1 : 1 ≤ k u := hk.small u hS1 huML
      have h3 : (d.Gv.filter (fun e => (d.rh e.1, d.rh e.2) = e')).card * (K1 * k u) ≤
          (s090leaves d.Lf d.α t).card * K1 * k u := by
        rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcard)
      have h4 : (s090leaves d.Lf d.α t).card * K1 * k u + (k e'.2 -
          (s090leaves d.Lf d.α t).card * K1) ≤ k u * k e'.2 := by
        set m := (s090leaves d.Lf d.α t).card * K1
        obtain ⟨z, hz'⟩ := Nat.exists_eq_add_of_le hz
        rw [hz', Nat.add_sub_cancel_left]
        nlinarith
      omega
    · -- no end a merged leaf
      have hfib : d.Gv.filter (fun e => (d.rh e.1, d.rh e.2) = e') ⊆ {e'} := by
        intro e he
        obtain ⟨-, hpi⟩ := Finset.mem_filter.1 he
        have hpi1 : d.rh e.1 = e'.1 := congrArg Prod.fst hpi
        have hpi2 : d.rh e.2 = e'.2 := congrArg Prod.snd hpi
        have he1 : e.1 ∉ d.ML := fun h => h1 (hpi1 ▸ hd.rh_ML h)
        have he2 : e.2 ∉ d.ML := fun h => h2 (hpi2 ▸ hd.rh_ML h)
        rw [hd.rh_not_ML he1] at hpi1
        rw [hd.rh_not_ML he2] at hpi2
        exact Finset.mem_singleton.2 (Prod.ext hpi1 hpi2)
      have hsum : ∑ e ∈ d.Gv.filter (fun e => (d.rh e.1, d.rh e.2) = e'), d.chg K1 k e ≤
          d.chg K1 k e' :=
        (Finset.sum_le_sum_of_subset hfib).trans (by simp)
      have hB : ∑ t' ∈ d.Mg, (if e'.1 = d.rep t' ∨ e'.2 = d.rep t' then
          k (d.rep t') - (s090leaves d.Lf d.α t').card * K1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun t' ht' => if_neg fun h => ?_
        rcases h with h | h
        · exact h1 (h ▸ hd.leaves_ML ht' (hd.rep_mem ht'))
        · exact h2 (h ▸ hd.leaves_ML ht' (hd.rep_mem ht'))
      have hk1 := hk.small _ hS1 h1
      have hk2 := hk.small _ hS2 h2
      refine le_trans (Nat.add_le_add_right hsum _) ?_
      unfold S090Data.extra
      rw [hB, add_zero]
      rcases hd.rcv_ok e' heG with hL | ⟨hP, hF⟩
      · -- given to a leaf: the surplus is `0`
        have hA : ∑ l ∈ d.Lf \ d.ML, (if d.rcv e' ∈ d.Pd ∧ s090other e' (d.rcv e') = l then
            k l - K1 else 0) = 0 :=
          Finset.sum_eq_zero fun l _ => if_neg fun ⟨h, _⟩ => hd.lf_not_pd hL h
        rw [hA, add_zero]
        simp only [S090Data.chg, hd.lf_not_pd hL, ↓reduceIte]
        rcases hd.rcv_end e' heG with h | h <;> rw [h]
        · exact Nat.le_mul_of_pos_right _ hk2
        · exact Nat.le_mul_of_pos_left _ hk1
      · -- given to a paid point `u`, the other end `c` is forced
        rw [show d.chg K1 k e' = K1 * k (d.rcv e') by simp [S090Data.chg, hP]]
        set c := s090other e' (d.rcv e')
        have hcML : c ∉ d.ML := by
          rcases hd.rcv_end e' heG with h | h
          · have : c = e'.2 := by simp [c, s090other, h]
            rw [this]; exact h2
          · by_cases h' : d.rcv e' = e'.1
            · have : c = e'.2 := by simp [c, s090other, h']
              rw [this]; exact h2
            · have : c = e'.1 := by simp [c, s090other, h']
              rw [this]; exact h1
        have hkc : K1 ≤ k c := hk.forced c hF hcML
        have hA : ∑ l ∈ d.Lf \ d.ML, (if d.rcv e' ∈ d.Pd ∧ s090other e' (d.rcv e') = l then
            k l - K1 else 0) ≤ k c - K1 := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
          refine le_trans (Finset.sum_le_sum fun l hl => ?_) (Finset.sum_le_card_nsmul _ _
            (k c - K1) fun _ _ => le_rfl) |>.trans ?_
          · have := (Finset.mem_filter.1 hl).2.2
            rw [← this]
          · rw [smul_eq_mul]
            have : ((d.Lf \ d.ML).filter fun l => d.rcv e' ∈ d.Pd ∧
                s090other e' (d.rcv e') = l).card ≤ 1 :=
              Finset.card_le_one.2 fun a ha b hb =>
                ((Finset.mem_filter.1 ha).2.2).symm.trans (Finset.mem_filter.1 hb).2.2
            calc _ ≤ 1 * (k c - K1) := Nat.mul_le_mul_right _ this
              _ = _ := one_mul _
        have hku : 1 ≤ k (d.rcv e') := by
          rcases hd.rcv_end e' heG with h | h <;> rw [h]
          · exact hk1
          · exact hk2
        -- `k_{e'.1} k_{e'.2} = k_u k_c`
        have hprod : k e'.1 * k e'.2 = k (d.rcv e') * k c := by
          rcases hd.rcv_end e' heG with h | h
          · have : c = e'.2 := by simp [c, s090other, h]
            rw [this, h]
          · by_cases h' : d.rcv e' = e'.1
            · have : c = e'.2 := by simp [c, s090other, h']
              rw [this, h']
            · have : c = e'.1 := by simp [c, s090other, h']
              rw [this, h, mul_comm]
        rw [hprod]
        obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le hkc
        have : k c - K1 = z := by omega
        rw [this] at hA
        rw [hz]
        nlinarith

omit hd in
/-- A pair with exactly one end in `R0` determines that end's partner. -/
lemma one_end {R0 : Finset V} {e : V × V} {x y x' y' : V} (hx : x ∉ R0) (hy : y ∈ R0)
    (hx' : x' ∉ R0) (hy' : y' ∈ R0) (h1 : e = (x, y) ∨ e = (y, x))
    (h2 : e = (x', y') ∨ e = (y', x')) : x = x' := by
  rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> simp only [Prod.mk.injEq] at h
  · exact h.1
  · exact absurd (h.1 ▸ hy') hx
  · exact absurd (h.2 ▸ hy') hx
  · exact h.2

lemma own_inj : Set.InjOn d.own ↑((d.Lf \ d.ML) ∪ d.U) := by
  intro w hw w' hw' h
  rw [Finset.mem_coe] at hw hw'
  have hLU : ∀ v ∈ (d.Lf \ d.ML) ∪ d.U, v ∈ d.Lf ∪ d.U := fun v hv => by
    rcases Finset.mem_union.1 hv with h | h
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.1 h).1
    · exact Finset.mem_union_right _ h
  have hm := hd.own_mem w (hLU w hw)
  have hm' := hd.own_mem w' (hLU w' hw')
  simp only [Finset.mem_union] at hw hw'
  rcases hw with hw | hw <;> rcases hw' with hw' | hw'
  · have hl := (Finset.mem_sdiff.1 hw).1
    have hl' := (Finset.mem_sdiff.1 hw').1
    exact one_end (hd.lf_R0 hl) (hd.leaf w hl) (hd.lf_R0 hl') (hd.leaf w' hl') hm (h ▸ hm')
  · exfalso
    have hl := (Finset.mem_sdiff.1 hw).1
    have hy := hd.leaf w hl
    rcases hm with e1 | e1 <;> rcases hm' with e2 | e2 <;> rw [e1, e2] at h <;>
      simp only [Prod.mk.injEq] at h
    · exact (hd.pend w' hw').2.1 (h.2 ▸ hy)
    · exact hd.u_R0 hw' (h.2 ▸ hy)
    · exact hd.u_R0 hw' (h.1 ▸ hy)
    · exact (hd.pend w' hw').2.1 (h.1 ▸ hy)
  · exfalso
    have hl := (Finset.mem_sdiff.1 hw').1
    have hy := hd.leaf w' hl
    rcases hm with e1 | e1 <;> rcases hm' with e2 | e2 <;> rw [e1, e2] at h <;>
      simp only [Prod.mk.injEq] at h
    · exact (hd.pend w hw).2.1 (h.2.symm ▸ hy)
    · exact hd.u_R0 hw (h.1.symm ▸ hy)
    · exact hd.u_R0 hw (h.2.symm ▸ hy)
    · exact (hd.pend w hw).2.1 (h.1.symm ▸ hy)
  · exact s088_own_inj hd.pend_noReturn d.own (fun u hu => hd.own_mem u
      (Finset.mem_union_right _ hu)) hw hw' h

lemma own_rep {t : V} (ht : t ∈ d.Mg) :
    d.own (d.rep t) = (d.rep t, t) ∨ d.own (d.rep t) = (t, d.rep t) := by
  have := hd.own_mem (d.rep t) (Finset.mem_union_left _ (Finset.mem_filter.1 (hd.rep_mem ht)).1)
  rwa [hd.rep_alpha ht] at this

lemma own_rep_inj : Set.InjOn (fun t => d.own (d.rep t)) d.Mg := by
  intro t ht t' ht' h
  have hl := (Finset.mem_filter.1 (hd.rep_mem ht)).1
  have hl' := (Finset.mem_filter.1 (hd.rep_mem ht')).1
  exact hd.rep_inj ht ht' (one_end (hd.lf_R0 hl) (hd.Mg_sub ht) (hd.lf_R0 hl')
    (hd.Mg_sub ht') (hd.own_rep ht) (by
    have h' : d.own (d.rep t) = d.own (d.rep t') := h
    rw [h']; exact hd.own_rep ht'))

/-- **The exponent**, split into the cycles, the own pairs, the representatives, the charges
of all given pairs and the surplus. -/
lemma expo {K1 : ℕ} {k : V → ℕ} (hk : d.Sizes RF S K1 k) :
    ∑ x ∈ d.R0, k x * k (d.σ x) + ∑ w ∈ (d.Lf \ d.ML) ∪ d.U, k w * k (d.α w) +
      ∑ t ∈ d.Mg, k (d.rep t) * k t + ∑ e ∈ d.Gv, d.chg K1 k e +
      ∑ e ∈ d.Dg, d.extra K1 k e ≤ ∑ e ∈ d.Dp RF, k e.1 * k e.2 := by
  set A := d.R0.image (s088pp RF d.σ)
  set B := ((d.Lf \ d.ML) ∪ d.U).image d.own
  set C := d.Mg.image (fun t => d.own (d.rep t))
  have hDp : d.Dp RF = A ∪ B ∪ C ∪ d.Dg := rfl
  have hA : ∀ e ∈ A, e.1 ∈ d.R0 ∧ e.2 ∈ d.R0 := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 he
    have hσ := (hd.cycles x hx).1
    rcases s088pp_mem RF d.σ x with h | h <;> rw [h] <;> exact ⟨by assumption, by assumption⟩
  have hLU : ∀ v ∈ (d.Lf \ d.ML) ∪ d.U, v ∈ d.Lf ∪ d.U ∧ v ∉ d.R0 ∧ v ∉ d.ML := fun v hv => by
    rcases Finset.mem_union.1 hv with h | h
    · exact ⟨Finset.mem_union_left _ (Finset.mem_sdiff.1 h).1,
        hd.lf_R0 (Finset.mem_sdiff.1 h).1, (Finset.mem_sdiff.1 h).2⟩
    · exact ⟨Finset.mem_union_right _ h, hd.u_R0 h,
        fun h' => hd.lf_not_u (hd.ML_lf h') h⟩
  have hB : ∀ e ∈ B, ∃ w ∈ (d.Lf \ d.ML) ∪ d.U, e = d.own w := by
    intro e he
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 he
    exact ⟨w, hw, rfl⟩
  have hdAB : Disjoint A B := Finset.disjoint_left.2 fun e h1 h2 => by
    obtain ⟨w, hw, rfl⟩ := hB e h2
    obtain ⟨-, hR, -⟩ := hLU w hw
    rcases hd.own_mem w (hLU w hw).1 with h | h <;> rw [h] at h1
    · exact hR (hA _ h1).1
    · exact hR (hA _ h1).2
  have hdABC : Disjoint (A ∪ B) C := Finset.disjoint_left.2 fun e h1 h2 => by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 h2
    have hl := (Finset.mem_filter.1 (hd.rep_mem ht)).1
    rcases Finset.mem_union.1 h1 with h1 | h1
    · rcases hd.own_rep ht with h | h <;> rw [h] at h1
      · exact hd.lf_R0 hl (hA _ h1).1
      · exact hd.lf_R0 hl (hA _ h1).2
    · obtain ⟨w, hw, hwe⟩ := hB _ h1
      obtain ⟨hwLU, hwR, hwML⟩ := hLU w hw
      have hrML : d.rep t ∈ d.ML := hd.leaves_ML ht (hd.rep_mem ht)
      have htR := hd.Mg_sub ht
      rcases hd.own_mem w hwLU with e1 | e1 <;> rcases hd.own_rep ht with e2 | e2 <;>
        rw [e1, e2] at hwe <;> simp only [Prod.mk.injEq] at hwe
      · exact hwML (hwe.1 ▸ hrML)
      · exact hwR (hwe.1 ▸ htR)
      · exact hwR (hwe.2 ▸ htR)
      · exact hwML (hwe.2 ▸ hrML)
  have hdD : Disjoint (A ∪ B ∪ C) d.Dg := Finset.disjoint_left.2 fun e h1 h2 => by
    have heG := (Finset.mem_filter.1 h2).1
    obtain ⟨-, -, -, hnR, hnown⟩ := hd.given e heG
    rcases Finset.mem_union.1 h1 with h1 | h1
    · rcases Finset.mem_union.1 h1 with h1 | h1
      · exact hnR (hA e h1)
      · obtain ⟨w, hw, rfl⟩ := hB e h1
        exact hnown w (hLU w hw).1 rfl
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 h1
      exact hnown _ (Finset.mem_union_left _ (Finset.mem_filter.1 (hd.rep_mem ht)).1) rfl
  -- the given pairs: charges and surplus
  have hG : ∑ e ∈ d.Gv, d.chg K1 k e + ∑ e ∈ d.Dg, d.extra K1 k e ≤
      ∑ e ∈ d.Dg, k e.1 * k e.2 := by
    rw [Finset.sum_fiberwise_of_maps_to (g := fun e => (d.rh e.1, d.rh e.2))
      (fun e he => hd.pi_mem he) (fun e => d.chg K1 k e) |>.symm, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun e he => hd.pair_le hk he
  rw [hDp, Finset.sum_union hdD, Finset.sum_union hdABC, Finset.sum_union hdAB,
    Finset.sum_image (fun x hx y hy h => s088_cp_inj RF hd.cycles hx hy h),
    Finset.sum_image (fun x hx y hy h => hd.own_inj hx hy h),
    Finset.sum_image (fun x hx y hy h => hd.own_rep_inj hx hy h)]
  have e1 : ∑ x ∈ d.R0, k (s088pp RF d.σ x).1 * k (s088pp RF d.σ x).2 =
      ∑ x ∈ d.R0, k x * k (d.σ x) := Finset.sum_congr rfl fun x _ => s088pp_mul RF d.σ k x
  have e2 : ∑ w ∈ (d.Lf \ d.ML) ∪ d.U, k (d.own w).1 * k (d.own w).2 =
      ∑ w ∈ (d.Lf \ d.ML) ∪ d.U, k w * k (d.α w) := by
    refine Finset.sum_congr rfl fun w hw => ?_
    rcases hd.own_mem w (hLU w hw).1 with h | h <;> rw [h]
    exact mul_comm _ _
  have e3 : ∑ t ∈ d.Mg, k (d.own (d.rep t)).1 * k (d.own (d.rep t)).2 =
      ∑ t ∈ d.Mg, k (d.rep t) * k t := by
    refine Finset.sum_congr rfl fun t ht => ?_
    rcases hd.own_rep ht with h | h <;> rw [h]
    exact mul_comm _ _
  rw [e1, e2, e3]
  omega

/-- The ends of a given pair are its receiving end and the other end. -/
lemma ends_given {e : V × V} (he : e ∈ d.Gv) :
    (e.1 = d.rcv e ∨ e.1 = s090other e (d.rcv e)) ∧
      (e.2 = d.rcv e ∨ e.2 = s090other e (d.rcv e)) := by
  unfold s090other
  rcases hd.rcv_end e he with h | h
  · rw [h]; simp
  · by_cases h' : e.2 = e.1
    · rw [h, if_pos h']; exact ⟨Or.inl h'.symm, Or.inl rfl⟩
    · rw [h, if_neg h']; exact ⟨Or.inr rfl, Or.inl rfl⟩

/-- The charges, grouped by the receiving end. -/
lemma chg_sum (K1 : ℕ) (k : V → ℕ) :
    ∑ e ∈ d.Gv, d.chg K1 k e =
      ∑ u ∈ d.Pd, d.dcnt u * (K1 * k u) + ∑ l ∈ d.Lf, d.dcnt l * k l := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := d.rcv) (t := d.Lf ∪ d.Pd) (fun e he => by
    rcases hd.rcv_ok e he with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ h.1), Finset.sum_union hd.disj_LP, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.sum_congr rfl fun e he => (by
      rw [S090Data.chg, (Finset.mem_filter.1 he).2, if_pos hu] :
        d.chg K1 k e = K1 * k u), Finset.sum_const, smul_eq_mul]
    rfl
  · refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.sum_congr rfl fun e he => (by
      rw [S090Data.chg, (Finset.mem_filter.1 he).2, if_neg (hd.lf_not_pd hl)] :
        d.chg K1 k e = k l), Finset.sum_const, smul_eq_mul]
    rfl

/-- The surplus, grouped by tied leaves and representatives. -/
lemma extra_sum (K1 : ℕ) (k : V → ℕ) :
    ∑ l ∈ d.Lf \ d.ML, d.mcnt l * (k l - K1) +
      ∑ t ∈ d.Mg, d.J t * (k (d.rep t) - (s090leaves d.Lf d.α t).card * K1) ≤
    ∑ e ∈ d.Dg, d.extra K1 k e := by
  unfold S090Data.extra
  rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_comm (s := d.Dg)]
  refine add_le_add (Finset.sum_le_sum fun l hl => ?_) (Finset.sum_le_sum fun t ht => ?_)
  · rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    refine Nat.mul_le_mul_right _ (Finset.card_le_card fun e he => ?_)
    obtain ⟨heG, hP, ho⟩ := Finset.mem_filter.1 he
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨heG, ?_, ?_⟩, hP, ho⟩
    · have hrNR : d.rcv e ∉ d.NR := fun h => hd.pd_not_ML hP (Finset.mem_sdiff.1 h).1
      have hoNR : s090other e (d.rcv e) ∉ d.NR := fun h =>
        (Finset.mem_sdiff.1 hl).2 (ho ▸ (Finset.mem_sdiff.1 h).1)
      rcases (hd.ends_given heG).1 with h | h <;> rw [h] <;> assumption
    · have hrNR : d.rcv e ∉ d.NR := fun h => hd.pd_not_ML hP (Finset.mem_sdiff.1 h).1
      have hoNR : s090other e (d.rcv e) ∉ d.NR := fun h =>
        (Finset.mem_sdiff.1 hl).2 (ho ▸ (Finset.mem_sdiff.1 h).1)
      rcases (hd.ends_given heG).2 with h | h <;> rw [h] <;> assumption
  · rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    refine Nat.mul_le_mul_right _ (Finset.card_le_card fun e he => ?_)
    obtain ⟨heG, hr⟩ := Finset.mem_filter.1 he
    have hrep : d.rep t ∉ d.NR := hd.reps_not_NR (Finset.mem_image_of_mem _ ht)
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨heG, ?_, ?_⟩, hr⟩
    · rcases hr with h | h
      · rw [h]; exact hrep
      · obtain ⟨-, hpd, -⟩ := hd.given_ML2 heG ht (h ▸ hd.rep_mem ht)
        exact fun h' => hd.pd_not_ML hpd (Finset.mem_sdiff.1 h').1
    · rcases hr with h | h
      · obtain ⟨-, hpd, -⟩ := hd.given_ML1 heG ht (h ▸ hd.rep_mem ht)
        exact fun h' => hd.pd_not_ML hpd (Finset.mem_sdiff.1 h').1
      · rw [h]; exact hrep

/-- **The exponent of `q`**, by points. -/
theorem expo_split {K1 : ℕ} {k : V → ℕ} (hk : d.Sizes RF S K1 k) :
    ∑ x ∈ d.R0, k x * k (d.σ x) + ∑ w ∈ (d.Lf \ d.ML) ∪ d.U, k w * k (d.α w) +
      ∑ t ∈ d.Mg, k (d.rep t) * k t + ∑ u ∈ d.Pd, d.dcnt u * (K1 * k u) +
      ∑ l ∈ d.Lf \ d.ML, d.dcnt l * k l + ∑ l ∈ d.Lf \ d.ML, d.mcnt l * (k l - K1) +
      ∑ t ∈ d.Mg, d.J t * (k (d.rep t) - (s090leaves d.Lf d.α t).card * K1) ≤
    ∑ e ∈ d.Dp RF, k e.1 * k e.2 := by
  have h1 := hd.expo hk
  have h2 := hd.chg_sum K1 k
  have h3 := hd.extra_sum K1 k
  have h4 : ∑ l ∈ d.Lf \ d.ML, d.dcnt l * k l ≤ ∑ l ∈ d.Lf, d.dcnt l * k l :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => Nat.zero_le _)
  omega

end S090Data.ValidE

end expo

end Modal.Random
