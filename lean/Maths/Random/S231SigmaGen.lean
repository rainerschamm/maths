import Maths.Random.S231SigmaPart
import Maths.Random.S238Gen

/-!
# S231σ, part 3: the bulk labels of the book's frames for fixed classes

Source: the monograph, chapter 14, proof of Theorem 14.40(b) (`\stno{231}`), conditions (S5),
(S6). This is the analogue of `Maths/Random/S238Gen.lean` for the book's labels of
`Maths/Random/S231SigmaFrame.lean`.

*Fixed classes* `F : s231sg_Fx n`: sets `D0` (`D \ {d*}`), `E0` (`E⁻`), `Ks` (the `K`-points),
points `o` (`o*`), `d` (`d*`), `rr` (`r`), a fixed pattern `pD` (the arrow to `o`) of the points
of `D0 ∪ E0` and a fixed pattern `pK` (the arrow from `rr`, the arrow to `o`) of the points of
`Ks`. Under fair coins, the label of a point `v` (`s231sg_labF`) is
`((x(rr,v), x(v,o), x(v,d)), (M_D, M_E, M_K))` with `M_D`, `M_E`, `M_K` the classes of `D0`,
`E0`, `Ks` that `v` has no arrow into; `s(t)` (`s231sg_sF`) is the number of points of
`D0 ∪ E0 ∪ Ks` in the classes of the triple `t`. A *bulk label* (`s231sg_admB`) misses neither
both `D`-classes nor both `E`-classes.

For a set `B` of bulk points (outside `D0 ∪ E0 ∪ Ks ∪ {o, d, rr}`), conditioned on having bulk
labels (each with probability `g`), and classes that are non-empty with no bulk triple `t` with
`s₀ < s(t) < s₁` (`s231sg_KGF`):

* `s231sg_N3F`: every point of `B` has a label with `s ≤ s₀`;
* `s231sg_N4F`: for every bulk label `L` with `s(L) ≤ s₀`, every point other than `rr` has an
  arrow to a point of `B` with the label `L`

fail with probability at most `s231sg_eps3 n |B| s₀ s₁ g` (`s231sg_pr_fail3`): a first moment
over `2048` labels with `P(label = L) ≤ 2^{-s(L)}` (`s231sg_pr_lab_le`), and a product over the
bulk with `P(label = L) ≥ 2^{-s(L) - 11}` (`s231sg_pr_lab_ge`: three coins and one witness for
each of the eight classes not missed).
-/

namespace Modal.S231

open Finset Modal.Random Modal.S045 Modal.S230 Modal.S234

local notation "Dep" => Modal.Random.DependsOn

variable {n : ℕ}

/-- Fixed classes. -/
structure s231sg_Fx (n : ℕ) where
  D0 : Finset (Fin n)
  E0 : Finset (Fin n)
  Ks : Finset (Fin n)
  o : Fin n
  d : Fin n
  rr : Fin n
  pD : Fin n → Bool
  pK : Fin n → Bool × Bool

variable (F : s231sg_Fx n)

/-- The label of `v` for the fixed classes `F`. -/
def s231sg_labF (x : s234_St n) (v : Fin n) : s231sg_Lab :=
  ((x (F.rr, v), x (v, F.o), x (v, F.d)),
    (fun i => decide (∀ w ∈ F.D0, F.pD w = i → x (v, w) = false),
      fun i => decide (∀ w ∈ F.E0, F.pD w = i → x (v, w) = false),
      fun p => decide (∀ w ∈ F.Ks, F.pK w = p → x (v, w) = false)))

/-- The points of the classes of `t`. -/
def s231sg_WF (t : s231sg_Tri) : Finset (Fin n) :=
  (F.D0.filter fun w => t.1 (F.pD w) = true) ∪ (F.E0.filter fun w => t.2.1 (F.pD w) = true) ∪
    (F.Ks.filter fun w => t.2.2 (F.pK w) = true)

/-- `s(t)`: the number of points in the classes of `t`. -/
def s231sg_sF (t : s231sg_Tri) : ℕ :=
  (F.D0.filter fun w => t.1 (F.pD w) = true).card +
    (F.E0.filter fun w => t.2.1 (F.pD w) = true).card +
    (F.Ks.filter fun w => t.2.2 (F.pK w) = true).card

/-- A bulk triple: it misses neither both `D`-classes nor both `E`-classes. -/
def s231sg_admB (t : s231sg_Tri) : Prop := (∃ i, t.1 i = false) ∧ ∃ i, t.2.1 i = false

instance : DecidablePred s231sg_admB := fun t => by unfold s231sg_admB; infer_instance

/-- The label of `v` is a bulk label. -/
def s231sg_GdF (v : Fin n) (x : s234_St n) : Prop := s231sg_admB (s231sg_labF F x v).2

/-- N3: every label of a point of `B` has `s ≤ s₀`. -/
def s231sg_N3F (B : Finset (Fin n)) (s0 : ℕ) (x : s234_St n) : Prop :=
  ∀ v ∈ B, s231sg_sF F (s231sg_labF F x v).2 ≤ s0

/-- N4: every point other than `rr` has an arrow into the class of every bulk label with
`s ≤ s₀`. -/
def s231sg_N4F (B : Finset (Fin n)) (s0 : ℕ) (x : s234_St n) : Prop :=
  ∀ L : s231sg_Lab, s231sg_admB L.2 → s231sg_sF F L.2 ≤ s0 →
    ∀ u, u ≠ F.rr → ∃ v ∈ B, s231sg_labF F x v = L ∧ x (u, v) = true

/-- The classes are good for `s₀`, `s₁`. -/
def s231sg_KGF (s0 s1 : ℕ) : Prop :=
  ((∀ i, ∃ w ∈ F.D0, F.pD w = i) ∧ (∀ i, ∃ w ∈ F.E0, F.pD w = i) ∧
    ∀ p, ∃ w ∈ F.Ks, F.pK w = p) ∧
  ∀ t, s231sg_admB t → s231sg_sF F t ≤ s0 ∨ s1 ≤ s231sg_sF F t

/-- The points that carry the classes, and `o`, `d`. -/
def s231sg_PF : Finset (Fin n) := insert F.o (insert F.d (F.D0 ∪ F.E0 ∪ F.Ks))

/-- The fixed classes are well formed, and `B` lies outside them and `rr`. -/
structure s231sg_Ok (B : Finset (Fin n)) : Prop where
  od : F.o ≠ F.d
  oP : F.o ∉ F.D0 ∪ F.E0 ∪ F.Ks
  dP : F.d ∉ F.D0 ∪ F.E0 ∪ F.Ks
  DE : Disjoint F.D0 F.E0
  DK : Disjoint F.D0 F.Ks
  EK : Disjoint F.E0 F.Ks
  BP : Disjoint B (s231sg_PF F)
  Br : F.rr ∉ B

/-- The coins of the label of `v`. -/
def s231sg_RowF (v : Fin n) : Set (Fin n × Fin n) :=
  {c | (c.1 = v ∧ c.2 ∈ s231sg_PF F) ∨ c = (F.rr, v)}

/-- The coins of the label of `v` and the arrow `u → v`. -/
def s231sg_BlkF (u v : Fin n) : Set (Fin n × Fin n) :=
  {c | (c.1 = v ∧ c.2 ∈ s231sg_PF F) ∨ c = (F.rr, v) ∨ c = (u, v)}

variable {F}

lemma s231sg_mem_PF {w : Fin n} :
    w ∈ s231sg_PF F ↔ w = F.o ∨ w = F.d ∨ w ∈ F.D0 ∨ w ∈ F.E0 ∨ w ∈ F.Ks := by
  simp only [s231sg_PF, mem_insert, mem_union]; tauto

lemma s231sg_labF_congr {v : Fin n} {x x' : s234_St n}
    (h : ∀ c ∈ s231sg_RowF F v, x c = x' c) : s231sg_labF F x v = s231sg_labF F x' v := by
  have hP : ∀ w ∈ s231sg_PF F, x (v, w) = x' (v, w) := fun w hw => h (v, w) (Or.inl ⟨rfl, hw⟩)
  have hD : ∀ w ∈ F.D0, x (v, w) = x' (v, w) := fun w hw => hP w (s231sg_mem_PF.2 (by tauto))
  have hE : ∀ w ∈ F.E0, x (v, w) = x' (v, w) := fun w hw => hP w (s231sg_mem_PF.2 (by tauto))
  have hK : ∀ w ∈ F.Ks, x (v, w) = x' (v, w) := fun w hw => hP w (s231sg_mem_PF.2 (by tauto))
  unfold s231sg_labF
  rw [h (F.rr, v) (Or.inr rfl), hP F.o (s231sg_mem_PF.2 (Or.inl rfl)),
    hP F.d (s231sg_mem_PF.2 (Or.inr (Or.inl rfl)))]
  congr 3
  · funext i
    exact decide_eq_decide.2 (forall₂_congr fun w hw => by rw [hD w hw])
  · funext i
    exact decide_eq_decide.2 (forall₂_congr fun w hw => by rw [hE w hw])
  · funext i
    exact decide_eq_decide.2 (forall₂_congr fun w hw => by rw [hK w hw])

lemma s231sg_dep_lab (v : Fin n) (P : s231sg_Lab → Prop) :
    Dep (fun x : s234_St n => P (s231sg_labF F x v)) (s231sg_RowF F v) := fun x x' h => by
  change P _ ↔ P _
  rw [s231sg_labF_congr h]

lemma s231sg_row_sub (u v : Fin n) : s231sg_RowF F v ⊆ s231sg_BlkF F u v := by
  rintro c (h | h)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

section ok

variable {B : Finset (Fin n)} (hok : s231sg_Ok F B)
include hok

lemma s231sg_B_notP {v : Fin n} (hv : v ∈ B) : v ∉ s231sg_PF F :=
  Finset.disjoint_left.1 hok.BP hv

lemma s231sg_B_ne_rr {v : Fin n} (hv : v ∈ B) : v ≠ F.rr := fun h => hok.Br (h ▸ hv)

lemma s231sg_row_disj {v v' : Fin n} (hv : v ∈ B) (hv' : v' ∈ B) (h : v ≠ v') :
    Disjoint (s231sg_RowF F v) (s231sg_RowF F v') := by
  rw [Set.disjoint_left]
  rintro c (⟨h1, -⟩ | h1) (⟨h2, -⟩ | h2)
  · exact h (h1.symm.trans h2)
  · rw [h2] at h1; exact s231sg_B_ne_rr hok hv h1.symm
  · rw [h1] at h2; exact s231sg_B_ne_rr hok hv' h2.symm
  · rw [h1] at h2; exact h (Prod.mk.inj h2).2

lemma s231sg_blk_disj {v v' : Fin n} (hv : v ∈ B) (hv' : v' ∈ B) (h : v ≠ v') (u : Fin n) :
    Disjoint (s231sg_BlkF F u v) (s231sg_BlkF F u v') := by
  rw [Set.disjoint_left]
  rintro c (⟨h1, h1'⟩ | h1 | h1) (⟨h2, h2'⟩ | h2 | h2)
  · exact h (h1.symm.trans h2)
  · rw [h2] at h1; exact s231sg_B_ne_rr hok hv h1.symm
  · rw [h2] at h1'; exact s231sg_B_notP hok hv' h1'
  · rw [h1] at h2; exact s231sg_B_ne_rr hok hv' h2.symm
  · rw [h1] at h2; exact h (Prod.mk.inj h2).2
  · rw [h1] at h2; exact h (Prod.mk.inj h2).2
  · rw [h1] at h2'; exact s231sg_B_notP hok hv h2'
  · rw [h1] at h2; exact h (Prod.mk.inj h2).2
  · rw [h1] at h2; exact h (Prod.mk.inj h2).2

end ok

/-! ## The probability of a label -/

lemma s231sg_WF_card (hDE : Disjoint F.D0 F.E0) (hDK : Disjoint F.D0 F.Ks)
    (hEK : Disjoint F.E0 F.Ks) (t : s231sg_Tri) : (s231sg_WF F t).card = s231sg_sF F t := by
  unfold s231sg_WF s231sg_sF
  rw [card_union_of_disjoint, card_union_of_disjoint]
  · exact disjoint_filter_filter hDE
  · rw [Finset.disjoint_union_left]
    exact ⟨disjoint_filter_filter hDK, disjoint_filter_filter hEK⟩

lemma s231sg_mem_WF {t : s231sg_Tri} {w : Fin n} : w ∈ s231sg_WF F t ↔
    (w ∈ F.D0 ∧ t.1 (F.pD w) = true) ∨ (w ∈ F.E0 ∧ t.2.1 (F.pD w) = true) ∨
      (w ∈ F.Ks ∧ t.2.2 (F.pK w) = true) := by
  simp only [s231sg_WF, mem_union, mem_filter]; tauto

/-- **The upper bound**: `P(label = L) ≤ 2^{-s(L)}`. -/
lemma s231sg_pr_lab_le (hDE : Disjoint F.D0 F.E0) (hDK : Disjoint F.D0 F.Ks)
    (hEK : Disjoint F.E0 F.Ks) (v : Fin n) (L : s231sg_Lab) :
    pr (1 / 2) (fun x : s234_St n => s231sg_labF F x v = L) ≤
      (1 / 2 : ℝ) ^ s231sg_sF F L.2 := by
  classical
  set W := s231sg_WF F L.2 with hW
  have hcard : (W.image fun w => ((v, w) : Fin n × Fin n)).card = s231sg_sF F L.2 := by
    rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), hW,
      s231sg_WF_card hDE hDK hEK]
  have h := pr_allFalse (p := (1 / 2 : ℝ)) (W.image fun w => ((v, w) : Fin n × Fin n))
  rw [hcard, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at h
  rw [← h]
  refine pr_mono (by norm_num) (by norm_num) ?_
  rintro x hl c hc'
  obtain ⟨w, hw, rfl⟩ := mem_image.1 hc'
  rcases s231sg_mem_WF.1 hw with ⟨hwD, hm⟩ | ⟨hwE, hm⟩ | ⟨hwK, hm⟩
  · rw [← hl] at hm
    exact of_decide_eq_true hm w hwD rfl
  · rw [← hl] at hm
    exact of_decide_eq_true hm w hwE rfl
  · rw [← hl] at hm
    exact of_decide_eq_true hm w hwK rfl

/-- **The lower bound**: `P(label = L) ≥ 2^{-s(L) - 11}` when all classes are non-empty. -/
lemma s231sg_pr_lab_ge {B : Finset (Fin n)} (hok : s231sg_Ok F B)
    (hD : ∀ i, ∃ w ∈ F.D0, F.pD w = i) (hE : ∀ i, ∃ w ∈ F.E0, F.pD w = i)
    (hK : ∀ p, ∃ w ∈ F.Ks, F.pK w = p) {v : Fin n} (hv : v ∈ B) (L : s231sg_Lab) :
    (1 / 2 : ℝ) ^ (s231sg_sF F L.2 + 11) ≤
      pr (1 / 2) (fun x : s234_St n => s231sg_labF F x v = L) := by
  classical
  choose rD hrD hrD' using hD
  choose rE hrE hrE' using hE
  choose rK hrK hrK' using hK
  set W := s231sg_WF F L.2 ∪ ((univ.image rD ∪ univ.image rE) ∪ univ.image rK) with hW
  set Kc := insert (F.rr, v) (insert (v, F.o) (insert (v, F.d)
    (W.image fun w => ((v, w) : Fin n × Fin n)))) with hKc
  set ms : Fin n → Bool := fun w => if w ∈ F.D0 then L.2.1 (F.pD w)
    else if w ∈ F.E0 then L.2.2.1 (F.pD w) else L.2.2.2 (F.pK w) with hms
  set cs : Fin n × Fin n → Bool := fun p => if p = (F.rr, v) then L.1.1
    else if p = (v, F.o) then L.1.2.1 else if p = (v, F.d) then L.1.2.2 else !ms p.2 with hcs
  have hvr : v ≠ F.rr := s231sg_B_ne_rr hok hv
  have hcard : Kc.card ≤ s231sg_sF F L.2 + 11 := by
    rw [hKc]
    have a1 : W.card ≤ s231sg_sF F L.2 + 8 := by
      have b1 : W.card ≤ (s231sg_WF F L.2).card +
          ((univ.image rD ∪ univ.image rE) ∪ univ.image rK).card := by
        rw [hW]; exact card_union_le _ _
      have b2 := card_union_le (univ.image rD ∪ univ.image rE) (univ.image rK)
      have b3 := card_union_le (univ.image rD) (univ.image rE)
      have c1 : (univ.image rD).card ≤ 2 := card_image_le.trans (by simp)
      have c2 : (univ.image rE).card ≤ 2 := card_image_le.trans (by simp)
      have c3 : (univ.image rK).card ≤ 4 := card_image_le.trans (by simp)
      rw [s231sg_WF_card hok.DE hok.DK hok.EK] at b1
      omega
    have a2 : (W.image fun w => ((v, w) : Fin n × Fin n)).card ≤ W.card := card_image_le
    have a3 := card_insert_le (v, F.d) (W.image fun w => ((v, w) : Fin n × Fin n))
    have a4 := card_insert_le (v, F.o) (insert (v, F.d) (W.image fun w => ((v, w) : Fin n × Fin n)))
    have a5 := card_insert_le (F.rr, v) (insert (v, F.o) (insert (v, F.d)
      (W.image fun w => ((v, w) : Fin n × Fin n))))
    omega
  have hpr := pr_allEq (p := (1 / 2 : ℝ)) Kc cs
  have hprod : ∏ i ∈ Kc, af (1 / 2) (cs i) = (1 / 2 : ℝ) ^ Kc.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun i _ => by unfold af; split_ifs <;> norm_num
  calc (1 / 2 : ℝ) ^ (s231sg_sF F L.2 + 11) ≤ (1 / 2 : ℝ) ^ Kc.card :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hcard
    _ = pr (1 / 2) (fun x : s234_St n => ∀ i ∈ Kc, x i = cs i) := by rw [hpr, hprod]
    _ ≤ _ := pr_mono (by norm_num) (by norm_num) fun x hx => ?_
  -- the values on the coins
  have hPw : ∀ w ∈ F.D0 ∪ F.E0 ∪ F.Ks, w ≠ F.o ∧ w ≠ F.d := fun w hw =>
    ⟨fun h => hok.oP (h ▸ hw), fun h => hok.dP (h ▸ hw)⟩
  have hW' : ∀ w ∈ W, x (v, w) = !ms w := by
    intro w hwW
    have hwP : w ∈ F.D0 ∪ F.E0 ∪ F.Ks := by
      rcases mem_union.1 hwW with h | h
      · rcases s231sg_mem_WF.1 h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
      · simp only [mem_union, mem_image, mem_univ, true_and] at h
        rcases h with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
        · simp [hrD i]
        · simp [hrE i]
        · simp [hrK i]
    have e := hx (v, w) (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
      (mem_image_of_mem _ hwW))))
    rw [e]
    have h1 : ((v, w) : Fin n × Fin n) ≠ (F.rr, v) := fun h => hvr (Prod.mk.inj h).1
    have h2 : ((v, w) : Fin n × Fin n) ≠ (v, F.o) := fun h => (hPw w hwP).1 (Prod.mk.inj h).2
    have h3 : ((v, w) : Fin n × Fin n) ≠ (v, F.d) := fun h => (hPw w hwP).2 (Prod.mk.inj h).2
    simp only [hcs, h1, h2, h3, ite_false]
  have hWD : ∀ w ∈ F.D0, ms w = L.2.1 (F.pD w) := fun w hw => by simp [hms, hw]
  have hWE : ∀ w ∈ F.E0, ms w = L.2.2.1 (F.pD w) := fun w hw => by
    have : w ∉ F.D0 := fun h => Finset.disjoint_left.1 hok.DE h hw
    simp [hms, hw, this]
  have hWK : ∀ w ∈ F.Ks, ms w = L.2.2.2 (F.pK w) := fun w hw => by
    have h1 : w ∉ F.D0 := fun h => Finset.disjoint_left.1 hok.DK h hw
    have h2 : w ∉ F.E0 := fun h => Finset.disjoint_left.1 hok.EK h hw
    simp [hms, h1, h2]
  have hrrv : x (F.rr, v) = L.1.1 := by
    rw [hx _ (mem_insert_self _ _)]; simp [hcs]
  have hvo : x (v, F.o) = L.1.2.1 := by
    rw [hx _ (mem_insert_of_mem (mem_insert_self _ _))]
    have : ((v, F.o) : Fin n × Fin n) ≠ (F.rr, v) := fun h => hvr (Prod.mk.inj h).1
    simp [hcs, this]
  have hvd : x (v, F.d) = L.1.2.2 := by
    rw [hx _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))]
    have h1 : ((v, F.d) : Fin n × Fin n) ≠ (F.rr, v) := fun h => hvr (Prod.mk.inj h).1
    have h2 : ((v, F.d) : Fin n × Fin n) ≠ (v, F.o) := fun h => hok.od (Prod.mk.inj h).2.symm
    simp [hcs, h1, h2]
  have hWin : ∀ w, (w ∈ F.D0 ∧ L.2.1 (F.pD w) = true) ∨ (w ∈ F.E0 ∧ L.2.2.1 (F.pD w) = true) ∨
      (w ∈ F.Ks ∧ L.2.2.2 (F.pK w) = true) → w ∈ W := fun w h =>
    mem_union_left _ (s231sg_mem_WF.2 h)
  obtain ⟨⟨c, α, β⟩, MD, ME, MK⟩ := L
  unfold s231sg_labF
  simp only at hrrv hvo hvd hWD hWE hWK hWin
  rw [hrrv, hvo, hvd]
  congr 3
  · funext i
    cases hi : MD i with
    | true =>
      refine decide_eq_true fun w hw hp => ?_
      rw [hW' w (hWin w (Or.inl ⟨hw, by rw [hp, hi]⟩)), hWD w hw, hp, hi]; rfl
    | false =>
      refine decide_eq_false fun h => ?_
      have := h (rD i) (hrD i) (hrD' i)
      rw [hW' _ (mem_union_right _ (mem_union_left _ (mem_union_left _
        (mem_image_of_mem _ (mem_univ _))))), hWD _ (hrD i), hrD' i, hi] at this
      exact Bool.noConfusion this
  · funext i
    cases hi : ME i with
    | true =>
      refine decide_eq_true fun w hw hp => ?_
      rw [hW' w (hWin w (Or.inr (Or.inl ⟨hw, by rw [hp, hi]⟩))), hWE w hw, hp, hi]; rfl
    | false =>
      refine decide_eq_false fun h => ?_
      have := h (rE i) (hrE i) (hrE' i)
      rw [hW' _ (mem_union_right _ (mem_union_left _ (mem_union_right _
        (mem_image_of_mem _ (mem_univ _))))), hWE _ (hrE i), hrE' i, hi] at this
      exact Bool.noConfusion this
  · funext p
    cases hi : MK p with
    | true =>
      refine decide_eq_true fun w hw hp => ?_
      rw [hW' w (hWin w (Or.inr (Or.inr ⟨hw, by rw [hp, hi]⟩))), hWK w hw, hp, hi]; rfl
    | false =>
      refine decide_eq_false fun h => ?_
      have := h (rK p) (hrK p) (hrK' p)
      rw [hW' _ (mem_union_right _ (mem_union_right _ (mem_image_of_mem _ (mem_univ _)))),
        hWK _ (hrK p), hrK' p, hi] at this
      exact Bool.noConfusion this

/-! ## Products over the bulk -/

section bulk

variable {B : Finset (Fin n)} (hok : s231sg_Ok F B)
include hok

/-- **A class with large `s` is empty**: first moment. -/
lemma s231sg_pr_small {g : ℝ} (hg : ∀ v ∈ B, pr (1 / 2) (s231sg_GdF F v) = g) (hg0 : 0 ≤ g)
    (L : s231sg_Lab) :
    pr (1 / 2) (fun x : s234_St n => (∀ v ∈ B, s231sg_GdF F v x) ∧
      ∃ v ∈ B, s231sg_labF F x v = L) ≤
      B.card * ((1 / 2 : ℝ) ^ s231sg_sF F L.2 * g ^ (B.card - 1)) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hsplit : ∀ x : s234_St n, ((∀ v ∈ B, s231sg_GdF F v x) ∧
      ∃ v ∈ B, s231sg_labF F x v = L) →
      ∃ v ∈ B, s231sg_labF F x v = L ∧ ∀ v' ∈ B.erase v, s231sg_GdF F v' x := by
    rintro x ⟨hG, v, hv, hl⟩
    exact ⟨v, hv, hl, fun v' hv' => hG v' (mem_of_mem_erase hv')⟩
  refine (pr_mono hp hp1 hsplit).trans ((pr_exists_le hp hp1 _ _).trans ?_)
  have hone : ∀ v ∈ B,
      pr (1 / 2) (fun x : s234_St n => s231sg_labF F x v = L ∧
        ∀ v' ∈ B.erase v, s231sg_GdF F v' x) ≤
      (1 / 2 : ℝ) ^ s231sg_sF F L.2 * g ^ (B.card - 1) := by
    intro v hv
    have hdepv : ∀ v' ∈ B.erase v, Dep (s231sg_GdF F v') (s231sg_RowF F v') :=
      fun v' _ => s231sg_dep_lab v' (fun l => s231sg_admB l.2)
    rw [pr_and (s231sg_dep_lab v (fun l => l = L))
      (DependsOn.forall_finset _ _ (fun v' => s231sg_RowF F v') hdepv)
      (Set.disjoint_iUnion₂_right.2 fun v' hv' => s231sg_row_disj hok hv
        (mem_of_mem_erase hv') (ne_of_mem_erase hv').symm),
      pr_forall_finset _ _ (fun v' => s231sg_RowF F v') hdepv
        (fun a ha b hb hab => s231sg_row_disj hok (mem_of_mem_erase ha) (mem_of_mem_erase hb)
          hab),
      Finset.prod_congr rfl fun v' hv' => hg v' (mem_of_mem_erase hv'), Finset.prod_const,
      card_erase_of_mem hv]
    exact mul_le_mul_of_nonneg_right (s231sg_pr_lab_le hok.DE hok.DK hok.EK v L)
      (pow_nonneg hg0 _)
  refine (Finset.sum_le_sum hone).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul]

/-- **A class with small `s` is hit by `u ≠ rr`**: a product over the bulk. -/
lemma s231sg_pr_large (hD : ∀ i, ∃ w ∈ F.D0, F.pD w = i) (hE : ∀ i, ∃ w ∈ F.E0, F.pD w = i)
    (hK : ∀ p, ∃ w ∈ F.Ks, F.pK w = p) {g : ℝ}
    (hg : ∀ v ∈ B, pr (1 / 2) (s231sg_GdF F v) = g) (L : s231sg_Lab) (hL : s231sg_admB L.2)
    {s0 : ℕ} (hs : s231sg_sF F L.2 ≤ s0) {u : Fin n} (hu : u ≠ F.rr) :
    pr (1 / 2) (fun x : s234_St n => ∀ v ∈ B,
      s231sg_GdF F v x ∧ ¬ (s231sg_labF F x v = L ∧ x (u, v) = true)) ≤
      (g - (1 / 2 : ℝ) ^ (s0 + 12)) ^ B.card := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hdep : ∀ v ∈ B, Dep (fun x : s234_St n =>
      s231sg_GdF F v x ∧ ¬ (s231sg_labF F x v = L ∧ x (u, v) = true)) (s231sg_BlkF F u v) := by
    intro v _ x x' h
    have hr : ∀ c ∈ s231sg_RowF F v, x c = x' c := fun c hc => h c (s231sg_row_sub u v hc)
    change (s231sg_admB _ ∧ ¬ (_ ∧ _)) ↔ (s231sg_admB _ ∧ ¬ (_ ∧ _))
    rw [s231sg_labF_congr hr, h (u, v) (Or.inr (Or.inr rfl))]
  rw [pr_forall_finset _ _ (fun v => s231sg_BlkF F u v) hdep
    (fun a ha b hb hab => s231sg_blk_disj hok ha hb hab u), ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun v _ => s230_pr_nonneg _) (fun v hv => ?_)
  have hvP : v ∉ s231sg_PF F := s231sg_B_notP hok hv
  have hA : pr (1 / 2) (fun x : s234_St n => s231sg_labF F x v = L ∧ x (u, v) = true) =
      pr (1 / 2) (fun x : s234_St n => s231sg_labF F x v = L) * (1 / 2) := by
    rw [pr_and (s231sg_dep_lab v (fun l => l = L)) (s230_dep_eq ((u, v) : Fin n × Fin n) true),
      s230_pr_eq]
    rw [Set.disjoint_singleton_right]
    rintro (⟨-, h2⟩ | h2)
    · exact hvP h2
    · exact hu (Prod.mk.inj h2).1
  have hsum := s230_pr_or_disj (A := fun x : s234_St n =>
      s231sg_labF F x v = L ∧ x (u, v) = true)
    (B := fun x : s234_St n =>
      s231sg_GdF F v x ∧ ¬ (s231sg_labF F x v = L ∧ x (u, v) = true))
    (fun x ⟨h1, ⟨_, h3⟩⟩ => h3 h1)
  rw [pr_congr (fun x : s234_St n => (by
    constructor
    · rintro (⟨h1, -⟩ | ⟨h1, -⟩)
      · unfold s231sg_GdF; rw [h1]; exact hL
      · exact h1
    · intro h
      by_cases h2 : s231sg_labF F x v = L ∧ x (u, v) = true
      · exact Or.inl h2
      · exact Or.inr ⟨h, h2⟩ :
    ((s231sg_labF F x v = L ∧ x (u, v) = true) ∨
      (s231sg_GdF F v x ∧ ¬ (s231sg_labF F x v = L ∧ x (u, v) = true))) ↔
      s231sg_GdF F v x)), hg v hv, hA] at hsum
  have hge := s231sg_pr_lab_ge hok hD hE hK hv L
  have hpow : (1 / 2 : ℝ) ^ (s0 + 11) ≤ (1 / 2 : ℝ) ^ (s231sg_sF F L.2 + 11) :=
    pow_le_pow_of_le_one hp hp1 (by omega)
  have e : (1 / 2 : ℝ) ^ (s0 + 12) = (1 / 2 : ℝ) ^ (s0 + 11) * (1 / 2) := by
    rw [← pow_succ]
  rw [e]
  linarith

end bulk

/-- The bound of `s231sg_pr_fail3`, for a bulk of `b` points. -/
noncomputable def s231sg_eps3 (n b s0 s1 : ℕ) (g : ℝ) : ℝ :=
  2048 * (b * ((1 / 2 : ℝ) ^ s1 * g ^ (b - 1)) + n * (g - (1 / 2 : ℝ) ^ (s0 + 12)) ^ b)

lemma s231sg_eps3_nonneg {g : ℝ} (hg : 1 / 2 ≤ g) (n b s0 s1 : ℕ) :
    0 ≤ s231sg_eps3 n b s0 s1 g := by
  unfold s231sg_eps3
  have h2 : (1 / 2 : ℝ) ^ (s0 + 12) ≤ (1 / 2) ^ 1 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  rw [pow_one] at h2
  have h3 : 0 ≤ g - (1 / 2 : ℝ) ^ (s0 + 12) := by linarith
  have h4 : 0 ≤ g := by linarith
  positivity

lemma s231sg_card_lab : (univ : Finset s231sg_Lab).card = 2048 := by
  rw [Finset.card_univ]
  simp [Fintype.card_prod, Fintype.card_bool]

/-- **For good classes**, the conditions N3 and N4 fail with small probability. -/
theorem s231sg_pr_fail3 {B : Finset (Fin n)} (hok : s231sg_Ok F B) {g : ℝ}
    (hg : ∀ v ∈ B, pr (1 / 2) (s231sg_GdF F v) = g) (hg1 : 1 / 2 ≤ g) {s0 s1 : ℕ}
    (hKG : s231sg_KGF F s0 s1) :
    pr (1 / 2) (fun x : s234_St n => (∀ v ∈ B, s231sg_GdF F v x) ∧
      ¬ (s231sg_N3F F B s0 x ∧ s231sg_N4F F B s0 x)) ≤ s231sg_eps3 n B.card s0 s1 g := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  obtain ⟨⟨hD, hE, hK⟩, hW⟩ := hKG
  have hg0 : 0 ≤ g := by linarith
  have hsplit : ∀ x : s234_St n, ((∀ v ∈ B, s231sg_GdF F v x) ∧
      ¬ (s231sg_N3F F B s0 x ∧ s231sg_N4F F B s0 x)) →
      ∃ L ∈ (univ : Finset s231sg_Lab),
        (s1 ≤ s231sg_sF F L.2 ∧
          ((∀ v ∈ B, s231sg_GdF F v x) ∧ ∃ v ∈ B, s231sg_labF F x v = L)) ∨
        ((s231sg_admB L.2 ∧ s231sg_sF F L.2 ≤ s0) ∧
          ∃ u ∈ (univ : Finset (Fin n)).erase F.rr, ∀ v ∈ B,
            s231sg_GdF F v x ∧ ¬ (s231sg_labF F x v = L ∧ x (u, v) = true)) := by
    rintro x ⟨hG, hno⟩
    by_cases h3 : s231sg_N3F F B s0 x
    · have h4 : ¬ s231sg_N4F F B s0 x := fun h4 => hno ⟨h3, h4⟩
      unfold s231sg_N4F at h4
      push Not at h4
      obtain ⟨L, hL, hs, u, hu, hmiss⟩ := h4
      refine ⟨L, mem_univ _, Or.inr ⟨⟨hL, hs⟩, u, mem_erase.2 ⟨hu, mem_univ _⟩,
        fun v hv => ⟨hG v hv, fun h => ?_⟩⟩⟩
      exact absurd h.2 (by simpa using hmiss v hv h.1)
    · unfold s231sg_N3F at h3
      push Not at h3
      obtain ⟨v, hv, hvS⟩ := h3
      refine ⟨_, mem_univ _, Or.inl ⟨?_, hG, v, hv, rfl⟩⟩
      rcases hW _ (hG v hv) with h | h
      · omega
      · exact h
  refine (pr_mono hp hp1 hsplit).trans ((pr_exists_le hp hp1 _ _).trans ?_)
  have hb0' : 0 ≤ g - (1 / 2 : ℝ) ^ (s0 + 12) := by
    have h2 : (1 / 2 : ℝ) ^ (s0 + 12) ≤ (1 / 2) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    rw [pow_one] at h2
    linarith
  have hone : ∀ L ∈ (univ : Finset s231sg_Lab), pr (1 / 2) (fun x : s234_St n =>
        (s1 ≤ s231sg_sF F L.2 ∧
          ((∀ v ∈ B, s231sg_GdF F v x) ∧ ∃ v ∈ B, s231sg_labF F x v = L)) ∨
        ((s231sg_admB L.2 ∧ s231sg_sF F L.2 ≤ s0) ∧
          ∃ u ∈ (univ : Finset (Fin n)).erase F.rr, ∀ v ∈ B,
            s231sg_GdF F v x ∧ ¬ (s231sg_labF F x v = L ∧ x (u, v) = true))) ≤
      B.card * ((1 / 2 : ℝ) ^ s1 * g ^ (B.card - 1)) +
        n * (g - (1 / 2 : ℝ) ^ (s0 + 12)) ^ B.card := by
    intro L _
    refine (pr_or_le hp hp1 _ _).trans (add_le_add ?_ ?_)
    · by_cases hcond : s1 ≤ s231sg_sF F L.2
      · refine (pr_mono hp hp1 fun x hx => hx.2).trans ((s231sg_pr_small hok hg hg0 L).trans ?_)
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hg0 _))
          (Nat.cast_nonneg _)
        exact pow_le_pow_of_le_one hp hp1 hcond
      · rw [pr_congr (fun x : s234_St n => iff_false_intro (fun h => hcond h.1)), pr_false]
        positivity
    · by_cases hcond : s231sg_admB L.2 ∧ s231sg_sF F L.2 ≤ s0
      · refine (pr_mono hp hp1 fun x hx => hx.2).trans ((pr_exists_le hp hp1 _ _).trans ?_)
        refine (Finset.sum_le_sum fun u hu => s231sg_pr_large hok hD hE hK hg L hcond.1
          hcond.2 (ne_of_mem_erase hu)).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hb0' _)
        have : ((univ : Finset (Fin n)).erase F.rr).card ≤ n := by
          rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega
        exact_mod_cast this
      · rw [pr_congr (fun x : s234_St n => iff_false_intro (fun h => hcond h.1)), pr_false]
        positivity
  refine (Finset.sum_le_sum hone).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, s231sg_card_lab]
  unfold s231sg_eps3
  push_cast; ring

end Modal.S231
