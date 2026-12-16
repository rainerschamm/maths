import Maths.Random.S076Sum
import Maths.Random.S068Prob
import Maths.Random.S066Base

/-!
# S76 (monograph chapter 4, `thm:two-clusters`), part 2: partitions and the union bound

Source: `thesis/statements/076-class-feeding-two-clusters.md` and the monograph, chapter 4,
Theorem `thm:two-clusters`. `p = 1/2`.

`ℱ` has distinct points `s, c, a, b` with `N_s = {s, c}`, `N_c = ∅`, `N_a = N_b = {c}`
(`S076Hyp`; `N_v` is the set of points without an arrow to `v`; no central point is needed).
In an `ℱ`-partition, with `S, C, P_a, P_b` the fibres of `s, c, a, b` and `B` the points outside
`S ∪ C` that receive no arrow from `C` (`s076B`): `S` is independent with `Z(S) \ S = C`, every
point sends an arrow into `C`, and `P_a, P_b ⊆ B` are disjoint, non-empty, and receive an arrow
from every point outside `C` (`s076Ev`; the book's (n1)–(n3), Lemma 38 read off the fibres).

For given `S, C, B` the four requirements concern disjoint sets of arrows (into `S`; into `C`;
from `C` to the points outside `S ∪ C`; from outside `C` into `B`), so the probability is a
product (`s076_pr_ev`); the last factor is at most `min(1, 4^b e^{-2(n-c) 2^{-b/2}})` and `0` for
`b ≤ 1`. Summing over the triples gives `Pr(𝒢_n ↠ ℱ) ≤ s076E n` (`s076_prob_le`). This is a
union bound over the triples `(S, C, B)`, i.e. over the sets `S` (as `C` and `B` are determined by
`S`), as the book requires: the expected number of partitions would grow.

Verified 15 December 2026 (AI session), not reviewed by a person.
-/

namespace Modal.Random

open Finset Real

/-- The hypotheses of Theorem 76. -/
structure S076Hyp {X : Type*} (RF : X → X → Prop) (s c a b : X) : Prop where
  hsc : s ≠ c
  hsa : s ≠ a
  hsb : s ≠ b
  hca : c ≠ a
  hcb : c ≠ b
  hab : a ≠ b
  hNs : ∀ u, ¬ RF u s ↔ u = s ∨ u = c
  hNc : ∀ u, RF u c
  hNa : ∀ u, ¬ RF u a ↔ u = c
  hNb : ∀ u, ¬ RF u b ↔ u = c

variable {n : ℕ}

/-- The set `B`: the points outside `S ∪ C` that receive no arrow from `C`. -/
def s076B (x : Fin n × Fin n → Bool) (S C : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun w => w ∉ S ∧ w ∉ C ∧ ∀ u ∈ C, x (u, w) = false

/-- The requirement on `B`, column by column. -/
def s076E3 (S C B : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  ∀ w ∈ (S ∪ C)ᶜ, (w ∈ B ↔ ∀ u ∈ C, x (u, w) = false)

/-- The requirement (n3). -/
def s076E4 (C B : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  ∃ P ∈ B.powerset ×ˢ B.powerset, Disjoint P.1 P.2 ∧ P.1.Nonempty ∧ P.2.Nonempty ∧
    ∀ u, u ∉ C → ¬ s200N u P.1 x ∧ ¬ s200N u P.2 x

/-- The event for a triple `(S, C, B)`. -/
def s076Ev (T : Finset (Fin n) × Finset (Fin n) × Finset (Fin n))
    (x : Fin n × Fin n → Bool) : Prop :=
  Disjoint T.2.1 T.1 ∧ Disjoint T.2.2 (T.1 ∪ T.2.1) ∧ 1 ≤ T.1.card ∧ 1 ≤ T.2.1.card ∧
    (s055Ind T.1 x ∧ s055cls x T.1 = T.2.1) ∧ (∀ u, ¬ s200N u T.2.1 x) ∧
    s076E3 T.1 T.2.1 T.2.2 x ∧ s076E4 T.2.1 T.2.2 x

section Structure

variable {X : Type*} {RF : X → X → Prop} {s c a b : X}

open Classical in
/-- **The structure of a partition** (the book's (n1)–(n3)). -/
theorem s076_structure (H : S076Hyp RF s c a b) {E : Config n} {f : Fin n → X}
    (hsurj : Function.Surjective f) (hf : IsPMorphism (rel E) RF f) :
    s076Ev ((univ.filter fun u => f u = s), (univ.filter fun u => f u = c),
      s076B (fun i => E i.1 i.2) (univ.filter fun u => f u = s)
        (univ.filter fun u => f u = c)) (fun i => E i.1 i.2) := by
  set y : Fin n × Fin n → Bool := fun i => E i.1 i.2 with hy
  have hno : ∀ u v, ¬ RF (f u) (f v) → y (u, v) = false := fun u v h => by
    by_contra h'
    exact h (hf.forth u v (by simpa [rel, hy] using h'))
  have hyes : ∀ u w, RF (f u) w → ∃ v, f v = w ∧ y (u, v) = true := fun u w h => by
    obtain ⟨v, huv, hv⟩ := hf.back u w h
    exact ⟨v, hv, huv⟩
  set S := univ.filter fun u => f u = s
  set C := univ.filter fun u => f u = c
  set Pa := univ.filter fun u => f u = a
  set Pb := univ.filter fun u => f u = b
  have mS : ∀ u, u ∈ S ↔ f u = s := fun u => by simp [S]
  have mC : ∀ u, u ∈ C ↔ f u = c := fun u => by simp [C]
  have mA : ∀ u, u ∈ Pa ↔ f u = a := fun u => by simp [Pa]
  have mB : ∀ u, u ∈ Pb ↔ f u = b := fun u => by simp [Pb]
  have hN : ∀ u (w : X) (A : Finset (Fin n)), (∀ v, v ∈ A ↔ f v = w) →
      (s200N u A y ↔ ¬ RF (f u) w) := by
    intro u w A hA
    constructor
    · intro h hR
      obtain ⟨v, hv, hx⟩ := hyes u w hR
      rw [h v ((hA v).2 hv)] at hx
      exact Bool.false_ne_true hx
    · intro hR v hv
      exact hno u v (by rw [(hA v).1 hv]; exact hR)
  have hpos : ∀ w, 1 ≤ (univ.filter fun u => f u = w).card := fun w => by
    obtain ⟨u, hu⟩ := hsurj w
    exact card_pos.2 ⟨u, by simp [hu]⟩
  have hdisj : ∀ w w' : X, w ≠ w' →
      Disjoint (univ.filter fun u => f u = w) (univ.filter fun u => f u = w') := fun w w' h =>
    disjoint_filter.2 fun u _ h1 h2 => h (h1.symm.trans h2)
  have mBB : ∀ w, w ∈ s076B y S C ↔ w ∉ S ∧ w ∉ C ∧ ∀ u ∈ C, y (u, w) = false := fun w => by
    simp [s076B]
  refine ⟨hdisj _ _ H.hsc.symm, ?_, hpos s, hpos c, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [disjoint_union_right]
    exact ⟨disjoint_left.2 fun w h1 h2 => ((mBB w).1 h1).1 h2,
      disjoint_left.2 fun w h1 h2 => ((mBB w).1 h1).2.1 h2⟩
  · intro u hu v hv
    exact hno u v (by rw [(mS u).1 hu, (mS v).1 hv]; exact (H.hNs s).2 (Or.inl rfl))
  · ext u
    rw [s055_mem_cls, s055_mem_Z]
    constructor
    · rintro ⟨h1, h2⟩
      have : ¬ RF (f u) s := (hN u s S mS).1 h1
      rcases (H.hNs (f u)).1 this with h | h
      · exact absurd ((mS u).2 h) h2
      · exact (mC u).2 h
    · intro h
      have hfu := (mC u).1 h
      refine ⟨(hN u s S mS).2 (by rw [hfu]; exact (H.hNs c).2 (Or.inr rfl)), fun h' => ?_⟩
      exact H.hsc (((mS u).1 h').symm.trans hfu)
  · intro u h
    exact (hN u c C mC).1 h (H.hNc (f u))
  · intro w hw
    rw [mem_compl, mem_union, not_or] at hw
    rw [mBB]
    exact ⟨fun h => h.2.2, fun h => ⟨hw.1, hw.2, h⟩⟩
  · refine ⟨(Pa, Pb), ?_, hdisj _ _ H.hab, ?_, ?_, fun u hu => ?_⟩
    · have hsub : ∀ w (P : Finset (Fin n)), (∀ v, v ∈ P ↔ f v = w) → w ≠ s → w ≠ c →
          (¬ RF c w) → P ⊆ s076B y S C := by
        intro w P hP hws hwc hcw v hv
        have hfv := (hP v).1 hv
        rw [mBB]
        refine ⟨fun h => hws (hfv.symm.trans ((mS v).1 h)),
          fun h => hwc (hfv.symm.trans ((mC v).1 h)), fun u hu => ?_⟩
        exact hno u v (by rw [(mC u).1 hu, hfv]; exact hcw)
      rw [mem_product, mem_powerset, mem_powerset]
      exact ⟨hsub a Pa mA H.hsa.symm H.hca.symm ((H.hNa c).2 rfl),
        hsub b Pb mB H.hsb.symm H.hcb.symm ((H.hNb c).2 rfl)⟩
    · obtain ⟨v, hv⟩ := hsurj a; exact ⟨v, (mA v).2 hv⟩
    · obtain ⟨v, hv⟩ := hsurj b; exact ⟨v, (mB v).2 hv⟩
    · have hfu : f u ≠ c := fun h => hu ((mC u).2 h)
      refine ⟨fun h => hfu ((H.hNa (f u)).1 ((hN u a Pa mA).1 h)),
        fun h => hfu ((H.hNb (f u)).1 ((hN u b Pb mB).1 h))⟩

end Structure

/-! ## The probability for one triple -/

section Prob

lemma s076_dep_A1 (S C : Finset (Fin n)) :
    DependsOn (fun x : Fin n × Fin n → Bool => s055Ind S x ∧ s055cls x S = C)
      {i | i.2 ∈ S} := by
  intro x y h
  have hZ : s055cls x S = s055cls y S := by
    ext u; simp only [s055_mem_cls, s055_mem_Z]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨fun v hv => (h (u, v) hv) ▸ h1 v hv, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨fun v hv => (h (u, v) hv).symm ▸ h1 v hv, h2⟩
  have hI : s055Ind S x ↔ s055Ind S y := by
    unfold s055Ind
    constructor
    · intro h1 u hu v hv; rw [← h (u, v) hv]; exact h1 u hu v hv
    · intro h1 u hu v hv; rw [h (u, v) hv]; exact h1 u hu v hv
  change (s055Ind S x ∧ s055cls x S = C) ↔ (s055Ind S y ∧ s055cls y S = C)
  rw [hI, hZ]

lemma s076_dep_A2 (C : Finset (Fin n)) :
    DependsOn (fun x : Fin n × Fin n → Bool => ∀ u, ¬ s200N u C x) {i | i.2 ∈ C} := by
  intro x y h
  refine forall_congr' fun u => not_congr ?_
  unfold s200N
  exact forall₂_congr fun v hv => by rw [h (u, v) hv]

lemma s076_dep_A3 (S C B : Finset (Fin n)) :
    DependsOn (s076E3 S C B) {i | i.1 ∈ C ∧ i.2 ∉ S ∪ C} := by
  intro x y h
  unfold s076E3
  refine forall₂_congr fun w hw => iff_congr Iff.rfl (forall₂_congr fun u hu => ?_)
  rw [h (u, w) ⟨hu, by simpa using hw⟩]

lemma s076_dep_A4 (C B : Finset (Fin n)) :
    DependsOn (s076E4 C B) {i | i.1 ∉ C ∧ i.2 ∈ B} := by
  intro x y h
  unfold s076E4
  have key : ∀ P ∈ B.powerset ×ˢ B.powerset, ∀ u, u ∉ C →
      ((¬ s200N u P.1 x ∧ ¬ s200N u P.2 x) ↔ (¬ s200N u P.1 y ∧ ¬ s200N u P.2 y)) := by
    intro P hP u hu
    rw [mem_product, mem_powerset, mem_powerset] at hP
    unfold s200N
    refine and_congr (not_congr (forall₂_congr fun v hv => ?_))
      (not_congr (forall₂_congr fun v hv => ?_))
    · rw [h (u, v) ⟨hu, hP.1 hv⟩]
    · rw [h (u, v) ⟨hu, hP.2 hv⟩]
  constructor
  · rintro ⟨P, hP, h1, h2, h3, h4⟩
    exact ⟨P, hP, h1, h2, h3, fun u hu => (key P hP u hu).1 (h4 u hu)⟩
  · rintro ⟨P, hP, h1, h2, h3, h4⟩
    exact ⟨P, hP, h1, h2, h3, fun u hu => (key P hP u hu).2 (h4 u hu)⟩

lemma s076_pr_A2 (C : Finset (Fin n)) :
    pr (1 / 2 : ℝ) (fun x : Fin n × Fin n → Bool => ∀ u, ¬ s200N u C x) =
      (1 - (1 / 2 : ℝ) ^ C.card) ^ n := by
  rw [s066_rows (fun u x => ¬ s200N u C x) fun u => (s200_dep_N u C).not]
  have : ∀ u : Fin n, pr (1 / 2 : ℝ) (fun x => ¬ s200N u C x) = 1 - (1 / 2 : ℝ) ^ C.card := by
    intro u
    have h := pr_add_not (p := (1 / 2 : ℝ)) (s200N u C)
    rw [s200_pr_N] at h
    norm_num at h ⊢; linarith
  simp only [this, prod_const, card_univ, Fintype.card_fin]

lemma s076_pr_A3 {S C B : Finset (Fin n)} (hCS : Disjoint C S) (hB : Disjoint B (S ∪ C)) :
    pr (1 / 2 : ℝ) (s076E3 S C B) =
      ((1 / 2 : ℝ) ^ C.card) ^ B.card *
        (1 - (1 / 2 : ℝ) ^ C.card) ^ (n - S.card - C.card - B.card) := by
  classical
  unfold s076E3
  rw [pr_forall_finset (S ∪ C)ᶜ (fun w x => w ∈ B ↔ ∀ u ∈ C, x (u, w) = false)
    (fun w => {i | i.2 = w ∧ i.1 ∈ C})
    (fun w _ x y h => iff_congr Iff.rfl (forall₂_congr fun u hu => by rw [h (u, w) ⟨rfl, hu⟩]))
    (fun w _ w' _ hww' => Set.disjoint_left.2 fun i h1 h2 => hww' (h1.1.symm.trans h2.1))]
  have hcol : ∀ w, pr (1 / 2 : ℝ) (fun x : Fin n × Fin n → Bool => ∀ u ∈ C, x (u, w) = false) =
      (1 / 2 : ℝ) ^ C.card := by
    intro w
    have e : ∀ x : Fin n × Fin n → Bool, (∀ u ∈ C, x (u, w) = false) ↔
        ∀ i ∈ C.image (fun u => (u, w)), x i = false := by
      intro x; simp
    rw [pr_congr e, pr_allFalse, card_image_of_injective _ (fun u v h => by simpa using h)]
    norm_num
  have hw : ∀ w ∈ (S ∪ C)ᶜ, pr (1 / 2 : ℝ)
      (fun x : Fin n × Fin n → Bool => w ∈ B ↔ ∀ u ∈ C, x (u, w) = false) =
      if w ∈ B then (1 / 2 : ℝ) ^ C.card else 1 - (1 / 2 : ℝ) ^ C.card := by
    intro w _
    split_ifs with hwB
    · rw [← hcol w]; exact pr_congr fun x => by simp [hwB]
    · have h := pr_add_not (p := (1 / 2 : ℝ))
        (fun x : Fin n × Fin n → Bool => ∀ u ∈ C, x (u, w) = false)
      rw [hcol w] at h
      rw [show pr (1 / 2 : ℝ) (fun x : Fin n × Fin n → Bool => w ∈ B ↔
          ∀ u ∈ C, x (u, w) = false) = pr (1 / 2 : ℝ) (fun x : Fin n × Fin n → Bool =>
          ¬ ∀ u ∈ C, x (u, w) = false) from pr_congr fun x => by simp [hwB]]
      linarith
  rw [prod_congr rfl hw, prod_ite]
  simp only [prod_const]
  have h1 : (S ∪ C)ᶜ.filter (fun w => w ∈ B) = B := by
    ext w; simp only [mem_filter, mem_compl]
    exact ⟨fun h => h.2, fun h => ⟨disjoint_left.1 hB h, h⟩⟩
  have h2 : ((S ∪ C)ᶜ.filter (fun w => w ∉ B)).card = n - S.card - C.card - B.card := by
    have := card_filter_add_card_filter_not (s := (S ∪ C)ᶜ) (fun w => w ∈ B)
    rw [h1, card_compl, Fintype.card_fin, card_union_of_disjoint hCS.symm] at this
    omega
  rw [h1, h2]

lemma s076_pr_le_one (A : (Fin n × Fin n → Bool) → Prop) : pr (1 / 2 : ℝ) A ≤ 1 := by
  have := pr_mono (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (A := A)
    (B := fun _ => True) fun _ _ => trivial
  rwa [pr_true] at this

/-- `2^{-i} + 2^{-j} ≥ 2 · 2^{-b/2}` for `i + j ≤ b`. -/
lemma s076_amgm {i j b : ℕ} (h : i + j ≤ b) :
    2 * (1 / 2 : ℝ) ^ ((b : ℝ) / 2) ≤ (1 / 2 : ℝ) ^ i + (1 / 2 : ℝ) ^ j := by
  have ha : 0 ≤ (1 / 2 : ℝ) ^ i := by positivity
  have hb : 0 ≤ (1 / 2 : ℝ) ^ j := by positivity
  have h1 : 2 * √((1 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ j) ≤ (1 / 2 : ℝ) ^ i + (1 / 2 : ℝ) ^ j := by
    rw [Real.sqrt_mul ha]
    nlinarith [sq_nonneg (√((1 / 2 : ℝ) ^ i) - √((1 / 2 : ℝ) ^ j)), Real.sq_sqrt ha,
      Real.sq_sqrt hb]
  have h2 : √((1 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ j) = (1 / 2 : ℝ) ^ (((i + j : ℕ) : ℝ) / 2) := by
    rw [← pow_add, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    ring_nf
  have h3 : (1 / 2 : ℝ) ^ ((b : ℝ) / 2) ≤ (1 / 2 : ℝ) ^ (((i + j : ℕ) : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
      (by have : ((i + j : ℕ) : ℝ) ≤ b := by exact_mod_cast h
          linarith)
  linarith

/-- One pair `(P_a, P_b)`: every point outside `C` sends an arrow into both. -/
lemma s076_pr_pair {C P1 P2 : Finset (Fin n)} (hd : Disjoint P1 P2) :
    pr (1 / 2 : ℝ) (fun x : Fin n × Fin n → Bool => ∀ u, u ∉ C →
      ¬ s200N u P1 x ∧ ¬ s200N u P2 x) =
      ((1 - (1 / 2 : ℝ) ^ P1.card) * (1 - (1 / 2 : ℝ) ^ P2.card)) ^ (n - C.card) := by
  classical
  have hdep : ∀ u, DependsOn (fun x : Fin n × Fin n → Bool => u ∉ C →
      ¬ s200N u P1 x ∧ ¬ s200N u P2 x) {i | i.1 = u} := fun u x y h =>
    imp_congr_right fun _ => and_congr (not_congr (s200_dep_N u _ x y h))
      (not_congr (s200_dep_N u _ x y h))
  rw [s066_rows _ hdep]
  set d := (1 - (1 / 2 : ℝ) ^ P1.card) * (1 - (1 / 2 : ℝ) ^ P2.card) with hd'
  have hrow : ∀ u : Fin n, pr (1 / 2 : ℝ) (fun x : Fin n × Fin n → Bool => u ∉ C →
      ¬ s200N u P1 x ∧ ¬ s200N u P2 x) = if u ∈ C then 1 else d := by
    intro u
    split_ifs with hu
    · exact (pr_congr (B := fun _ => True) fun x => by simp [hu]).trans pr_true
    · have e : pr (1 / 2 : ℝ) (fun x : Fin n × Fin n → Bool => u ∉ C →
          ¬ s200N u P1 x ∧ ¬ s200N u P2 x) =
          pr (1 / 2 : ℝ) (fun x => ¬ s200N u P1 x ∧ ¬ s200N u P2 x) :=
        pr_congr fun x => by simp [hu]
      rw [e, s200_pr_notNnotN, card_union_of_disjoint hd, pow_add, hd']
      ring
  simp only [hrow]
  rw [prod_ite, prod_const_one, one_mul, prod_const]
  congr 1
  rw [filter_not, filter_mem_eq_inter, univ_inter, card_sdiff_of_subset (subset_univ _),
    card_univ, Fintype.card_fin]

lemma s076_pair_le {C : Finset (Fin n)} {i j b : ℕ} (hij : i + j ≤ b) :
    ((1 - (1 / 2 : ℝ) ^ i) * (1 - (1 / 2 : ℝ) ^ j)) ^ (n - C.card) ≤
      exp (-(2 * ((n : ℝ) - C.card) * (1 / 2 : ℝ) ^ ((b : ℝ) / 2))) := by
  have ham := s076_amgm hij
  have hx1 : (1 / 2 : ℝ) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hx2 : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hd0 : 0 ≤ (1 - (1 / 2 : ℝ) ^ i) * (1 - (1 / 2 : ℝ) ^ j) :=
    mul_nonneg (by linarith) (by linarith)
  have hde : (1 - (1 / 2 : ℝ) ^ i) * (1 - (1 / 2 : ℝ) ^ j) ≤
      exp (-(2 * (1 / 2 : ℝ) ^ ((b : ℝ) / 2))) := by
    calc (1 - (1 / 2 : ℝ) ^ i) * (1 - (1 / 2 : ℝ) ^ j)
        ≤ exp (-(1 / 2 : ℝ) ^ i) * exp (-(1 / 2 : ℝ) ^ j) :=
          mul_le_mul (Real.one_sub_le_exp_neg _) (Real.one_sub_le_exp_neg _)
            (by linarith) (Real.exp_pos _).le
      _ = exp (-((1 / 2 : ℝ) ^ i + (1 / 2 : ℝ) ^ j)) := by rw [← Real.exp_add]; ring_nf
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  have hCn : C.card ≤ n := by simpa using card_le_univ C
  calc _ ≤ exp (-(2 * (1 / 2 : ℝ) ^ ((b : ℝ) / 2))) ^ (n - C.card) :=
        pow_le_pow_left₀ hd0 hde _
    _ = _ := by rw [← Real.exp_natCast_mul, Nat.cast_sub hCn]; ring_nf

/-- **The requirement (n3)**: `Pr ≤ min(1, 4^b e^{-2(n-c)2^{-b/2}})`, and `0` for `b ≤ 1`. -/
lemma s076_pr_A4 {C B : Finset (Fin n)} :
    pr (1 / 2 : ℝ) (s076E4 C B) ≤ s076M n C.card B.card := by
  classical
  unfold s076M
  split_ifs with hb
  · refine le_min (s076_pr_le_one _) ?_
    unfold s076E4
    refine (pr_exists_le (by norm_num) (by norm_num) _ _).trans ?_
    set V := exp (-(2 * ((n : ℝ) - C.card) * (1 / 2 : ℝ) ^ ((B.card : ℝ) / 2))) with hV
    have hP : ∀ P ∈ B.powerset ×ˢ B.powerset, pr (1 / 2 : ℝ) (fun x => Disjoint P.1 P.2 ∧
        P.1.Nonempty ∧ P.2.Nonempty ∧ ∀ u, u ∉ C → ¬ s200N u P.1 x ∧ ¬ s200N u P.2 x) ≤ V := by
      intro P hP
      rw [mem_product, mem_powerset, mem_powerset] at hP
      by_cases hc : Disjoint P.1 P.2 ∧ P.1.Nonempty ∧ P.2.Nonempty
      · obtain ⟨hd, h1, h2⟩ := hc
        refine (pr_mono (by norm_num) (by norm_num) (B := fun x => ∀ u, u ∉ C →
          ¬ s200N u P.1 x ∧ ¬ s200N u P.2 x) fun x h => h.2.2.2).trans ?_
        rw [s076_pr_pair hd]
        have hij : P.1.card + P.2.card ≤ B.card := by
          rw [← card_union_of_disjoint hd]; exact card_le_card (union_subset hP.1 hP.2)
        exact s076_pair_le hij
      · refine le_of_eq_of_le (b := 0) ?_ (Real.exp_pos _).le
        rw [← pr_congr (p := (1 / 2 : ℝ)) (A := fun _ => False) fun x =>
          ⟨False.elim, fun h => hc ⟨h.1, h.2.1, h.2.2.1⟩⟩]
        unfold pr; simp
    refine (sum_le_sum hP).trans ?_
    rw [sum_const, card_product, card_powerset, nsmul_eq_mul]
    push_cast
    rw [← mul_pow]; norm_num
  · refine le_of_eq ?_
    rw [← pr_congr (p := (1 / 2 : ℝ)) (A := fun _ => False) fun x => ⟨False.elim, ?_⟩]
    · unfold pr; simp
    · rintro ⟨P, hP, hd, h1, h2, -⟩
      rw [mem_product, mem_powerset, mem_powerset] at hP
      have : P.1.card + P.2.card ≤ B.card := by
        rw [← card_union_of_disjoint hd]; exact card_le_card (union_subset hP.1 hP.2)
      have := card_pos.2 h1
      have := card_pos.2 h2
      omega

/-- The probability of the requirements for given sizes. -/
noncomputable def s076F (n k c b : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (k ^ 2) * ((1 / 2 : ℝ) ^ k) ^ c * (1 - (1 / 2 : ℝ) ^ k) ^ (n - k - c) *
    ((1 - (1 / 2 : ℝ) ^ c) ^ n * (((1 / 2 : ℝ) ^ c) ^ b *
      (1 - (1 / 2 : ℝ) ^ c) ^ (n - k - c - b) * s076M n c b))

lemma s076F_nonneg (n k c b : ℕ) : 0 ≤ s076F n k c b := by
  have h1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h2 : (1 / 2 : ℝ) ^ c ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have : 0 ≤ 1 - (1 / 2 : ℝ) ^ k := by linarith
  have : 0 ≤ 1 - (1 / 2 : ℝ) ^ c := by linarith
  have := s076M_nonneg n c b
  unfold s076F; positivity

/-- **The probability for one triple.** -/
lemma s076_pr_ev (T : Finset (Fin n) × Finset (Fin n) × Finset (Fin n)) :
    pr (1 / 2 : ℝ) (s076Ev T) ≤
      if Disjoint T.2.1 T.1 ∧ Disjoint T.2.2 (T.1 ∪ T.2.1) ∧ 1 ≤ T.1.card ∧ 1 ≤ T.2.1.card then
        s076F n T.1.card T.2.1.card T.2.2.card else 0 := by
  obtain ⟨S, C, B⟩ := T
  simp only
  split_ifs with hc
  · obtain ⟨hCS, hB, -, -⟩ := hc
    refine (pr_mono (by norm_num) (by norm_num) (B := fun x =>
      (s055Ind S x ∧ s055cls x S = C) ∧ ((∀ u, ¬ s200N u C x) ∧
        (s076E3 S C B x ∧ s076E4 C B x))) fun x h => ⟨h.2.2.2.2.1, h.2.2.2.2.2.1,
          h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩).trans ?_
    have hB' : Disjoint B S := (disjoint_union_right.1 hB).1
    have hBC : Disjoint B C := (disjoint_union_right.1 hB).2
    have d34 : Disjoint ({i | i.1 ∈ C ∧ i.2 ∉ S ∪ C} : Set (Fin n × Fin n))
        {i | i.1 ∉ C ∧ i.2 ∈ B} := Set.disjoint_left.2 fun i h1 h2 => h2.1 h1.1
    have d2 : Disjoint ({i | i.2 ∈ C} : Set (Fin n × Fin n))
        ({i | i.1 ∈ C ∧ i.2 ∉ S ∪ C} ∪ {i | i.1 ∉ C ∧ i.2 ∈ B}) := by
      refine Set.disjoint_left.2 fun i h1 h2 => ?_
      rcases h2 with h2 | h2
      · exact h2.2 (mem_union_right _ h1)
      · exact disjoint_left.1 hBC h2.2 h1
    have d1 : Disjoint ({i | i.2 ∈ S} : Set (Fin n × Fin n))
        ({i | i.2 ∈ C} ∪ ({i | i.1 ∈ C ∧ i.2 ∉ S ∪ C} ∪ {i | i.1 ∉ C ∧ i.2 ∈ B})) := by
      refine Set.disjoint_left.2 fun i h1 h2 => ?_
      rcases h2 with h2 | h2 | h2
      · exact disjoint_left.1 hCS h2 h1
      · exact h2.2 (mem_union_left _ h1)
      · exact disjoint_left.1 hB' h2.2 h1
    rw [pr_and (s076_dep_A1 S C) ((s076_dep_A2 C).and ((s076_dep_A3 S C B).and
      (s076_dep_A4 C B))) d1, pr_and (s076_dep_A2 C) ((s076_dep_A3 S C B).and
      (s076_dep_A4 C B)) d2, pr_and (s076_dep_A3 S C B) (s076_dep_A4 C B) d34,
      s200_pr_one rfl hCS, s076_pr_A2, s076_pr_A3 hCS hB]
    have h4 := s076_pr_A4 (n := n) (C := C) (B := B)
    have h40 := pr_nonneg (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (s076E4 C B)
    unfold s076F
    norm_num only
    have h1 : (1 / 2 : ℝ) ^ C.card ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h2 : (1 / 2 : ℝ) ^ S.card ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have : 0 ≤ 1 - (1 / 2 : ℝ) ^ C.card := by linarith
    have : 0 ≤ 1 - (1 / 2 : ℝ) ^ S.card := by linarith
    gcongr
  · refine le_of_eq ?_
    rw [← pr_congr (p := (1 / 2 : ℝ)) (A := fun _ => False) fun x => ⟨False.elim,
      fun h => hc ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩⟩]
    unfold pr; simp

end Prob

/-! ## Counting and the union bound -/

lemma s076_FT (n k c b : ℕ) :
    (n.choose k : ℝ) * ((n - k).choose c : ℝ) * ((n - k - c).choose b : ℝ) * s076F n k c b =
      s076T n k c b := by
  unfold s076F s076T PiMat
  simp only [← pow_mul]
  ring_nf

/-- **Counting the triples.** -/
lemma s076_sum_triples (n : ℕ) :
    ∑ T ∈ (univ : Finset (Finset (Fin n))) ×ˢ (univ : Finset (Finset (Fin n))) ×ˢ
        (univ : Finset (Finset (Fin n))),
      (if Disjoint T.2.1 T.1 ∧ Disjoint T.2.2 (T.1 ∪ T.2.1) ∧ 1 ≤ T.1.card ∧ 1 ≤ T.2.1.card then
        s076F n T.1.card T.2.1.card T.2.2.card else 0) ≤ s076E n := by
  classical
  set g : ℕ → ℕ → ℕ → ℝ := fun k c b => if 1 ≤ k ∧ 1 ≤ c then s076F n k c b else 0 with hg
  have hg0 : ∀ k c b, 0 ≤ g k c b := fun k c b => by
    simp only [hg]; split_ifs
    · exact s076F_nonneg _ _ _ _
    · exact le_rfl
  have e1 : ∀ T : Finset (Fin n) × Finset (Fin n) × Finset (Fin n),
      (if Disjoint T.2.1 T.1 ∧ Disjoint T.2.2 (T.1 ∪ T.2.1) ∧ 1 ≤ T.1.card ∧
        1 ≤ T.2.1.card then s076F n T.1.card T.2.1.card T.2.2.card else 0) =
      if Disjoint T.2.1 T.1 then (if Disjoint T.2.2 (T.1 ∪ T.2.1) then
        g T.1.card T.2.1.card T.2.2.card else 0) else 0 := by
    intro T
    simp only [hg]
    by_cases h1 : Disjoint T.2.1 T.1 <;> by_cases h2 : Disjoint T.2.2 (T.1 ∪ T.2.1) <;>
      simp [h1, h2]
  rw [sum_congr rfl fun T _ => e1 T, sum_product]
  simp only [sum_product]
  -- the inner sums
  have hinner : ∀ S C : Finset (Fin n), Disjoint C S →
      ∑ B : Finset (Fin n), (if Disjoint B (S ∪ C) then g S.card C.card B.card else 0) =
        ∑ b ∈ range (n - S.card - C.card + 1),
          ((n - S.card - C.card).choose b : ℝ) * g S.card C.card b := by
    intro S C hCS
    rw [← sum_filter]
    have hf : (univ.filter fun B : Finset (Fin n) => Disjoint B (S ∪ C)) = (S ∪ C)ᶜ.powerset := by
      ext B; simp [subset_compl_iff_disjoint_right]
    rw [hf]
    have := sum_powerset_apply_card (f := fun b => g S.card C.card b) (x := (S ∪ C)ᶜ)
    rw [this]
    have hc : (S ∪ C)ᶜ.card = n - S.card - C.card := by
      rw [card_compl, card_union_of_disjoint hCS.symm, Fintype.card_fin]; omega
    rw [hc]
    exact sum_congr rfl fun b _ => by rw [nsmul_eq_mul]
  have hmid : ∀ S : Finset (Fin n),
      ∑ C : Finset (Fin n), (if Disjoint C S then ∑ B : Finset (Fin n),
        (if Disjoint B (S ∪ C) then g S.card C.card B.card else 0) else 0) =
        ∑ c ∈ range (n - S.card + 1), ((n - S.card).choose c : ℝ) *
          ∑ b ∈ range (n - S.card - c + 1), ((n - S.card - c).choose b : ℝ) * g S.card c b := by
    intro S
    have e : ∀ C : Finset (Fin n), (if Disjoint C S then ∑ B : Finset (Fin n),
        (if Disjoint B (S ∪ C) then g S.card C.card B.card else 0) else 0) =
        if Disjoint C S then ∑ b ∈ range (n - S.card - C.card + 1),
          ((n - S.card - C.card).choose b : ℝ) * g S.card C.card b else 0 := by
      intro C
      split_ifs with h
      · exact hinner S C h
      · rfl
    rw [sum_congr rfl fun C _ => e C, ← sum_filter]
    have hf : (univ.filter fun C : Finset (Fin n) => Disjoint C S) = Sᶜ.powerset := by
      ext C; simp [subset_compl_iff_disjoint_right]
    rw [hf]
    have := sum_powerset_apply_card (f := fun c => ∑ b ∈ range (n - S.card - c + 1),
      ((n - S.card - c).choose b : ℝ) * g S.card c b) (x := Sᶜ)
    rw [this, card_compl, Fintype.card_fin]
    exact sum_congr rfl fun c _ => by rw [nsmul_eq_mul]
  have e2 : ∀ S C : Finset (Fin n), ∑ B : Finset (Fin n),
      (if Disjoint C S then (if Disjoint B (S ∪ C) then g S.card C.card B.card else 0) else 0) =
      if Disjoint C S then ∑ B : Finset (Fin n),
        (if Disjoint B (S ∪ C) then g S.card C.card B.card else 0) else 0 := by
    intro S C
    split_ifs with h
    · rfl
    · simp
  simp only [e2, hmid]
  have := sum_powerset_apply_card (f := fun k => ∑ c ∈ range (n - k + 1),
    ((n - k).choose c : ℝ) * ∑ b ∈ range (n - k - c + 1), ((n - k - c).choose b : ℝ) * g k c b)
    (x := (univ : Finset (Fin n)))
  rw [powerset_univ, card_univ, Fintype.card_fin] at this
  rw [this]
  -- compare with `s076E`
  unfold s076E s076Row
  refine sum_le_sum fun k hk => ?_
  rw [nsmul_eq_mul]
  split_ifs with hk1
  swap
  · have : ∀ c, ∀ b, g k c b = 0 := fun c b => by simp [hg, hk1]
    simp [this]
  rw [mul_sum]
  calc ∑ c ∈ range (n - k + 1), (n.choose k : ℝ) * (((n - k).choose c : ℝ) *
        ∑ b ∈ range (n - k - c + 1), ((n - k - c).choose b : ℝ) * g k c b)
      ≤ ∑ c ∈ range (n + 1), (n.choose k : ℝ) * (((n - k).choose c : ℝ) *
        ∑ b ∈ range (n - k - c + 1), ((n - k - c).choose b : ℝ) * g k c b) :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun c _ _ =>
          mul_nonneg (by positivity) (mul_nonneg (by positivity)
            (sum_nonneg fun b _ => mul_nonneg (by positivity) (hg0 _ _ _)))
    _ ≤ _ := by
        refine sum_le_sum fun c _ => ?_
        rw [mul_sum, mul_sum]
        calc ∑ b ∈ range (n - k - c + 1), (n.choose k : ℝ) * (((n - k).choose c : ℝ) *
              (((n - k - c).choose b : ℝ) * g k c b))
            ≤ ∑ b ∈ range (n + 1), (n.choose k : ℝ) * (((n - k).choose c : ℝ) *
              (((n - k - c).choose b : ℝ) * g k c b)) :=
              sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun b _ _ =>
                mul_nonneg (by positivity) (mul_nonneg (by positivity)
                  (mul_nonneg (by positivity) (hg0 _ _ _)))
          _ = _ := by
              refine sum_congr rfl fun b _ => ?_
              simp only [hg]
              split_ifs with h1 h2 h2
              · rw [← s076_FT]; ring
              · exact absurd h1.2 h2
              · exact absurd ⟨hk1, h2⟩ h1
              · simp

/-- **The union bound of Theorem 76**: `Pr(𝒢_n ↠ ℱ) ≤ s076E n` at `p = 1/2`. -/
theorem s076_prob_le {X : Type*} {RF : X → X → Prop} {s c a b : X} (H : S076Hyp RF s c a b)
    (n : ℕ) : prob (1 / 2 : ℝ) (fun E : Config n => MapsOnto (rel E) RF) ≤ s076E n := by
  classical
  rw [prob_eq_pr]
  set Trip := (univ : Finset (Finset (Fin n))) ×ˢ (univ : Finset (Finset (Fin n))) ×ˢ
    (univ : Finset (Finset (Fin n)))
  have hsub : ∀ x : Fin n × Fin n → Bool, MapsOnto (rel fun u v => x (u, v)) RF →
      ∃ T ∈ Trip, s076Ev T x := by
    intro x ⟨f, hsurj, hf⟩
    exact ⟨_, by simp [Trip], s076_structure H hsurj hf⟩
  refine (pr_mono (by norm_num) (by norm_num) hsub).trans
    ((pr_exists_le (by norm_num) (by norm_num) _ _).trans ?_)
  exact (sum_le_sum fun T _ => s076_pr_ev T).trans (s076_sum_triples n)

end Modal.Random
