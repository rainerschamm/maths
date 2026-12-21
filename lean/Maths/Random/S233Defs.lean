import Maths.Random.S229BLim
import Maths.Random.S233Lemma1

/-!
# S233, part 2: the configurations for the second moment of Theorem 233

Both types are treated at once, with a flag `t` (`false` for `ψ₁`, `true` for `ψ₂`).
A configuration is a tuple `ω : Fin 4 → Finset (Fin n)` of pairwise disjoint sets
`(ω 0, ω 1, {r}, {y})`, with

* `ψ₁`: `D = ω 0`, `E = ω 1 ∪ {y}` (so `y ∈ E`), sizes `(k, m - 1, 1, 1)`;
* `ψ₂`: `D = ω 0 ∪ {y}`, `E = ω 1` (so `y ∈ D`), sizes `(k - 1, m, 1, 1)`.

So `|D| = k`, `|E| = m` and `r ∉ D ∪ E` in both cases (`s233_Facts`).

* `s233_spec t ω` (the event `F_ω`, counted by `Y`): no arrow from `D ∪ E` into `D`; the arrow
  `r → y`; no arrow from `r` into `ω 1 ∪ {r}`; no arrow from `y` into `E`; every point outside
  `D ∪ E` has an arrow into `D`. (So `E` is exactly the book's `E_D`, with `|E| = m` prescribed.)
* `s233_specZ t ω` (counted by `Z`): moreover every point outside `ω 1 ∪ {r, y}` has an arrow into
  `E`, and `r` has an arrow into `ω 0`.

These are the book's conditions in a stronger form: `y` is the only successor of `r` in `E` for
`ψ₁` (so (C4) is empty), `r ↛ r` also for `ψ₁`, (C5) is asked of every point outside
`D ∪ E ∪ {r}`, and (C6) of every point of `ω 0` (with `r → ω 0` for `ψ₂`).

Here: the probability of the core (`s233_pr_core`), a lower bound for the event of `Z`
(`s233_pr_specZ_ge`), and that `Z ≠ 0` with the event `H` of Theorem 228 gives a point of type
`ψ₁` resp. `ψ₂` (`s233_realises`, by Lemma 1).
-/

namespace Modal.S233

open Finset Modal.Random Modal.S045 Modal.GenSM Modal.S229B

variable {n : ℕ}

/-- The sizes: `(k, m - 1, 1, 1)` for `ψ₁`, `(k - 1, m, 1, 1)` for `ψ₂`. -/
def s233_sz (t : Bool) (k m : ℕ) : Fin 4 → ℕ :=
  ![if t then k - 1 else k, if t then m else m - 1, 1, 1]

/-- `D`. -/
def s233_D (t : Bool) (ω : Fin 4 → Finset (Fin n)) : Finset (Fin n) :=
  if t then ω 0 ∪ ω 3 else ω 0

/-- `E`. -/
def s233_E (t : Bool) (ω : Fin 4 → Finset (Fin n)) : Finset (Fin n) :=
  if t then ω 1 else ω 1 ∪ ω 3

/-- The prescribed absent arrows. -/
def s233_Neg (t : Bool) (ω : Fin 4 → Finset (Fin n)) : Finset (Fin n × Fin n) :=
  ((s233_D t ω ∪ s233_E t ω) ×ˢ s233_D t ω) ∪ (ω 2 ×ˢ (ω 1 ∪ ω 2)) ∪ (ω 3 ×ˢ s233_E t ω)

/-- The event `F_ω`. -/
def s233_spec (t : Bool) (ω : Fin 4 → Finset (Fin n)) : Spec n where
  U := s062U ω
  Pos := ω 2 ×ˢ ω 3
  Neg := s233_Neg t ω
  R := 1
  req := fun _ => ⟨true, s233_D t ω, s233_D t ω ∪ s233_E t ω⟩

/-- The event of `Z`. -/
def s233_specZ (t : Bool) (ω : Fin 4 → Finset (Fin n)) : Spec n where
  U := s062U ω
  Pos := ω 2 ×ˢ ω 3
  Neg := s233_Neg t ω
  R := 3
  req := ![⟨true, s233_D t ω, s233_D t ω ∪ s233_E t ω⟩, ⟨true, s233_E t ω, ω 1 ∪ ω 2 ∪ ω 3⟩,
    ⟨true, ω 0, univ \ ω 2⟩]

/-- What is used of a configuration. -/
structure s233_Facts (t : Bool) (k m : ℕ) (ω : Fin 4 → Finset (Fin n)) : Prop where
  cD : (s233_D t ω).card = k
  cE : (s233_E t ω).card = m
  c0 : (ω 0).card + (if t then 1 else 0) = k
  c1 : (ω 1).card + 1 = m + (if t then 1 else 0)
  c2 : (ω 2).card = 1
  c3 : (ω 3).card = 1
  dDE : Disjoint (s233_D t ω) (s233_E t ω)
  d2 : Disjoint (ω 2) (s233_D t ω ∪ s233_E t ω)
  d : ∀ a b : Fin 4, a ≠ b → Disjoint (ω a) (ω b)
  U_eq : s062U ω = s233_D t ω ∪ s233_E t ω ∪ ω 2
  s3 : ω 3 ⊆ s233_D t ω ∪ s233_E t ω
  s0 : ω 0 ⊆ s233_D t ω
  s1 : ω 1 ⊆ s233_E t ω
  e0 : ω 0 = s233_D t ω \ ω 3
  e1 : ω 1 = s233_E t ω \ ω 3
  t3 : if t then ω 3 ⊆ s233_D t ω else ω 3 ⊆ s233_E t ω

section facts

variable {t : Bool} {k m : ℕ} {ω : Fin 4 → Finset (Fin n)}

/-- A configuration has the facts. -/
lemma s233_facts (hk : 1 ≤ k) (hm : 1 ≤ m) (hω : ω ∈ s062Cfg n (s233_sz t k m)) :
    s233_Facts t k m ω := by
  obtain ⟨hc, hd⟩ := s062_mem_cfg.1 hω
  have h0 : (ω 0).card = if t then k - 1 else k := hc 0
  have h1 : (ω 1).card = if t then m else m - 1 := hc 1
  have h2 : (ω 2).card = 1 := hc 2
  have h3 : (ω 3).card = 1 := hc 3
  have d01 := hd 0 1 (by decide)
  have d02 := hd 0 2 (by decide)
  have d03 := hd 0 3 (by decide)
  have d12 := hd 1 2 (by decide)
  have d13 := hd 1 3 (by decide)
  have d23 := hd 2 3 (by decide)
  cases t
  · simp only [Bool.false_eq_true, ite_false] at h0 h1
    refine ⟨?_, ?_, ?_, ?_, h2, h3, ?_, ?_, hd, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [s233_D, s233_E, Bool.false_eq_true, ite_false]
    · exact h0
    · rw [card_union_of_disjoint d13, h1, h3]; omega
    · rw [h0]; rfl
    · rw [h1]; omega
    · exact disjoint_union_right.2 ⟨d01, d03⟩
    · exact disjoint_union_right.2 ⟨d02.symm, disjoint_union_right.2 ⟨d12.symm, d23⟩⟩
    · ext v; rw [s229b_mem_U]; simp only [mem_union]; tauto
    · exact subset_union_right.trans subset_union_right
    · exact subset_rfl
    · exact subset_union_left
    · exact (sdiff_eq_self_of_disjoint d03).symm
    · exact (union_sdiff_cancel_right d13).symm
    · exact subset_union_right
  · simp only [ite_true] at h0 h1
    refine ⟨?_, ?_, ?_, ?_, h2, h3, ?_, ?_, hd, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [s233_D, s233_E, ite_true]
    · rw [card_union_of_disjoint d03, h0, h3]; omega
    · exact h1
    · rw [h0]; omega
    · rw [h1]
    · exact disjoint_union_left.2 ⟨d01, d13.symm⟩
    · exact disjoint_union_right.2 ⟨disjoint_union_right.2 ⟨d02.symm, d23⟩, d12.symm⟩
    · ext v; rw [s229b_mem_U]; simp only [mem_union]; tauto
    · exact subset_union_right.trans subset_union_left
    · exact subset_union_left
    · exact subset_rfl
    · exact (union_sdiff_cancel_right d03).symm
    · exact (sdiff_eq_self_of_disjoint d13).symm
    · exact subset_union_right

variable (F : s233_Facts t k m ω)
include F

lemma s233_Facts.nDE {v : Fin n} (h1 : v ∈ s233_D t ω) (h2 : v ∈ s233_E t ω) : False :=
  Finset.disjoint_left.1 F.dDE h1 h2

lemma s233_Facts.n2 {v : Fin n} (h1 : v ∈ ω 2) (h2 : v ∈ s233_D t ω ∪ s233_E t ω) : False :=
  Finset.disjoint_left.1 F.d2 h1 h2

lemma s233_Facts.nn {a b : Fin 4} (h : a ≠ b) {v : Fin n} (h1 : v ∈ ω a) (h2 : v ∈ ω b) :
    False := Finset.disjoint_left.1 (F.d a b h) h1 h2

lemma s233_Facts.DE_sub : s233_D t ω ∪ s233_E t ω ⊆ s062U ω := by
  rw [F.U_eq]; exact subset_union_left

lemma s233_Facts.D_sub : s233_D t ω ⊆ s062U ω := subset_union_left.trans F.DE_sub

lemma s233_Facts.E_sub : s233_E t ω ⊆ s062U ω := subset_union_right.trans F.DE_sub

lemma s233_Facts.card_DE : (s233_D t ω ∪ s233_E t ω).card = k + m := by
  rw [card_union_of_disjoint F.dDE, F.cD, F.cE]

lemma s233_Facts.card_U : (s062U ω).card = k + m + 1 := by
  rw [F.U_eq, card_union_of_disjoint F.d2.symm, F.card_DE, F.c2]

lemma s233_Facts.card12 : (ω 1 ∪ ω 2).card = m + (if t then 1 else 0) := by
  rw [card_union_of_disjoint (F.d 1 2 (by decide)), F.c2, F.c1]

lemma s233_Facts.notU {v : Fin n} (hv : v ∉ s062U ω) : v ∉ s233_D t ω ∪ s233_E t ω :=
  fun h => hv (F.DE_sub h)

/-- A point of `E` lies in `ω 1` or is `y`. -/
lemma s233_Facts.E_cases {v : Fin n} (hv : v ∈ s233_E t ω) : v ∈ ω 1 ∨ v ∈ ω 3 := by
  by_cases h : v ∈ ω 3
  · exact Or.inr h
  · left; rw [F.e1]; exact mem_sdiff.2 ⟨hv, h⟩

/-- A point of `D` lies in `ω 0` or is `y`. -/
lemma s233_Facts.D_cases {v : Fin n} (hv : v ∈ s233_D t ω) : v ∈ ω 0 ∨ v ∈ ω 3 := by
  by_cases h : v ∈ ω 3
  · exact Or.inr h
  · left; rw [F.e0]; exact mem_sdiff.2 ⟨hv, h⟩

/-- The number of prescribed absent arrows. -/
lemma s233_Facts.card_Neg :
    (s233_Neg t ω).card = (k + m) * k + (m + (if t then 1 else 0)) + m := by
  unfold s233_Neg
  have hd1 : Disjoint ((s233_D t ω ∪ s233_E t ω) ×ˢ s233_D t ω) (ω 2 ×ˢ (ω 1 ∪ ω 2)) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    exact F.n2 (mem_product.1 h2).1 (mem_product.1 h1).1
  have hd2 : Disjoint ((s233_D t ω ∪ s233_E t ω) ×ˢ s233_D t ω ∪ ω 2 ×ˢ (ω 1 ∪ ω 2))
      (ω 3 ×ˢ s233_E t ω) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    obtain ⟨ha3, hbE⟩ := mem_product.1 h2
    rcases mem_union.1 h1 with h1 | h1
    · exact F.nDE (mem_product.1 h1).2 hbE
    · exact F.nn (a := 2) (b := 3) (by decide) (mem_product.1 h1).1 ha3
  rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1, card_product, card_product,
    card_product, F.card_DE, F.cD, F.c2, F.c3, F.card12, F.cE]
  ring

lemma s233_Facts.neg_sub : s233_Neg t ω ⊆ s062U ω ×ˢ s062U ω := by
  unfold s233_Neg
  refine union_subset (union_subset ?_ ?_) ?_
  · exact product_subset_product F.DE_sub F.D_sub
  · exact product_subset_product (s062_sub_U ω 2)
      (union_subset (s062_sub_U ω 1) (s062_sub_U ω 2))
  · exact product_subset_product (s062_sub_U ω 3) F.E_sub

lemma s233_Facts.pos_neg_disj : Disjoint (ω 2 ×ˢ ω 3) (s233_Neg t ω) := by
  rw [Finset.disjoint_left]
  rintro ⟨a, b⟩ h1 h2
  obtain ⟨ha, hb⟩ := mem_product.1 h1
  unfold s233_Neg at h2
  rcases mem_union.1 h2 with h2 | h2
  · rcases mem_union.1 h2 with h2 | h2
    · exact F.n2 ha (mem_product.1 h2).1
    · rcases mem_union.1 (mem_product.1 h2).2 with h | h
      · exact F.nn (a := 1) (b := 3) (by decide) h hb
      · exact F.nn (a := 2) (b := 3) (by decide) h hb
  · exact F.nn (a := 2) (b := 3) (by decide) ha (mem_product.1 h2).1

lemma s233_Facts.valid : (s233_spec t ω).Valid where
  pos_sub := product_subset_product (s062_sub_U ω 2) (s062_sub_U ω 3)
  neg_sub := F.neg_sub
  X_sub := fun _ => F.D_sub
  disj := F.pos_neg_disj

lemma s233_Facts.validZ : (s233_specZ t ω).Valid where
  pos_sub := product_subset_product (s062_sub_U ω 2) (s062_sub_U ω 3)
  neg_sub := F.neg_sub
  X_sub := fun r => by
    fin_cases r
    · exact F.D_sub
    · exact F.E_sub
    · exact s062_sub_U ω 0
  disj := F.pos_neg_disj

omit F in
lemma s233_UD_neg {a d : Fin n} (ha : a ∈ s233_D t ω ∪ s233_E t ω) (hd : d ∈ s233_D t ω) :
    (a, d) ∈ s233_Neg t ω :=
  mem_union_left _ (mem_union_left _ (mem_product.2 ⟨ha, hd⟩))

omit F in
lemma s233_r_neg {a b : Fin n} (ha : a ∈ ω 2) (hb : b ∈ ω 1 ∪ ω 2) : (a, b) ∈ s233_Neg t ω :=
  mem_union_left _ (mem_union_right _ (mem_product.2 ⟨ha, hb⟩))

omit F in
lemma s233_y_neg {a b : Fin n} (ha : a ∈ ω 3) (hb : b ∈ s233_E t ω) : (a, b) ∈ s233_Neg t ω :=
  mem_union_right _ (mem_product.2 ⟨ha, hb⟩)

end facts

/-! ## The probability of the core -/

section prob

variable {t : Bool} {k m : ℕ} {ω : Fin 4 → Finset (Fin n)}

lemma s233_act_in {v : Fin n} (hv : v ∈ s233_D t ω ∪ s233_E t ω) :
    (s233_spec t ω).act v = ∅ := by
  unfold Spec.act
  exact filter_false_of_mem fun r _ => not_not.2 hv

lemma s233_act_out {v : Fin n} (hv : v ∉ s233_D t ω ∪ s233_E t ω) :
    (s233_spec t ω).act v = univ := by
  unfold Spec.act
  exact filter_true_of_mem fun r _ => hv

lemma s233_pr_E_out (F : s233_Facts t k m ω) {v : Fin n}
    (hv : v ∉ s233_D t ω ∪ s233_E t ω) :
    pr (1 / 2) ((s233_spec t ω).E v) = 1 - (1 / 2 : ℝ) ^ k := by
  rw [gsm_pr_E_eq _ _ (fun r _ r' _ h => absurd (Subsingleton.elim (α := Fin 1) r r') h),
    s233_act_out hv]
  change ∏ r : Fin 1, (1 - (1 - 1 / 2 : ℝ) ^ (s233_D t ω).card) = _
  rw [Fin.prod_univ_one, F.cD]; norm_num

lemma s233_pr_E_in {v : Fin n} (hv : v ∈ s233_D t ω ∪ s233_E t ω) :
    pr (1 / 2) ((s233_spec t ω).E v) = 1 := by
  refine (pr_congr fun x => iff_of_true (fun r hr => ?_) trivial).trans pr_true
  rw [s233_act_in hv] at hr; exact absurd hr (notMem_empty _)

lemma s233_pr_E_pos (hk : 1 ≤ k) (F : s233_Facts t k m ω) (v : Fin n) :
    0 < pr (1 / 2) ((s233_spec t ω).E v) := by
  by_cases hv : v ∈ s233_D t ω ∪ s233_E t ω
  · rw [s233_pr_E_in hv]; exact one_pos
  · rw [s233_pr_E_out F hv]; exact s229b_eps_pos hk

/-- `π = P(core of F_ω)`. -/
noncomputable def s233_pi (t : Bool) (n k m : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (1 + ((k + m) * k + (m + (if t then 1 else 0)) + m)) *
    (1 - (1 / 2 : ℝ) ^ k) ^ (n - (k + m + 1))

lemma s233_pi_nonneg (hk : 1 ≤ k) : 0 ≤ s233_pi t n k m := by
  unfold s233_pi
  have := s229b_eps_pos hk
  positivity

lemma s233_card_out (F : s233_Facts t k m ω) : (univ \ s062U ω).card = n - (k + m + 1) := by
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, F.card_U]

/-- **The probability of the core of `F_ω`.** -/
theorem s233_pr_core (F : s233_Facts t k m ω) :
    pr (1 / 2) (s233_spec t ω).Core = s233_pi t n k m := by
  rw [gsm_pr_core _ F.valid]
  have hprod : ∏ v ∈ univ \ (s233_spec t ω).U, pr (1 / 2) ((s233_spec t ω).E v) =
      (1 - (1 / 2 : ℝ) ^ k) ^ (n - (k + m + 1)) := by
    calc ∏ v ∈ univ \ (s233_spec t ω).U, pr (1 / 2) ((s233_spec t ω).E v)
        = ∏ _v ∈ univ \ s062U ω, (1 - (1 / 2 : ℝ) ^ k) :=
          Finset.prod_congr rfl fun v hv => s233_pr_E_out F (F.notU (mem_sdiff.1 hv).2)
      _ = _ := by rw [Finset.prod_const, s233_card_out F]
  rw [hprod]
  change (1 / 2 : ℝ) ^ (ω 2 ×ˢ ω 3).card * (1 - 1 / 2 : ℝ) ^ (s233_Neg t ω).card * _ = _
  rw [card_product, F.c2, F.c3, F.card_Neg]
  unfold s233_pi
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← pow_add]

/-- `P(F_ω) ≤ π`. -/
lemma s233_pr_spec_le (F : s233_Facts t k m ω) :
    pr (1 / 2) (s233_spec t ω).Holds ≤ s233_pi t n k m := by
  rw [← s233_pr_core F]
  exact pr_mono (by norm_num) (by norm_num) fun x h => Spec.holds_core h

/-! ## The event of `Z` -/

/-- The event of `Z` implies `F_ω`. -/
lemma s233_holds_of_Z {x : Fin n × Fin n → Bool} (h : (s233_specZ t ω).Holds x) :
    (s233_spec t ω).Holds x := by
  refine ⟨h.1, fun v r hr => ?_⟩
  have hv : v ∉ s233_D t ω ∪ s233_E t ω := (mem_filter.1 hr).2
  exact h.2 v (0 : Fin 3) (mem_filter.2 ⟨mem_univ _, hv⟩)

lemma s233_pr_EZ (F : s233_Facts t k m ω) {v : Fin n} (hv : v ∉ s062U ω) :
    pr (1 / 2) ((s233_specZ t ω).E v) = (1 - (1 / 2 : ℝ) ^ k) * (1 - (1 / 2 : ℝ) ^ m) := by
  have hvDE := F.notU hv
  have hv2 : v ∉ ω 2 := fun h => hv (s062_sub_U ω 2 h)
  have hv123 : v ∉ ω 1 ∪ ω 2 ∪ ω 3 := by
    intro h
    rcases mem_union.1 h with h | h
    · rcases mem_union.1 h with h | h
      · exact hv (s062_sub_U ω 1 h)
      · exact hv2 h
    · exact hv (s062_sub_U ω 3 h)
  have hact : ∀ r : Fin 3, r ∈ (s233_specZ t ω).act v ↔ r ≠ 2 := by
    intro r
    have e : r ∈ (s233_specZ t ω).act v ↔ v ∉ ((s233_specZ t ω).req r).O :=
      ⟨fun h => (mem_filter.1 h).2, fun h => mem_filter.2 ⟨mem_univ _, h⟩⟩
    rw [e]
    fin_cases r
    · exact ⟨fun _ => by decide, fun _ => hvDE⟩
    · exact ⟨fun _ => by decide, fun _ => hv123⟩
    · exact ⟨fun h => absurd (mem_sdiff.2 ⟨mem_univ _, hv2⟩) h, fun h => absurd rfl h⟩
  have hd : ∀ r ∈ (s233_specZ t ω).act v, ∀ r' ∈ (s233_specZ t ω).act v, r ≠ r' →
      Disjoint (((s233_specZ t ω).req r).H v) (((s233_specZ t ω).req r').H v) := by
    intro r hr r' hr' hrr'
    have hX : ∀ r : Fin 3, v ∉ ((s233_specZ t ω).req r).X := fun r h =>
      hv (F.validZ.X_sub r h)
    refine gsm_H_disj _ _ (hX r) fun _ => ?_
    have h2 := (hact r).1 hr
    have h2' := (hact r').1 hr'
    fin_cases r <;> fin_cases r'
    · exact absurd rfl hrr'
    · exact F.dDE
    · exact absurd rfl h2'
    · exact F.dDE.symm
    · exact absurd rfl hrr'
    · exact absurd rfl h2'
    · exact absurd rfl h2
    · exact absurd rfl h2
    · exact absurd rfl h2
  rw [gsm_pr_E_eq _ _ hd]
  unfold Spec.act
  rw [Finset.prod_filter]
  refine (Fin.prod_univ_three _).trans ?_
  change (if v ∉ s233_D t ω ∪ s233_E t ω then
      (1 - (1 - 1 / 2 : ℝ) ^ (s233_D t ω).card) else 1) *
    (if v ∉ ω 1 ∪ ω 2 ∪ ω 3 then (1 - (1 - 1 / 2 : ℝ) ^ (s233_E t ω).card) else 1) *
    (if v ∉ univ \ ω 2 then (1 - (1 - 1 / 2 : ℝ) ^ (ω 0).card) else 1) = _
  rw [ite_eq_left hvDE, ite_eq_left hv123,
    ite_eq_right (not_not.2 (mem_sdiff.2 ⟨mem_univ _, hv2⟩)), mul_one, F.cD, F.cE]
  norm_num

lemma s233_pr_coreZ (F : s233_Facts t k m ω) :
    pr (1 / 2) (s233_specZ t ω).Core =
      s233_pi t n k m * (1 - (1 / 2 : ℝ) ^ m) ^ (n - (k + m + 1)) := by
  rw [gsm_pr_core _ F.validZ]
  have hprod : ∏ v ∈ univ \ (s233_specZ t ω).U, pr (1 / 2) ((s233_specZ t ω).E v) =
      ((1 - (1 / 2 : ℝ) ^ k) * (1 - (1 / 2 : ℝ) ^ m)) ^ (n - (k + m + 1)) := by
    calc ∏ v ∈ univ \ (s233_specZ t ω).U, pr (1 / 2) ((s233_specZ t ω).E v)
        = ∏ _v ∈ univ \ s062U ω, ((1 - (1 / 2 : ℝ) ^ k) * (1 - (1 / 2 : ℝ) ^ m)) :=
          Finset.prod_congr rfl fun v hv => s233_pr_EZ F (mem_sdiff.1 hv).2
      _ = _ := by rw [Finset.prod_const, s233_card_out F]
  rw [hprod]
  change (1 / 2 : ℝ) ^ (ω 2 ×ˢ ω 3).card * (1 - 1 / 2 : ℝ) ^ (s233_Neg t ω).card * _ = _
  rw [card_product, F.c2, F.c3, F.card_Neg]
  unfold s233_pi
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← pow_add, mul_pow, mul_assoc]

/-- The union bound for the requirements of the points of the support. -/
lemma s233_inside_le (hk : 1 ≤ k) (F : s233_Facts t k m ω) :
    ∑ v ∈ (s233_specZ t ω).U, ∑ r ∈ (s233_specZ t ω).act v,
      (1 - 1 / 2 : ℝ) ^ (((s233_specZ t ω).req r).H v \
        ((s233_specZ t ω).Pos ∪ (s233_specZ t ω).Neg)).card ≤
      k * (1 / 2 : ℝ) ^ m + 2 * (1 / 2 : ℝ) ^ (k - 1) := by
  classical
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
  set g : Fin n → ℝ := fun v => (if v ∈ ω 0 then (1 / 2 : ℝ) ^ m else 0) +
    (if v ∈ ω 2 then 2 * (1 / 2 : ℝ) ^ (k - 1) else 0) with hg
  have hk0 : (ω 0).card ≤ k := by have := F.c0; omega
  have hk0' : k - 1 ≤ (ω 0).card := by have := F.c0; split_ifs at this <;> omega
  -- a pair `(v, b)` outside the prescriptions
  have hfree : ∀ v b : Fin n, (v ∈ ω 0 ∧ b ∈ s233_E t ω) ∨ (v ∈ ω 2 ∧ b ∈ ω 0) →
      (v, b) ∉ ω 2 ×ˢ ω 3 ∪ s233_Neg t ω := by
    intro v b hvb h
    rcases mem_union.1 h with h | h
    · obtain ⟨h2, h3⟩ := mem_product.1 h
      rcases hvb with ⟨h0, -⟩ | ⟨-, h0⟩
      · exact F.nn (a := 0) (b := 2) (by decide) h0 h2
      · exact F.nn (a := 0) (b := 3) (by decide) h0 h3
    · unfold s233_Neg at h
      rcases mem_union.1 h with h | h
      · rcases mem_union.1 h with h | h
        · obtain ⟨ha, hb⟩ := mem_product.1 h
          rcases hvb with ⟨-, hE⟩ | ⟨h2, -⟩
          · exact F.nDE hb hE
          · exact F.n2 h2 ha
        · obtain ⟨ha, hb⟩ := mem_product.1 h
          rcases hvb with ⟨h0, -⟩ | ⟨-, h0⟩
          · exact F.nn (a := 0) (b := 2) (by decide) h0 ha
          · rcases mem_union.1 hb with hb | hb
            · exact F.nn (a := 0) (b := 1) (by decide) h0 hb
            · exact F.nn (a := 0) (b := 2) (by decide) h0 hb
      · obtain ⟨ha, hb⟩ := mem_product.1 h
        rcases hvb with ⟨h0, -⟩ | ⟨h2, -⟩
        · exact F.nn (a := 0) (b := 3) (by decide) h0 ha
        · exact F.nn (a := 2) (b := 3) (by decide) h2 ha
  have hterm : ∀ v ∈ s062U ω, ∑ r ∈ (s233_specZ t ω).act v,
      (1 / 2 : ℝ) ^ (((s233_specZ t ω).req r).H v \
        ((s233_specZ t ω).Pos ∪ (s233_specZ t ω).Neg)).card ≤ g v := by
    intro v hvU
    unfold Spec.act
    rw [Finset.sum_filter]
    refine le_of_eq_of_le (Fin.sum_univ_three _) ?_
    change (if v ∉ s233_D t ω ∪ s233_E t ω then
        (1 / 2 : ℝ) ^ (({v} : Finset (Fin n)) ×ˢ s233_D t ω \
          (ω 2 ×ˢ ω 3 ∪ s233_Neg t ω)).card else 0) +
      (if v ∉ ω 1 ∪ ω 2 ∪ ω 3 then
        (1 / 2 : ℝ) ^ (({v} : Finset (Fin n)) ×ˢ s233_E t ω \
          (ω 2 ×ˢ ω 3 ∪ s233_Neg t ω)).card else 0) +
      (if v ∉ univ \ ω 2 then
        (1 / 2 : ℝ) ^ (({v} : Finset (Fin n)) ×ˢ ω 0 \
          (ω 2 ×ˢ ω 3 ∪ s233_Neg t ω)).card else 0) ≤ g v
    have hpow0 : ∀ a : ℕ, (0 : ℝ) ≤ (1 / 2 : ℝ) ^ a := fun a => by positivity
    -- the third requirement, at `r`
    have h3 : v ∈ ω 2 → (1 / 2 : ℝ) ^ (({v} : Finset (Fin n)) ×ˢ ω 0 \
        (ω 2 ×ˢ ω 3 ∪ s233_Neg t ω)).card ≤ (1 / 2 : ℝ) ^ (k - 1) := by
      intro hv2
      refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
      have : ({v} : Finset (Fin n)) ×ˢ ω 0 \ (ω 2 ×ˢ ω 3 ∪ s233_Neg t ω) = {v} ×ˢ ω 0 := by
        refine sdiff_eq_self_of_disjoint (Finset.disjoint_left.2 ?_)
        rintro ⟨a, b⟩ hab hin
        obtain ⟨ha, hb⟩ := mem_product.1 hab
        rw [mem_singleton] at ha
        subst ha
        exact hfree a b (Or.inr ⟨hv2, hb⟩) hin
      rw [this, card_product, card_singleton, one_mul]
      exact hk0'
    -- the first requirement, at `r`
    have h1 : v ∈ ω 2 → (1 / 2 : ℝ) ^ (({v} : Finset (Fin n)) ×ˢ s233_D t ω \
        (ω 2 ×ˢ ω 3 ∪ s233_Neg t ω)).card ≤ (1 / 2 : ℝ) ^ (k - 1) := by
      intro hv2
      refine (h3 hv2).trans' (pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_)
      refine card_le_card fun i hi => ?_
      obtain ⟨hi1, hi2⟩ := mem_sdiff.1 hi
      exact mem_sdiff.2 ⟨product_subset_product_right F.s0 hi1, hi2⟩
    -- the second requirement, at a point of `ω 0`
    have h2 : v ∈ ω 0 → (1 / 2 : ℝ) ^ (({v} : Finset (Fin n)) ×ˢ s233_E t ω \
        (ω 2 ×ˢ ω 3 ∪ s233_Neg t ω)).card = (1 / 2 : ℝ) ^ m := by
      intro hv0
      have : ({v} : Finset (Fin n)) ×ˢ s233_E t ω \ (ω 2 ×ˢ ω 3 ∪ s233_Neg t ω) =
          {v} ×ˢ s233_E t ω := by
        refine sdiff_eq_self_of_disjoint (Finset.disjoint_left.2 ?_)
        rintro ⟨a, b⟩ hab hin
        obtain ⟨ha, hb⟩ := mem_product.1 hab
        rw [mem_singleton] at ha
        subst ha
        exact hfree a b (Or.inl ⟨hv0, hb⟩) hin
      rw [this, card_product, card_singleton, one_mul, F.cE]
    rw [hg]
    dsimp only
    rcases s229b_mem_U.1 hvU with h | h | h | h
    · have e1 : ¬ v ∉ s233_D t ω ∪ s233_E t ω := not_not.2 (mem_union_left _ (F.s0 h))
      have e2 : v ∉ ω 1 ∪ ω 2 ∪ ω 3 := by
        intro h'
        rcases mem_union.1 h' with h' | h'
        · rcases mem_union.1 h' with h' | h'
          · exact F.nn (a := 0) (b := 1) (by decide) h h'
          · exact F.nn (a := 0) (b := 2) (by decide) h h'
        · exact F.nn (a := 0) (b := 3) (by decide) h h'
      have e3 : ¬ v ∉ univ \ ω 2 := not_not.2 (mem_sdiff.2 ⟨mem_univ _, fun h' =>
        F.nn (a := 0) (b := 2) (by decide) h h'⟩)
      have e4 : v ∉ ω 2 := fun h' => F.nn (a := 0) (b := 2) (by decide) h h'
      rw [ite_eq_right e1, ite_eq_left e2, ite_eq_right e3, ite_eq_left h, ite_eq_right e4, h2 h]
      linarith
    · have e1 : ¬ v ∉ s233_D t ω ∪ s233_E t ω := not_not.2 (mem_union_right _ (F.s1 h))
      have e2 : ¬ v ∉ ω 1 ∪ ω 2 ∪ ω 3 :=
        not_not.2 (mem_union_left _ (mem_union_left _ h))
      have e3 : ¬ v ∉ univ \ ω 2 := not_not.2 (mem_sdiff.2 ⟨mem_univ _, fun h' =>
        F.nn (a := 1) (b := 2) (by decide) h h'⟩)
      have e4 : v ∉ ω 2 := fun h' => F.nn (a := 1) (b := 2) (by decide) h h'
      have e5 : v ∉ ω 0 := fun h' => F.nn (a := 0) (b := 1) (by decide) h' h
      rw [ite_eq_right e1, ite_eq_right e2, ite_eq_right e3, ite_eq_right e5, ite_eq_right e4]
      linarith
    · have e2 : ¬ v ∉ ω 1 ∪ ω 2 ∪ ω 3 :=
        not_not.2 (mem_union_left _ (mem_union_right _ h))
      have e3 : v ∉ univ \ ω 2 := fun h' => (mem_sdiff.1 h').2 h
      have e5 : v ∉ ω 0 := fun h' => F.nn (a := 0) (b := 2) (by decide) h' h
      rw [ite_eq_right e2, ite_eq_left e3, ite_eq_right e5, ite_eq_left h]
      have := h1 h
      have := h3 h
      split_ifs <;> linarith [hpow0 (k - 1)]
    · have e1 : ¬ v ∉ s233_D t ω ∪ s233_E t ω := not_not.2 (F.s3 h)
      have e2 : ¬ v ∉ ω 1 ∪ ω 2 ∪ ω 3 := not_not.2 (mem_union_right _ h)
      have e3 : ¬ v ∉ univ \ ω 2 := not_not.2 (mem_sdiff.2 ⟨mem_univ _, fun h' =>
        F.nn (a := 2) (b := 3) (by decide) h' h⟩)
      have e4 : v ∉ ω 2 := fun h' => F.nn (a := 2) (b := 3) (by decide) h' h
      have e5 : v ∉ ω 0 := fun h' => F.nn (a := 0) (b := 3) (by decide) h' h
      rw [ite_eq_right e1, ite_eq_right e2, ite_eq_right e3, ite_eq_right e5, ite_eq_right e4]
      linarith
  calc ∑ v ∈ (s233_specZ t ω).U, ∑ r ∈ (s233_specZ t ω).act v,
        (1 / 2 : ℝ) ^ (((s233_specZ t ω).req r).H v \
          ((s233_specZ t ω).Pos ∪ (s233_specZ t ω).Neg)).card
      ≤ ∑ v ∈ s062U ω, g v := Finset.sum_le_sum hterm
    _ ≤ ∑ v : Fin n, g v :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => by
          rw [hg]; dsimp only; split_ifs <;> positivity
    _ = (ω 0).card * (1 / 2 : ℝ) ^ m + 2 * (1 / 2 : ℝ) ^ (k - 1) := by
        rw [hg]
        simp only [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul, F.c2, Nat.cast_one, one_mul]
    _ ≤ _ := by
        have : ((ω 0).card : ℝ) ≤ k := by exact_mod_cast hk0
        have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by positivity
        nlinarith

/-- **The probability of the event of `Z`, from below.** -/
theorem s233_pr_specZ_ge (hk : 1 ≤ k) (F : s233_Facts t k m ω) :
    s233_pi t n k m * (1 - (1 / 2 : ℝ) ^ m) ^ (n - (k + m + 1)) *
        (1 - (k * (1 / 2 : ℝ) ^ m + 2 * (1 / 2 : ℝ) ^ (k - 1))) ≤
      pr (1 / 2) (s233_specZ t ω).Holds := by
  have h := gsm_pr_holds_ge (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (s233_specZ t ω)
    F.validZ
  rw [s233_pr_coreZ F] at h
  refine le_trans (mul_le_mul_of_nonneg_left ?_ ?_) h
  · have := s233_inside_le hk F
    linarith
  · have := s233_pi_nonneg (t := t) (n := n) (m := m) hk
    have h1 : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ m := by
      have : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    positivity

end prob

/-! ## A good configuration realises the type -/

/-- The type: `ψ₁` for `t = false`, `ψ₂` for `t = true`. -/
def s233_psi (t : Bool) : Modal.S236.T3 := if t then psi2 else psi1

open Modal.S236 Modal.S228 in
/-- **Lemma 1 applied**: on the event of `Z` and `H`, the point `r` has the type `ψ₁` (resp.
`ψ₂`) under the valuation true exactly on `D`. -/
theorem s233_realises {t : Bool} {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    {ω : Fin 4 → Finset (Fin n)} (hω : ω ∈ s062Cfg n (s233_sz t k m))
    {x : Fin n × Fin n → Bool} (h : (s233_specZ t ω).Holds x)
    (hH : HH (fun u v : Fin n => x (u, v) = true)) :
    ∃ V : ℕ → Set (Fin n), ∃ w, tp3 (fun u v : Fin n => x (u, v) = true) V w = s233_psi t := by
  classical
  have F := s233_facts hk hm hω
  obtain ⟨⟨hpos, hneg⟩, hreq⟩ := h
  obtain ⟨r, hr⟩ := card_eq_one.1 F.c2
  obtain ⟨y, hy⟩ := card_eq_one.1 F.c3
  obtain ⟨d0, hd0⟩ : (s233_D t ω).Nonempty := card_pos.1 (by rw [F.cD]; exact hk)
  have hr2 : r ∈ ω 2 := by rw [hr]; exact mem_singleton_self _
  have hy3 : y ∈ ω 3 := by rw [hy]; exact mem_singleton_self _
  have hneg' : ∀ a b, (a, b) ∈ s233_Neg t ω → ¬ x (a, b) = true := fun a b hab => by
    rw [hneg _ hab]; exact Bool.false_ne_true
  have hUD : ∀ a ∈ s233_D t ω ∪ s233_E t ω, ∀ d ∈ s233_D t ω, ¬ x (a, d) = true :=
    fun a ha d hd => hneg' a d (s233_UD_neg ha hd)
  -- the requirements
  have hsee0 : ∀ v, v ∉ s233_D t ω ∪ s233_E t ω → ∃ d ∈ s233_D t ω, x (v, d) = true := by
    intro v hv
    obtain ⟨i, hi, hx⟩ := hreq v (0 : Fin 3) (mem_filter.2 ⟨mem_univ _, hv⟩)
    have hi' : i ∈ ({v} : Finset (Fin n)) ×ˢ s233_D t ω := hi
    obtain ⟨hi1, hi2⟩ := mem_product.1 hi'
    rw [mem_singleton] at hi1
    exact ⟨i.2, hi2, by rw [← hi1]; exact hx⟩
  have hsee1 : ∀ v, v ∉ ω 1 ∪ ω 2 ∪ ω 3 → ∃ e ∈ s233_E t ω, x (v, e) = true := by
    intro v hv
    obtain ⟨i, hi, hx⟩ := hreq v (1 : Fin 3) (mem_filter.2 ⟨mem_univ _, hv⟩)
    have hi' : i ∈ ({v} : Finset (Fin n)) ×ˢ s233_E t ω := hi
    obtain ⟨hi1, hi2⟩ := mem_product.1 hi'
    rw [mem_singleton] at hi1
    exact ⟨i.2, hi2, by rw [← hi1]; exact hx⟩
  have hsee2 : ∃ a ∈ ω 0, x (r, a) = true := by
    have hv : r ∉ univ \ ω 2 := fun h => (mem_sdiff.1 h).2 hr2
    obtain ⟨i, hi, hx⟩ := hreq r (2 : Fin 3) (mem_filter.2 ⟨mem_univ _, hv⟩)
    have hi' : i ∈ ({r} : Finset (Fin n)) ×ˢ ω 0 := hi
    obtain ⟨hi1, hi2⟩ := mem_product.1 hi'
    rw [mem_singleton] at hi1
    exact ⟨i.2, hi2, by rw [← hi1]; exact hx⟩
  -- `E` is the set of the points outside `D` without an arrow into `D`
  have hinE : ∀ v, (v ∉ (↑(s233_D t ω) : Set (Fin n)) ∧
      ∀ d ∈ (↑(s233_D t ω) : Set (Fin n)), ¬ x (v, d) = true) → v ∈ s233_E t ω := by
    rintro v ⟨hvD, hvno⟩
    by_contra hvE
    have hvDE : v ∉ s233_D t ω ∪ s233_E t ω := by
      rw [mem_union]; rintro (h | h)
      · exact hvD (mem_coe.2 h)
      · exact hvE h
    obtain ⟨d, hd, hx⟩ := hsee0 v hvDE
    exact hvno d (mem_coe.2 hd) hx
  have hEin : ∀ v ∈ s233_E t ω, v ∉ (↑(s233_D t ω) : Set (Fin n)) ∧
      ∀ d ∈ (↑(s233_D t ω) : Set (Fin n)), ¬ x (v, d) = true := fun v hv =>
    ⟨fun h => F.nDE (mem_coe.1 h) hv, fun d hd => hUD v (mem_union_right _ hv) d (mem_coe.1 hd)⟩
  have hrDE : r ∉ s233_D t ω ∪ s233_E t ω := fun h => F.n2 hr2 h
  have hrD : r ∉ (↑(s233_D t ω) : Set (Fin n)) := fun h => hrDE (mem_union_left _ (mem_coe.1 h))
  have hrr : ¬ x (r, r) = true := hneg' r r (s233_r_neg hr2 (mem_union_right _ hr2))
  have hry : x (r, y) = true := hpos (r, y) (mem_product.2 ⟨hr2, hy3⟩)
  have C1 : ∀ u ∈ (↑(s233_D t ω) : Set (Fin n)), ∀ v ∈ (↑(s233_D t ω) : Set (Fin n)),
      ¬ x (u, v) = true := fun u hu v hv =>
    hUD u (mem_union_left _ (mem_coe.1 hu)) v (mem_coe.1 hv)
  -- (C5): the successors of `r` outside `D ∪ E` see `E`
  have C5 : ∀ v, (v ∉ (↑(s233_D t ω) : Set (Fin n)) ∧ ¬ (v ∉ (↑(s233_D t ω) : Set (Fin n)) ∧
      ∀ d ∈ (↑(s233_D t ω) : Set (Fin n)), ¬ x (v, d) = true)) → x (r, v) = true →
      ∃ w, x (v, w) = true ∧ (w ∉ (↑(s233_D t ω) : Set (Fin n)) ∧
        ∀ d ∈ (↑(s233_D t ω) : Set (Fin n)), ¬ x (w, d) = true) := by
    rintro v ⟨hvD, hvnE⟩ hrv
    have hvE : v ∉ s233_E t ω := fun h => hvnE (hEin v h)
    have hv123 : v ∉ ω 1 ∪ ω 2 ∪ ω 3 := by
      intro h
      rcases mem_union.1 h with h | h
      · rcases mem_union.1 h with h | h
        · exact hvE (F.s1 h)
        · rw [hr, mem_singleton] at h; subst h; exact hrr hrv
      · rcases mem_union.1 (F.s3 h) with h | h
        · exact hvD (mem_coe.2 h)
        · exact hvE h
    obtain ⟨w, hwE, hx⟩ := hsee1 v hv123
    exact ⟨w, hx, hEin w hwE⟩
  -- (G)
  have G : ∀ v, ∃ w, x (v, w) = true ∧ (w ∉ (↑(s233_D t ω) : Set (Fin n)) ∧
      ¬ (w ∉ (↑(s233_D t ω) : Set (Fin n)) ∧
        ∀ d ∈ (↑(s233_D t ω) : Set (Fin n)), ¬ x (w, d) = true)) := by
    intro v
    obtain ⟨w, hvw, hwd⟩ := hH v d0
    have hwD : w ∉ (↑(s233_D t ω) : Set (Fin n)) := fun h =>
      hUD w (mem_union_left _ (mem_coe.1 h)) d0 hd0 hwd
    exact ⟨w, hvw, hwD, fun h => h.2 d0 (mem_coe.2 hd0) hwd⟩
  have ht3 := F.t3
  refine ⟨fun _ => ↑(s233_D t ω), r, ?_⟩
  cases t
  · -- `ψ₁`
    simp only [Bool.false_eq_true, ite_false] at ht3
    have hyE : y ∈ s233_E false ω := ht3 hy3
    refine S233_lemma1₁ (↑(s233_D false ω)) r y hrD C1 ⟨hEin y hyE, ?_⟩ hry ?_ C5 ?_ G
    · obtain ⟨d, hd, hx⟩ := hsee0 r hrDE
      exact ⟨d, mem_coe.2 hd, hx⟩
    · intro v hv hrv w hvw hw
      have hvE := hinE v hv
      rcases F.E_cases hvE with h | h
      · exact hneg' r v (s233_r_neg hr2 (mem_union_left _ h)) hrv
      · exact hneg' v w (s233_y_neg h (hinE w hw)) hvw
    · intro v hv hrv
      have hv' := mem_coe.1 hv
      have hv123 : v ∉ ω 1 ∪ ω 2 ∪ ω 3 := by
        intro h
        rcases mem_union.1 h with h | h
        · rcases mem_union.1 h with h | h
          · exact F.nDE hv' (F.s1 h)
          · exact hrDE (mem_union_left _ (by rw [hr, mem_singleton] at h; rw [← h]; exact hv'))
        · exact F.nDE hv' (ht3 h)
      obtain ⟨w, hwE, hx⟩ := hsee1 v hv123
      exact ⟨w, hx, hEin w hwE⟩
  · -- `ψ₂`
    simp only [ite_true] at ht3
    have hyD : y ∈ s233_D true ω := ht3 hy3
    refine S233_lemma1₂ (↑(s233_D true ω)) r y hrD (mem_coe.2 hyD) C1 hry ⟨?_, ?_⟩ C5 ?_ G
    · intro w hyw hw
      exact hneg' y w (s233_y_neg hy3 (hinE w hw)) hyw
    · intro w hrw hw
      rcases F.E_cases (hinE w hw) with h | h
      · exact hneg' r w (s233_r_neg hr2 (mem_union_left _ h)) hrw
      · exact F.nDE (ht3 h) (hinE w hw)
    · obtain ⟨a, ha, hx⟩ := hsee2
      have ha123 : a ∉ ω 1 ∪ ω 2 ∪ ω 3 := by
        intro h
        rcases mem_union.1 h with h | h
        · rcases mem_union.1 h with h | h
          · exact F.nn (a := 0) (b := 1) (by decide) ha h
          · exact F.nn (a := 0) (b := 2) (by decide) ha h
        · exact F.nn (a := 0) (b := 3) (by decide) ha h
      obtain ⟨w, hwE, hxw⟩ := hsee1 a ha123
      exact ⟨a, mem_coe.2 (F.s0 ha), hx, w, hxw, hEin w hwE⟩

end Modal.S233
