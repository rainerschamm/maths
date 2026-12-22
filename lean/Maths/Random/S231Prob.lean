import Maths.Random.S232Prob

/-!
# S228(a), (b) for the siblings `τ₂'`, `τ₂''` (for Theorem 231, monograph Theorem 14.40)

Source: `thesis/statements/228-three-types-with-a-bounded-first-moment.md`, parts (a), (b), for
the two types that `Maths/Random/S228Prob.lean` leaves out. Types as there:
`A = (0,{g₀,d₁,e₀})`, `B₀ = (0,{g₀})`, `B₁ = (1,{g₀})`,

  `τ₂' = (0,{A,B₁})` (`tau2'`), `τ₂'' = (1,{A,B₀})` (`tau2''`).

`D` is the set of the points of colour 1, `E` (`InE`) the set of the points of colour 0 without
an arrow into `D`, `H` (`HH`) the event of Theorem 228.

* `s231_structure'`, `s231_structure''`: the structure lemmas, exactly the book's lists.
* `s231_pr_Ev'`, `s231_pr_Ev''`: the exact probabilities of the book's events for fixed
  `(D, r, y)` and a fixed set `E` (`E = S` for `τ₂'`, `E = S ∪ {y}` for `τ₂''`).
* `s231_union'`, `s231_union''`: `p_n(τ) ≤ n² (3/4)^{n-2} + ∑_{k=1}^n ∑_m e^τ_{k,m}(n)` with the
  book's summands: `s231_e' n k m` is `e^{τ₂'}_{k,m}` (`m = |E| ≥ 0`), and `s231_e'' n k j` is
  `e^{τ₂''}_{k,m}` at `m = j + 1` (`j = |E \ {y}|`).

The proofs follow `Maths/Random/S228Prob.lean` and `Maths/Random/S232Prob.lean` (blocks of arrows
by vertex).
-/

namespace Modal.S231

open Modal.S236 Modal.S228 Modal.S232 Modal.Random Finset

/-! ## (a) The structure lemmas -/

section structure231

variable {W : Type*} {R : W → W → Prop} {V : ℕ → Set W}

/-- On `H`, if the successors of `r` have 2-types among the five of `s232_five`, the points of
colour 1 are independent. -/
lemma s231_indep (hH : HH R) {r : W} (hsub : ∀ v, R r v → tp2 R V v ∈ s232_five) :
    ∀ u v, col V u = true → col V v = true → ¬ R u v := by
  intro u v hu hv huv
  obtain ⟨w, hrw, hwu⟩ := hH r u
  have hud : tp1 R V u = d1 := by
    rcases s232_seen (hsub w hrw) (succ_tp1_mem (V := V) hwu) with h | h | h
    · rw [col_of_tp1 h] at hu; exact absurd hu (by simp [g0])
    · exact h
    · rw [col_of_tp1 h] at hu; exact absurd hu (by simp [e0])
  have := succ_col_mem (V := V) huv
  rw [hud, hv] at this
  simp [d1] at this

/-- **S228(a) for `τ₂'`**: `D ≠ ∅` is independent; `r ∉ D ∪ E`, `r ↛ r`, and `r` has no arrow
into `E`; some `y ∈ D` has `r → y`; every successor of `r` in `D` has no arrow into `E`; every
successor of `r` outside `D ∪ E` has an arrow into `E`. -/
theorem s231_structure' (hH : HH R) {r : W} (hr : tp3 R V r = tau2') :
    (∃ u, col V u = true) ∧
    (∀ u v, col V u = true → col V v = true → ¬ R u v) ∧
    (col V r = false ∧ ¬ InE R V r ∧ ¬ R r r ∧ ∀ w, R r w → ¬ InE R V w) ∧
    (∃ y, R r y ∧ col V y = true) ∧
    (∀ v, R r v → col V v = true → ∀ w, R v w → ¬ InE R V w) ∧
    (∀ v, R r v → col V v = false → ¬ InE R V v → ∃ w, R v w ∧ InE R V w) := by
  have hcases : ∀ v, R r v → tp2 R V v = tA ∨ tp2 R V v = tB1 := fun v hv => by
    have := succ_tp2_mem (V := V) hv
    rw [hr] at this
    simpa [tau2'] using this
  have hsub : ∀ v, R r v → tp2 R V v ∈ s232_five := fun v hv => by
    rcases hcases v hv with h | h <;> rw [h] <;> simp [s232_five]
  have hyB : tB1 ∈ (tp3 R V r).2 := by rw [hr]; simp [tau2']
  obtain ⟨y, hry, hy⟩ := (mem_tp3 r tB1).1 hyB
  obtain ⟨hyc, -⟩ := s232_of_tB1 hy
  have hrc : col V r = false := by
    have : (tp3 R V r).1 = col V r := rfl
    rw [← this, hr]; rfl
  have hrE : ∀ w, R r w → ¬ InE R V w := by
    intro w hrw hw
    rcases hcases w hrw with h | h
    · obtain ⟨⟨w', hww', hw'⟩, -⟩ := of_tA h
      rw [hw.2 w' hww'] at hw'; exact Bool.false_ne_true hw'
    · have := (s232_of_tB1 h).1
      rw [hw.1] at this; exact Bool.false_ne_true this
  refine ⟨⟨y, hyc⟩, s231_indep hH hsub, ⟨hrc, ?_, ?_, hrE⟩, ⟨y, hry, hyc⟩, ?_, ?_⟩
  · intro h
    have := h.2 y hry
    rw [hyc] at this; exact Bool.false_ne_true this.symm
  · intro hrr
    rcases hcases r hrr with h | h
    · obtain ⟨-, w, hrw, hw⟩ := of_tA h
      exact hrE w hrw hw
    · have := (s232_of_tB1 h).1
      rw [hrc] at this; exact Bool.false_ne_true this
  · intro v hrv hcv
    rcases hcases v hrv with h | h
    · rw [col_of_tp2 h] at hcv; exact absurd hcv (by simp [tA])
    · exact (s232_of_tB1 h).2
  · intro v hrv hcv hvE
    rcases hcases v hrv with h | h
    · exact (of_tA h).2
    · rw [(s232_of_tB1 h).1] at hcv; exact absurd hcv (by simp)

/-- **S228(a) for `τ₂''`**: `r ∈ D`, `D` is independent; some `y ∈ E` has `r → y` and no arrow
into `E`; every successor of `r` in `E` has no arrow into `E`; every successor of `r` outside
`D ∪ E` has an arrow into `E`. -/
theorem s231_structure'' (hH : HH R) {r : W} (hr : tp3 R V r = tau2'') :
    col V r = true ∧
    (∀ u v, col V u = true → col V v = true → ¬ R u v) ∧
    (∃ y, R r y ∧ InE R V y ∧ ∀ w, R y w → ¬ InE R V w) ∧
    (∀ v, R r v → InE R V v → ∀ w, R v w → ¬ InE R V w) ∧
    (∀ v, R r v → col V v = false → ¬ InE R V v → ∃ w, R v w ∧ InE R V w) := by
  have hcases : ∀ v, R r v → tp2 R V v = tA ∨ tp2 R V v = tB0 := fun v hv => by
    have := succ_tp2_mem (V := V) hv
    rw [hr] at this
    simpa [tau2''] using this
  have hsub : ∀ v, R r v → tp2 R V v ∈ s232_five := fun v hv => by
    rcases hcases v hv with h | h <;> rw [h] <;> simp [s232_five]
  have hyB : tB0 ∈ (tp3 R V r).2 := by rw [hr]; simp [tau2'']
  obtain ⟨y, hry, hy⟩ := (mem_tp3 r tB0).1 hyB
  have hrc : col V r = true := by
    have : (tp3 R V r).1 = col V r := rfl
    rw [← this, hr]; rfl
  refine ⟨hrc, s231_indep hH hsub, ⟨y, hry, of_tB0 hy⟩, ?_, ?_⟩
  · intro v hrv hvE
    rcases hcases v hrv with h | h
    · obtain ⟨⟨w, hvw, hw⟩, -⟩ := of_tA h
      rw [hvE.2 w hvw] at hw; exact absurd hw (by simp)
    · exact (of_tB0 h).2
  · intro v hrv _ hvE
    rcases hcases v hrv with h | h
    · exact (of_tA h).2
    · exact absurd (of_tB0 h).1 hvE

end structure231

/-! ## (b) The conditions at one point -/

variable {n : ℕ}

/-- The arrows of the conditions at `v`: `r → v` and the arrows from `v` into `X`. -/
def s231_blk (X : Finset (Fin n)) (r v : Fin n) : Finset (Fin n × Fin n) :=
  insert (r, v) (({v} : Finset (Fin n)) ×ˢ X)

/-- `r → v`, and `v` has no arrow into `D` and none into `F`. -/
def s231_Cy (D F : Finset (Fin n)) (r v : Fin n) (x : Fin n × Fin n → Bool) : Prop :=
  (∀ i ∈ ({(r, v)} : Finset (Fin n × Fin n)), x i = true) ∧
    (∀ i ∈ ({v} : Finset (Fin n)) ×ˢ D, x i = false) ∧
    ∀ i ∈ ({v} : Finset (Fin n)) ×ˢ F, x i = false

/-- `v` has no arrow into `D`, and `r ↛ v` or `v` has no arrow into `F`. -/
def s231_CZ (D F : Finset (Fin n)) (r v : Fin n) (x : Fin n × Fin n → Bool) : Prop :=
  (∀ i ∈ ({v} : Finset (Fin n)) ×ˢ D, x i = false) ∧
    ((∀ i ∈ ({(r, v)} : Finset (Fin n × Fin n)), x i = false) ∨
      ∀ i ∈ ({v} : Finset (Fin n)) ×ˢ F, x i = false)

/-- `v` has an arrow into `D`, and `r ↛ v` or `v` has an arrow into `F`. -/
def s231_CT (D F : Finset (Fin n)) (r v : Fin n) (x : Fin n × Fin n → Bool) : Prop :=
  (∃ i ∈ ({v} : Finset (Fin n)) ×ˢ D, x i = true) ∧
    ((∀ i ∈ ({(r, v)} : Finset (Fin n × Fin n)), x i = false) ∨
      ∃ i ∈ ({v} : Finset (Fin n)) ×ˢ F, x i = true)

section point

variable {D F X : Finset (Fin n)} {r : Fin n}

lemma s231_blk_disj {v v' : Fin n} (h : v ≠ v') (hv : v ≠ r) (hv' : v' ≠ r) :
    Disjoint (↑(s231_blk X r v) : Set (Fin n × Fin n)) ↑(s231_blk X r v') := by
  rw [Finset.disjoint_coe, Finset.disjoint_left]
  rintro ⟨u, w⟩ h1 h2
  simp only [s231_blk, Finset.mem_insert, Finset.mem_product, Finset.mem_singleton,
    Prod.mk.injEq] at h1 h2
  rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, -⟩ <;> rcases h2 with ⟨h3, h4⟩ | ⟨h3, -⟩
  · exact h h4
  · exact hv' h3.symm
  · exact hv h3
  · exact h h3

/-- A block and the row of another point. -/
lemma s231_blk_row {v v' : Fin n} {Y : Finset (Fin n)} (h : v ≠ v') (hv' : v' ≠ r) :
    Disjoint (↑(s231_blk X r v) : Set (Fin n × Fin n)) ↑(({v'} : Finset (Fin n)) ×ˢ Y) := by
  rw [Finset.disjoint_coe, Finset.disjoint_left]
  rintro ⟨u, w⟩ h1 h2
  simp only [s231_blk, Finset.mem_insert, Finset.mem_product, Finset.mem_singleton,
    Prod.mk.injEq] at h1 h2
  rcases h1 with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact hv' h2.1.symm
  · exact h h2.1

/-- A block and the row of `r` into a set that does not contain the point. -/
lemma s231_blk_rowr {v : Fin n} {Y : Finset (Fin n)} (hv : v ≠ r) (hvY : v ∉ Y) :
    Disjoint (↑(s231_blk X r v) : Set (Fin n × Fin n)) ↑(({r} : Finset (Fin n)) ×ˢ Y) := by
  rw [Finset.disjoint_coe, Finset.disjoint_left]
  rintro ⟨u, w⟩ h1 h2
  simp only [s231_blk, Finset.mem_insert, Finset.mem_product, Finset.mem_singleton,
    Prod.mk.injEq] at h1 h2
  rcases h1 with ⟨-, rfl⟩ | ⟨rfl, -⟩
  · exact hvY h2.2
  · exact hv h2.1

/-- A block of a point outside `D` and the arrows inside `D`. -/
lemma s231_blk_DD {v : Fin n} (hv : v ∉ D) :
    Disjoint (↑(D ×ˢ D) : Set (Fin n × Fin n)) ↑(s231_blk X r v) := by
  rw [Finset.disjoint_coe, Finset.disjoint_left]
  rintro ⟨u, w⟩ h1 h2
  simp only [s231_blk, Finset.mem_insert, Finset.mem_product, Finset.mem_singleton,
    Prod.mk.injEq] at h1 h2
  rcases h2 with ⟨-, rfl⟩ | ⟨rfl, -⟩
  · exact hv h1.2
  · exact hv h1.1

/-- The rows of two different points. -/
lemma s231_row_row {v v' : Fin n} {Y Y' : Finset (Fin n)} (h : v ≠ v') :
    Disjoint (↑(({v} : Finset (Fin n)) ×ˢ Y) : Set (Fin n × Fin n))
      ↑(({v'} : Finset (Fin n)) ×ˢ Y') := by
  rw [Finset.disjoint_coe, Finset.disjoint_left]
  rintro ⟨u, w⟩ h1 h2
  simp only [Finset.mem_product, Finset.mem_singleton] at h1 h2
  exact h (h1.1.symm.trans h2.1)

lemma s231_sub1 (v : Fin n) : (↑({(r, v)} : Finset (Fin n × Fin n)) : Set (Fin n × Fin n)) ⊆
    ↑(s231_blk (D ∪ F) r v) := by
  intro i hi
  simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hi
  simp [s231_blk, hi]

lemma s231_sub2 (v : Fin n) : (↑(({v} : Finset (Fin n)) ×ˢ D) : Set (Fin n × Fin n)) ⊆
    ↑(s231_blk (D ∪ F) r v) := by
  rintro ⟨u, w⟩ hi
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_singleton] at hi
  simp only [s231_blk, Finset.mem_coe, Finset.mem_insert, Finset.mem_product,
    Finset.mem_singleton, Finset.mem_union]
  exact Or.inr ⟨hi.1, Or.inl hi.2⟩

lemma s231_sub3 (v : Fin n) : (↑(({v} : Finset (Fin n)) ×ˢ F) : Set (Fin n × Fin n)) ⊆
    ↑(s231_blk (D ∪ F) r v) := by
  rintro ⟨u, w⟩ hi
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_singleton] at hi
  simp only [s231_blk, Finset.mem_coe, Finset.mem_insert, Finset.mem_product,
    Finset.mem_singleton, Finset.mem_union]
  exact Or.inr ⟨hi.1, Or.inr hi.2⟩

lemma s231_d12 {v : Fin n} {Y : Finset (Fin n)} (hv : v ≠ r) :
    Disjoint (↑({(r, v)} : Finset (Fin n × Fin n)) : Set (Fin n × Fin n))
      ↑(({v} : Finset (Fin n)) ×ˢ Y) := by
  rw [Finset.disjoint_coe, Finset.disjoint_left]
  rintro ⟨u, w⟩ h1 h2
  simp only [Finset.mem_singleton, Finset.mem_product, Prod.mk.injEq] at h1 h2
  exact hv (h2.1.symm.trans h1.1)

lemma s231_d23 (v : Fin n) (hDF : Disjoint D F) :
    Disjoint (↑(({v} : Finset (Fin n)) ×ˢ D) : Set (Fin n × Fin n))
      ↑(({v} : Finset (Fin n)) ×ˢ F) := by
  rw [Finset.disjoint_coe, Finset.disjoint_left]
  rintro ⟨u, w⟩ h1 h2
  simp only [Finset.mem_product] at h1 h2
  exact Finset.disjoint_left.1 hDF h1.2 h2.2

lemma s231_dep_Cy (v : Fin n) :
    Modal.Random.DependsOn (s231_Cy D F r v) ↑(s231_blk (D ∪ F) r v) :=
  ((Modal.S217.dep_allEq _ _).and ((Modal.S217.dep_allEq _ _).and
    (Modal.S217.dep_allEq _ _))).mono
    (Set.union_subset (s231_sub1 v) (Set.union_subset (s231_sub2 v) (s231_sub3 v)))

lemma s231_dep_CZ (v : Fin n) :
    Modal.Random.DependsOn (s231_CZ D F r v) ↑(s231_blk (D ∪ F) r v) :=
  ((Modal.S217.dep_allEq _ _).and (s228_dep_or (Modal.S217.dep_allEq _ _)
    (Modal.S217.dep_allEq _ _))).mono (Set.union_subset (s231_sub2 v)
      (Set.union_subset (s231_sub1 v) (s231_sub3 v)))

lemma s231_dep_CT (v : Fin n) :
    Modal.Random.DependsOn (s231_CT D F r v) ↑(s231_blk (D ∪ F) r v) :=
  ((Modal.S217.dep_someTrue _).and (s228_dep_or (Modal.S217.dep_allEq _ _)
    (Modal.S217.dep_someTrue _))).mono
    (Set.union_subset (s231_sub2 v) (Set.union_subset (s231_sub1 v) (s231_sub3 v)))

lemma s231_pr_Cy {v : Fin n} (hv : v ≠ r) (hDF : Disjoint D F) :
    pr (1 / 2) (s231_Cy D F r v) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ D.card *
      (1 / 2 : ℝ) ^ F.card := by
  unfold s231_Cy
  rw [pr_and (Modal.S217.dep_allEq _ _) ((Modal.S217.dep_allEq _ _).and
    (Modal.S217.dep_allEq _ _)) (by
      rw [Set.disjoint_union_right]; exact ⟨s231_d12 hv, s231_d12 hv⟩)]
  rw [pr_and (Modal.S217.dep_allEq _ _) (Modal.S217.dep_allEq _ _) (s231_d23 v hDF)]
  rw [pr_allTrue, pr_allFalse, pr_allFalse]
  simp only [Finset.card_singleton, Finset.card_product, one_mul, Modal.S228.half_sub, pow_one]
  ring

lemma s231_pr_CZ {v : Fin n} (hv : v ≠ r) (hDF : Disjoint D F) :
    pr (1 / 2) (s231_CZ D F r v) = (1 / 2 : ℝ) ^ D.card *
      ((1 + (1 / 2 : ℝ) ^ F.card) / 2) := by
  unfold s231_CZ
  rw [pr_and (Modal.S217.dep_allEq _ _) (s228_dep_or (Modal.S217.dep_allEq _ _)
    (Modal.S217.dep_allEq _ _)) (by
      rw [Set.disjoint_union_right]; exact ⟨(s231_d12 hv).symm, s231_d23 v hDF⟩)]
  rw [s228_pr_or (Modal.S217.dep_allEq _ _) (Modal.S217.dep_allEq _ _) (s231_d12 hv)]
  rw [pr_allFalse, pr_allFalse, pr_allFalse]
  simp only [Finset.card_singleton, Finset.card_product, one_mul, Modal.S228.half_sub, pow_one]
  ring

lemma s231_pr_CT {v : Fin n} (hv : v ≠ r) (hDF : Disjoint D F) :
    pr (1 / 2) (s231_CT D F r v) = (1 - (1 / 2 : ℝ) ^ D.card) *
      (1 - (1 / 2 : ℝ) ^ (F.card + 1)) := by
  unfold s231_CT
  rw [pr_and (Modal.S217.dep_someTrue _) (s228_dep_or (Modal.S217.dep_allEq _ _)
    (Modal.S217.dep_someTrue _)) (by
      rw [Set.disjoint_union_right]; exact ⟨(s231_d12 hv).symm, s231_d23 v hDF⟩)]
  rw [s228_pr_or (Modal.S217.dep_allEq _ _) (Modal.S217.dep_someTrue _) (s231_d12 hv)]
  rw [pr_someTrue, pr_allFalse, pr_someTrue]
  simp only [Finset.card_singleton, Finset.card_product, one_mul, Modal.S228.half_sub, pow_one]
  ring

end point

/-! ## (b) The events and their probabilities -/

/-- The points outside `D ∪ {q}`. -/
def s231_Rst (D : Finset (Fin n)) (q : Fin n) : Finset (Fin n) := univ \ insert q D

lemma s231_mem_Rst {D : Finset (Fin n)} {q v : Fin n} : v ∈ s231_Rst D q ↔ v ≠ q ∧ v ∉ D := by
  simp [s231_Rst]

lemma s231_card_Rst {D : Finset (Fin n)} {q : Fin n} (hq : q ∉ D) :
    (s231_Rst D q).card = n - D.card - 1 := by
  unfold s231_Rst
  rw [Finset.card_sdiff, Finset.card_univ, Fintype.card_fin, Finset.inter_univ,
    Finset.card_insert_of_notMem hq]
  omega

/-- The event of `τ₂'` for `(D, y, r)` (`y ∈ D`, `r ∉ D`) and `E = S`: `r → y`, `y` has no
arrow into `D ∪ E`; every other `d ∈ D` has no arrow into `D`, and `r ↛ d` or `d` has no arrow
into `E`; `r ↛ r` and `r` has no arrow into `E`; the points of `E` have no arrow into `D`;
every other point has an arrow into `D`, and `r ↛ v` or `v` has an arrow into `E`. -/
def s231_Ev' (D S : Finset (Fin n)) (y r : Fin n) (x : Fin n × Fin n → Bool) : Prop :=
  s231_Cy D S r y x ∧ (∀ d ∈ D.erase y, s231_CZ D S r d x) ∧
    (∀ i ∈ ({r} : Finset (Fin n)) ×ˢ insert r S, x i = false) ∧
    (∀ v ∈ S, ∀ i ∈ ({v} : Finset (Fin n)) ×ˢ D, x i = false) ∧
    ∀ v ∈ s231_Rst D r \ S, s231_CT D S r v x

/-- The event of `τ₂''` for `(D, r, y)` (`r ∈ D`, `y ∉ D`) and `E = S ∪ {y}`: no arrow inside
`D`; `r → y`, `y` has no arrow into `D ∪ E`; every other `v ∈ E` has no arrow into `D`, and
`r ↛ v` or `v` has no arrow into `E`; every other point has an arrow into `D`, and `r ↛ v` or
`v` has an arrow into `E`. -/
def s231_Ev'' (D S : Finset (Fin n)) (r y : Fin n) (x : Fin n × Fin n → Bool) : Prop :=
  (∀ i ∈ D ×ˢ D, x i = false) ∧ s231_Cy D (insert y S) r y x ∧
    (∀ v ∈ S, s231_CZ D (insert y S) r v x) ∧
    ∀ v ∈ s231_Rst D y \ S, s231_CT D (insert y S) r v x

/-- The probability of the event of `τ₂'`, as a function of `k = |D|` and `m = |E|`. -/
noncomputable def s231_f' (n k m : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (k ^ 2 + 2) * ((1 + (1 / 2 : ℝ) ^ m) / 2) ^ (k - 1) * (1 / 4 : ℝ) ^ m *
    (1 / 2 : ℝ) ^ (k * m) * (1 - (1 / 2 : ℝ) ^ k) ^ (n - k - 1 - m) *
    (1 - (1 / 2 : ℝ) ^ (m + 1)) ^ (n - k - 1 - m)

/-- The probability of the event of `τ₂''`, as a function of `k = |D|` and `j = |E| - 1`. -/
noncomputable def s231_f'' (n k j : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (k ^ 2 + k + 1) * (1 / 2 : ℝ) ^ (j + 1) *
    ((1 + (1 / 2 : ℝ) ^ (j + 1)) / 2) ^ j * (1 / 2 : ℝ) ^ (k * j) *
    (1 - (1 / 2 : ℝ) ^ k) ^ (n - k - 1 - j) * (1 - (1 / 2 : ℝ) ^ (j + 2)) ^ (n - k - 1 - j)

section probs

variable {D S : Finset (Fin n)} {r y : Fin n}

/-- **The probability of the event of `τ₂'`.** -/
lemma s231_pr_Ev' (hy : y ∈ D) (hr : r ∉ D) (hS : S ⊆ s231_Rst D r) :
    pr (1 / 2) (s231_Ev' D S y r) = s231_f' n D.card S.card := by
  classical
  have hSD : ∀ v ∈ S, v ∉ D := fun v hv => (s231_mem_Rst.1 (hS hv)).2
  have hSr : ∀ v ∈ S, v ≠ r := fun v hv => (s231_mem_Rst.1 (hS hv)).1
  have hrS : r ∉ S := fun h => hSr r h rfl
  have hDS : Disjoint D S := Finset.disjoint_left.2 fun v hv hv' => hSD v hv' hv
  have hyr : y ≠ r := fun h => hr (h ▸ hy)
  have hyS : y ∉ insert r S := by
    rw [Finset.mem_insert]; rintro (h | h)
    · exact hyr h
    · exact hSD y h hy
  have hDc : ∀ d ∈ D.erase y, d ≠ r ∧ d ≠ y ∧ d ∈ D ∧ d ∉ insert r S := fun d hd => by
    obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hd
    have hdr : d ≠ r := fun h => hr (h ▸ h2)
    refine ⟨hdr, h1, h2, ?_⟩
    rw [Finset.mem_insert]; rintro (h | h)
    · exact hdr h
    · exact hSD d h h2
  have hTp : ∀ v ∈ s231_Rst D r \ S, v ≠ r ∧ v ∉ D ∧ v ∉ S ∧ v ∉ insert r S := fun v hv => by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hv
    obtain ⟨h3, h4⟩ := s231_mem_Rst.1 h1
    refine ⟨h3, h4, h2, ?_⟩
    rw [Finset.mem_insert]; rintro (h | h)
    · exact h3 h
    · exact h2 h
  have hdZ : ∀ d ∈ D.erase y, Modal.Random.DependsOn (s231_CZ D S r d)
      ↑(s231_blk (D ∪ S) r d) := fun d _ => s231_dep_CZ d
  have hdS : ∀ v ∈ S, Modal.Random.DependsOn
      (fun x : Fin n × Fin n → Bool => ∀ i ∈ ({v} : Finset (Fin n)) ×ˢ D, x i = false)
      ↑(({v} : Finset (Fin n)) ×ˢ D) := fun v _ => Modal.S217.dep_allEq _ _
  have hdT : ∀ v ∈ s231_Rst D r \ S, Modal.Random.DependsOn (s231_CT D S r v)
      ↑(s231_blk (D ∪ S) r v) := fun v _ => s231_dep_CT v
  have hFZ := DependsOn.forall_finset (D.erase y) _ _ hdZ
  have hFS := DependsOn.forall_finset S _ _ hdS
  have hFT := DependsOn.forall_finset (s231_Rst D r \ S) _ _ hdT
  have hR : Modal.Random.DependsOn
      (fun x : Fin n × Fin n → Bool => ∀ i ∈ ({r} : Finset (Fin n)) ×ˢ insert r S, x i = false)
      ↑(({r} : Finset (Fin n)) ×ˢ insert r S) := Modal.S217.dep_allEq _ _
  unfold s231_Ev'
  rw [pr_and (s231_dep_Cy y) (hFZ.and (hR.and (hFS.and hFT))) (by
    simp only [Set.disjoint_union_right, Set.disjoint_iUnion₂_right]
    exact ⟨fun d hd => s231_blk_disj (hDc d hd).2.1.symm hyr (hDc d hd).1,
      s231_blk_rowr hyr hyS,
      fun v hv => s231_blk_row (fun h => hSD v hv (h ▸ hy)) (hSr v hv),
      fun v hv => s231_blk_disj (fun h => (hTp v hv).2.1 (h ▸ hy)) hyr (hTp v hv).1⟩)]
  rw [pr_and hFZ (hR.and (hFS.and hFT)) (by
    simp only [Set.disjoint_union_right, Set.disjoint_iUnion₂_right, Set.disjoint_iUnion₂_left]
    exact ⟨fun d hd => s231_blk_rowr (hDc d hd).1 (hDc d hd).2.2.2,
      fun v hv d hd => s231_blk_row (fun h => hSD v hv (h ▸ (hDc d hd).2.2.1)) (hSr v hv),
      fun v hv d hd => s231_blk_disj (fun h => (hTp v hv).2.1 (h ▸ (hDc d hd).2.2.1))
        (hDc d hd).1 (hTp v hv).1⟩)]
  rw [pr_and hR (hFS.and hFT) (by
    simp only [Set.disjoint_union_right, Set.disjoint_iUnion₂_right]
    exact ⟨fun v hv => s231_row_row (hSr v hv).symm,
      fun v hv => (s231_blk_rowr (hTp v hv).1 (hTp v hv).2.2.2).symm⟩)]
  rw [pr_and hFS hFT (by
    simp only [Set.disjoint_iUnion₂_right, Set.disjoint_iUnion₂_left]
    exact fun v' hv' v hv => (s231_blk_row (fun h => (hTp v' hv').2.2.1 (by rw [h]; exact hv))
      (hSr v hv)).symm)]
  rw [pr_forall_finset _ _ _ hdZ (fun d hd d' hd' h =>
      s231_blk_disj h (hDc d hd).1 (hDc d' hd').1),
    pr_forall_finset _ _ _ hdS (fun v _ v' _ h => s231_row_row h),
    pr_forall_finset _ _ _ hdT (fun v hv v' hv' h =>
      s231_blk_disj h (hTp v hv).1 (hTp v' hv').1)]
  rw [s231_pr_Cy hyr hDS,
    Finset.prod_congr rfl (fun d hd => s231_pr_CZ (hDc d hd).1 hDS),
    Finset.prod_congr rfl (fun v hv => s231_pr_CT (hTp v hv).1 hDS), pr_allFalse,
    Finset.prod_congr rfl (fun v _ => pr_allFalse (({v} : Finset (Fin n)) ×ˢ D))]
  simp only [Finset.prod_const, Finset.card_erase_of_mem hy, Finset.card_sdiff_of_subset hS,
    s231_card_Rst hr, Finset.card_product, Finset.card_singleton, one_mul,
    Finset.card_insert_of_notMem hrS, Modal.S228.half_sub, s231_f']
  obtain ⟨k, hk⟩ : ∃ k, D.card = k + 1 := ⟨D.card - 1, by
    have := Finset.card_pos.2 ⟨y, hy⟩; omega⟩
  have h4 : ∀ m : ℕ, (1 / 4 : ℝ) ^ m = (1 / 2) ^ m * (1 / 2) ^ m := fun m => by
    rw [← mul_pow]; norm_num
  rw [hk, show k + 1 - 1 = k by omega, h4]
  simp only [mul_pow]
  ring

/-- **The probability of the event of `τ₂''`.** -/
lemma s231_pr_Ev'' (hr : r ∈ D) (hy : y ∉ D) (hS : S ⊆ s231_Rst D y) :
    pr (1 / 2) (s231_Ev'' D S r y) = s231_f'' n D.card S.card := by
  classical
  have hSD : ∀ v ∈ S, v ∉ D := fun v hv => (s231_mem_Rst.1 (hS hv)).2
  have hSy : ∀ v ∈ S, v ≠ y := fun v hv => (s231_mem_Rst.1 (hS hv)).1
  have hyS : y ∉ S := fun h => hSy y h rfl
  have hDF : Disjoint D (insert y S) := Finset.disjoint_left.2 fun v hv hv' => by
    rcases Finset.mem_insert.1 hv' with h | h
    · exact hy (h ▸ hv)
    · exact hSD v h hv
  have hnr : ∀ v, v ∉ D → v ≠ r := fun v hv h => hv (h ▸ hr)
  have hTp : ∀ v ∈ s231_Rst D y \ S, v ≠ y ∧ v ∉ D ∧ v ∉ S := fun v hv => by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hv
    obtain ⟨h3, h4⟩ := s231_mem_Rst.1 h1
    exact ⟨h3, h4, h2⟩
  have hdS : ∀ v ∈ S, Modal.Random.DependsOn (s231_CZ D (insert y S) r v)
      ↑(s231_blk (D ∪ insert y S) r v) := fun v _ => s231_dep_CZ v
  have hdT : ∀ v ∈ s231_Rst D y \ S, Modal.Random.DependsOn (s231_CT D (insert y S) r v)
      ↑(s231_blk (D ∪ insert y S) r v) := fun v _ => s231_dep_CT v
  have hFS := DependsOn.forall_finset S _ _ hdS
  have hFT := DependsOn.forall_finset (s231_Rst D y \ S) _ _ hdT
  unfold s231_Ev''
  rw [pr_and (Modal.S217.dep_allEq (D ×ˢ D) false) ((s231_dep_Cy y).and (hFS.and hFT)) (by
    simp only [Set.disjoint_union_right, Set.disjoint_iUnion₂_right]
    exact ⟨s231_blk_DD hy, fun v hv => s231_blk_DD (hSD v hv),
      fun v hv => s231_blk_DD (hTp v hv).2.1⟩)]
  rw [pr_and (s231_dep_Cy y) (hFS.and hFT) (by
    simp only [Set.disjoint_union_right, Set.disjoint_iUnion₂_right]
    exact ⟨fun v hv => s231_blk_disj (hSy v hv).symm (hnr y hy) (hnr v (hSD v hv)),
      fun v hv => s231_blk_disj (hTp v hv).1.symm (hnr y hy) (hnr v (hTp v hv).2.1)⟩)]
  rw [pr_and hFS hFT (by
    simp only [Set.disjoint_iUnion₂_right, Set.disjoint_iUnion₂_left]
    exact fun v' hv' v hv => s231_blk_disj (fun h => (hTp v' hv').2.2 (h ▸ hv))
      (hnr v (hSD v hv)) (hnr v' (hTp v' hv').2.1))]
  rw [pr_forall_finset _ _ _ hdS (fun v hv v' hv' h =>
      s231_blk_disj h (hnr v (hSD v hv)) (hnr v' (hSD v' hv'))),
    pr_forall_finset _ _ _ hdT (fun v hv v' hv' h =>
      s231_blk_disj h (hnr v (hTp v hv).2.1) (hnr v' (hTp v' hv').2.1))]
  rw [s231_pr_Cy (hnr y hy) hDF,
    Finset.prod_congr rfl (fun v hv => s231_pr_CZ (hnr v (hSD v hv)) hDF),
    Finset.prod_congr rfl (fun v hv => s231_pr_CT (hnr v (hTp v hv).2.1) hDF), pr_allFalse]
  simp only [Finset.prod_const, Finset.card_sdiff_of_subset hS,
    s231_card_Rst hy, Finset.card_product, Finset.card_insert_of_notMem hyS, Modal.S228.half_sub,
    s231_f'']
  simp only [mul_pow]
  ring

end probs

/-! ## (b) The union bounds -/

/-- The summand `e^{τ₂'}_{k,m}` of S228(b). -/
noncomputable def s231_e' (n k m : ℕ) : ℝ :=
  (n.choose k : ℝ) * k * ((n - k : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k ^ 2 + 2) *
    ((1 + (1 / 2 : ℝ) ^ m) / 2) ^ (k - 1) * (1 / 4 : ℝ) ^ m * ((n - k - 1).choose m : ℝ) *
    (1 / 2 : ℝ) ^ (k * m) * (1 - (1 / 2 : ℝ) ^ k) ^ (n - k - 1 - m) *
    (1 - (1 / 2 : ℝ) ^ (m + 1)) ^ (n - k - 1 - m)

/-- The summand `e^{τ₂''}_{k,m}` of S228(b), written with `j = m - 1 = |E \ {y}|`. -/
noncomputable def s231_e'' (n k j : ℕ) : ℝ :=
  (n.choose k : ℝ) * k * ((n - k : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k ^ 2 + k + 1) *
    (1 / 2 : ℝ) ^ (j + 1) * ((1 + (1 / 2 : ℝ) ^ (j + 1)) / 2) ^ j *
    ((n - k - 1).choose j : ℝ) * (1 / 2 : ℝ) ^ (k * j) *
    (1 - (1 / 2 : ℝ) ^ k) ^ (n - k - 1 - j) * (1 - (1 / 2 : ℝ) ^ (j + 2)) ^ (n - k - 1 - j)

/-- The sums for one triple. -/
noncomputable def s231_g' (n k : ℕ) : ℝ :=
  ∑ m ∈ range (n - k - 1 + 1), ((n - k - 1).choose m : ℝ) * s231_f' n k m

/-- The sums for one triple. -/
noncomputable def s231_g'' (n k : ℕ) : ℝ :=
  ∑ j ∈ range (n - k - 1 + 1), ((n - k - 1).choose j : ℝ) * s231_f'' n k j

lemma s231_e'_sum (n k : ℕ) : ∑ m ∈ range (n - k - 1 + 1), s231_e' n k m =
    (n.choose k : ℝ) * k * ((n - k : ℕ) : ℝ) * s231_g' n k := by
  unfold s231_g' s231_e' s231_f'
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma s231_e''_sum (n k : ℕ) : ∑ j ∈ range (n - k - 1 + 1), s231_e'' n k j =
    (n.choose k : ℝ) * k * ((n - k : ℕ) : ℝ) * s231_g'' n k := by
  unfold s231_g'' s231_e'' s231_f''
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma s231_sum_S' {D : Finset (Fin n)} {y r : Fin n} (hy : y ∈ D) (hr : r ∉ D) :
    ∑ S ∈ (s231_Rst D r).powerset, pr (1 / 2) (s231_Ev' D S y r) = s231_g' n D.card := by
  rw [Finset.sum_congr rfl fun S hS => s231_pr_Ev' hy hr (Finset.mem_powerset.1 hS)]
  rw [Finset.sum_powerset_apply_card (s231_f' n D.card), s231_card_Rst hr]
  unfold s231_g'
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [nsmul_eq_mul]

lemma s231_sum_S'' {D : Finset (Fin n)} {r y : Fin n} (hr : r ∈ D) (hy : y ∉ D) :
    ∑ S ∈ (s231_Rst D y).powerset, pr (1 / 2) (s231_Ev'' D S r y) = s231_g'' n D.card := by
  rw [Finset.sum_congr rfl fun S hS => s231_pr_Ev'' hr hy (Finset.mem_powerset.1 hS)]
  rw [Finset.sum_powerset_apply_card (s231_f'' n D.card), s231_card_Rst hy]
  unfold s231_g''
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [nsmul_eq_mul]

/-- The triples `(D, p, q)` with `p ∈ D`, `q ∉ D` (`(D, y, r)` for `τ₂'`, `(D, r, y)` for
`τ₂''`). -/
noncomputable def s231_Pairs (n : ℕ) : Finset (Finset (Fin n) × Fin n × Fin n) :=
  univ.filter fun t => t.2.1 ∈ t.1 ∧ t.2.2 ∉ t.1

/-- Counting the triples. -/
lemma s231_count (n : ℕ) (g : ℕ → ℝ) : ∑ t ∈ s231_Pairs n, g t.1.card =
    ∑ k ∈ Icc 1 n, (n.choose k : ℝ) * k * ((n - k : ℕ) : ℝ) * g k := by
  classical
  have htrip : ∀ D : Finset (Fin n),
      (univ.filter fun p : Fin n × Fin n => p.1 ∈ D ∧ p.2 ∉ D).card =
        D.card * (n - D.card) := by
    intro D
    have : (univ.filter fun p : Fin n × Fin n => p.1 ∈ D ∧ p.2 ∉ D) = D ×ˢ Dᶜ := by
      ext p; simp
    rw [this, Finset.card_product, Finset.card_compl, Fintype.card_fin]
  unfold s231_Pairs
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  have hinner : ∀ D : Finset (Fin n), ∑ p : Fin n × Fin n,
      (if p.1 ∈ D ∧ p.2 ∉ D then g D.card else 0) =
      ((D.card * (n - D.card) : ℕ) : ℝ) * g D.card := by
    intro D
    rw [← Finset.sum_filter, Finset.sum_const, htrip D, nsmul_eq_mul]
  rw [Finset.sum_congr rfl fun D _ => hinner D]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun D : Finset (Fin n) => D.card)
    (t := range (n + 1)) (fun D _ => by
      simp only [Finset.mem_range]
      have := Finset.card_le_univ D
      simp only [Fintype.card_fin] at this
      omega)]
  have hfib : ∀ k ∈ range (n + 1), ∑ D ∈ univ.filter (fun D : Finset (Fin n) => D.card = k),
      ((D.card * (n - D.card) : ℕ) : ℝ) * g D.card =
      (n.choose k : ℝ) * k * ((n - k : ℕ) : ℝ) * g k := by
    intro k _
    have hterm : ∀ D ∈ univ.filter (fun D : Finset (Fin n) => D.card = k),
        ((D.card * (n - D.card) : ℕ) : ℝ) * g D.card = ((k * (n - k) : ℕ) : ℝ) * g k := by
      intro D hD
      rw [(Finset.mem_filter.1 hD).2]
    have hcard : (univ.filter (fun D : Finset (Fin n) => D.card = k)).card = n.choose k := by
      have : univ.filter (fun D : Finset (Fin n) => D.card = k) = powersetCard k univ := by
        ext D; simp [Finset.mem_powersetCard]
      rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard, nsmul_eq_mul]
    push_cast
    ring
  rw [Finset.sum_congr rfl hfib]
  symm
  refine Finset.sum_subset (fun k hk => by
    rw [Finset.mem_Icc] at hk; exact Finset.mem_range.2 (by omega)) fun k hk hnk => ?_
  have : k = 0 := by
    rw [Finset.mem_range] at hk; rw [Finset.mem_Icc] at hnk; omega
  subst this
  simp

section events

variable {V : ℕ → Set (Fin n)} {D : Finset (Fin n)}

/-- `E` in terms of the coordinates. -/
lemma s231_inE_iff (E : Config n) (hmem : ∀ u, u ∈ D ↔ col V u = true) {w : Fin n}
    (hw : w ∉ D) : InE (rel E) V w ↔ ∀ d ∈ D, E w d = false := by
  have hcw : col V w = false := by
    rw [hmem] at hw; simpa using hw
  constructor
  · intro hE d hd
    have h1 : ¬ rel E w d := fun hwd => by
      have h1 := hE.2 d hwd
      rw [(hmem d).1 hd] at h1
      exact absurd h1 (by simp)
    simpa [rel] using h1
  · intro hE
    refine ⟨hcw, fun d hwd => ?_⟩
    by_contra hc
    have hd : d ∈ D := (hmem d).2 (by simpa using hc)
    rw [rel, hE d hd] at hwd; exact Bool.false_ne_true hwd

end events

/-- **(a) gives the events** (`τ₂'`). -/
theorem s231_realises_ev' (E : Config n) (hH : HH (rel E)) (h : Realises tau2' E) :
    ∃ t ∈ s231_Pairs n, ∃ S ∈ (s231_Rst t.1 t.2.2).powerset,
      s231_Ev' t.1 S t.2.1 t.2.2 (xs E) := by
  classical
  obtain ⟨V, r, hr⟩ := h
  obtain ⟨-, hind, ⟨hrc, hrnE, hrr, hrE⟩, ⟨y, hry, hyc⟩, h5, h6⟩ :=
    s231_structure' (R := rel E) hH hr
  set D : Finset (Fin n) := univ.filter fun u => col V u = true with hD
  have hmem : ∀ u, u ∈ D ↔ col V u = true := fun u => by simp [hD]
  have hf : ∀ {u v : Fin n}, ¬ rel E u v → E u v = false := fun h => by simpa [rel] using h
  have hyD : y ∈ D := (hmem y).2 hyc
  have hrD : r ∉ D := fun h => by rw [hmem, hrc] at h; exact Bool.false_ne_true h
  set S : Finset (Fin n) := (s231_Rst D r).filter fun v => ∀ d ∈ D, E v d = false with hSdef
  have hSR : S ⊆ s231_Rst D r := Finset.filter_subset _ _
  have hSE : ∀ w ∈ S, InE (rel E) V w := by
    intro w hw
    have := Finset.mem_filter.1 hw
    exact (s231_inE_iff E hmem (s231_mem_Rst.1 this.1).2).2 this.2
  have hEin : ∀ w, InE (rel E) V w → w ∈ S := by
    intro w hw
    have hwr : w ≠ r := fun h => hrnE (h ▸ hw)
    have hwD : w ∉ D := fun h => by rw [hmem, hw.1] at h; exact Bool.false_ne_true h
    exact Finset.mem_filter.2 ⟨s231_mem_Rst.2 ⟨hwr, hwD⟩, (s231_inE_iff E hmem hwD).1 hw⟩
  have hrowD : ∀ v ∈ D, ∀ i ∈ ({v} : Finset (Fin n)) ×ˢ D, xs E i = false := by
    rintro v hv ⟨u, w⟩ hi
    obtain ⟨hu, hw⟩ := Finset.mem_product.1 hi
    rw [Finset.mem_singleton] at hu; subst hu
    exact hf (hind u w ((hmem u).1 hv) ((hmem w).1 hw))
  have hnoE : ∀ v, (∀ w, rel E v w → ¬ InE (rel E) V w) →
      ∀ i ∈ ({v} : Finset (Fin n)) ×ˢ S, xs E i = false := by
    rintro v hv ⟨u, w⟩ hi
    obtain ⟨hu, hw⟩ := Finset.mem_product.1 hi
    rw [Finset.mem_singleton] at hu; subst hu
    exact hf fun h => hv w h (hSE w hw)
  have hsing' : ∀ v, ¬ rel E r v →
      ∀ i ∈ ({(r, v)} : Finset (Fin n × Fin n)), xs E i = false := by
    intro v hv i hi
    rw [Finset.mem_singleton] at hi; subst hi
    exact hf hv
  refine ⟨(D, y, r), ?_, S, Finset.mem_powerset.2 hSR, ⟨?_, hrowD y hyD, ?_⟩, ?_, ?_, ?_, ?_⟩
  · simp only [s231_Pairs, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hyD, hrD⟩
  · intro i hi
    rw [Finset.mem_singleton] at hi; subst hi
    exact hry
  · exact hnoE y (h5 y hry hyc)
  · intro d hd
    have hdD := (Finset.mem_erase.1 hd).2
    refine ⟨hrowD d hdD, ?_⟩
    by_cases hrd : rel E r d
    · exact Or.inr (hnoE d (h5 d hrd ((hmem d).1 hdD)))
    · exact Or.inl (hsing' d hrd)
  · rintro ⟨u, w⟩ hi
    obtain ⟨hu, hw⟩ := Finset.mem_product.1 hi
    have hu' : u = r := Finset.mem_singleton.1 hu
    have hw' : w = r ∨ w ∈ S := Finset.mem_insert.1 hw
    rw [hu']
    rcases hw' with h | h
    · rw [h]; exact hf hrr
    · exact hf fun h' => hrE w h' (hSE w h)
  · rintro v hv ⟨u, w⟩ hi
    obtain ⟨hu, hw⟩ := Finset.mem_product.1 hi
    rw [Finset.mem_singleton] at hu; subst hu
    exact (Finset.mem_filter.1 hv).2 w hw
  · intro v hv
    obtain ⟨hv1, hv2⟩ := Finset.mem_sdiff.1 hv
    have hvD : v ∉ D := (s231_mem_Rst.1 hv1).2
    have hvnE : ¬ InE (rel E) V v := fun h => hv2 (hEin v h)
    refine ⟨?_, ?_⟩
    · have : ¬ ∀ d ∈ D, E v d = false := fun h => hv2 (Finset.mem_filter.2 ⟨hv1, h⟩)
      push Not at this
      obtain ⟨d, hd, hvd⟩ := this
      exact ⟨(v, d), Finset.mem_product.2 ⟨Finset.mem_singleton_self v, hd⟩,
        by simpa [xs] using hvd⟩
    · by_cases hrv : rel E r v
      · right
        have hcv : col V v = false := by rw [hmem] at hvD; simpa using hvD
        obtain ⟨w, hvw, hwE⟩ := h6 v hrv hcv hvnE
        exact ⟨(v, w), Finset.mem_product.2 ⟨Finset.mem_singleton_self v, hEin w hwE⟩, hvw⟩
      · exact Or.inl (hsing' v hrv)

/-- **(a) gives the events** (`τ₂''`). -/
theorem s231_realises_ev'' (E : Config n) (hH : HH (rel E)) (h : Realises tau2'' E) :
    ∃ t ∈ s231_Pairs n, ∃ S ∈ (s231_Rst t.1 t.2.2).powerset,
      s231_Ev'' t.1 S t.2.1 t.2.2 (xs E) := by
  classical
  obtain ⟨V, r, hr⟩ := h
  obtain ⟨hrc, hind, ⟨y, hry, hyE, hyno⟩, h4, h5⟩ := s231_structure'' (R := rel E) hH hr
  set D : Finset (Fin n) := univ.filter fun u => col V u = true with hD
  have hmem : ∀ u, u ∈ D ↔ col V u = true := fun u => by simp [hD]
  have hf : ∀ {u v : Fin n}, ¬ rel E u v → E u v = false := fun h => by simpa [rel] using h
  have hrD : r ∈ D := (hmem r).2 hrc
  have hnD : ∀ w, InE (rel E) V w → w ∉ D := fun w hw h => by
    rw [hmem, hw.1] at h; exact Bool.false_ne_true h
  have hyD : y ∉ D := hnD y hyE
  set S : Finset (Fin n) := (s231_Rst D y).filter fun v => ∀ d ∈ D, E v d = false with hSdef
  have hSR : S ⊆ s231_Rst D y := Finset.filter_subset _ _
  have hFE : ∀ w ∈ insert y S, InE (rel E) V w := by
    intro w hw
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact hyE
    · have := Finset.mem_filter.1 hw
      exact (s231_inE_iff E hmem (s231_mem_Rst.1 this.1).2).2 this.2
  have hEin : ∀ w, InE (rel E) V w → w ∈ insert y S := by
    intro w hw
    by_cases hwy : w = y
    · exact Finset.mem_insert.2 (Or.inl hwy)
    · exact Finset.mem_insert.2 (Or.inr (Finset.mem_filter.2
        ⟨s231_mem_Rst.2 ⟨hwy, hnD w hw⟩, (s231_inE_iff E hmem (hnD w hw)).1 hw⟩))
  have hrowE : ∀ v, InE (rel E) V v → ∀ i ∈ ({v} : Finset (Fin n)) ×ˢ D, xs E i = false := by
    rintro v hv ⟨u, w⟩ hi
    obtain ⟨hu, hw⟩ := Finset.mem_product.1 hi
    rw [Finset.mem_singleton] at hu; subst hu
    exact (s231_inE_iff E hmem (hnD u hv)).1 hv w hw
  have hnoE : ∀ v, (∀ w, rel E v w → ¬ InE (rel E) V w) →
      ∀ i ∈ ({v} : Finset (Fin n)) ×ˢ insert y S, xs E i = false := by
    rintro v hv ⟨u, w⟩ hi
    obtain ⟨hu, hw⟩ := Finset.mem_product.1 hi
    rw [Finset.mem_singleton] at hu; subst hu
    exact hf fun h => hv w h (hFE w hw)
  have hsing' : ∀ v, ¬ rel E r v →
      ∀ i ∈ ({(r, v)} : Finset (Fin n × Fin n)), xs E i = false := by
    intro v hv i hi
    rw [Finset.mem_singleton] at hi; subst hi
    exact hf hv
  refine ⟨(D, r, y), ?_, S, Finset.mem_powerset.2 hSR, ?_, ⟨?_, hrowE y hyE, hnoE y hyno⟩,
    ?_, ?_⟩
  · simp only [s231_Pairs, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hrD, hyD⟩
  · rintro ⟨u, w⟩ hi
    obtain ⟨hu, hw⟩ := Finset.mem_product.1 hi
    exact hf (hind u w ((hmem u).1 hu) ((hmem w).1 hw))
  · intro i hi
    rw [Finset.mem_singleton] at hi; subst hi
    exact hry
  · intro v hv
    have hvE := hFE v (Finset.mem_insert.2 (Or.inr hv))
    refine ⟨hrowE v hvE, ?_⟩
    by_cases hrv : rel E r v
    · exact Or.inr (hnoE v (h4 v hrv hvE))
    · exact Or.inl (hsing' v hrv)
  · intro v hv
    obtain ⟨hv1, hv2⟩ := Finset.mem_sdiff.1 hv
    obtain ⟨hvy, hvD⟩ := s231_mem_Rst.1 hv1
    have hvnE : ¬ InE (rel E) V v := fun h => by
      rcases Finset.mem_insert.1 (hEin v h) with h' | h'
      · exact hvy h'
      · exact hv2 h'
    refine ⟨?_, ?_⟩
    · have : ¬ ∀ d ∈ D, E v d = false := fun h => hv2 (Finset.mem_filter.2 ⟨hv1, h⟩)
      push Not at this
      obtain ⟨d, hd, hvd⟩ := this
      exact ⟨(v, d), Finset.mem_product.2 ⟨Finset.mem_singleton_self v, hd⟩,
        by simpa [xs] using hvd⟩
    · by_cases hrv : rel E r v
      · right
        have hcv : col V v = false := by rw [hmem] at hvD; simpa using hvD
        obtain ⟨w, hvw, hwE⟩ := h5 v hrv hcv hvnE
        exact ⟨(v, w), Finset.mem_product.2 ⟨Finset.mem_singleton_self v, hEin w hwE⟩, hvw⟩
      · exact Or.inl (hsing' v hrv)

/-- The union bound from the events of one triple. -/
lemma s231_union_aux (τ : T3) (B : (Finset (Fin n) × Fin n × Fin n) → Config n → Prop)
    (g : ℕ → ℝ) (hB : ∀ t ∈ s231_Pairs n, prob (1 / 2) (B t) ≤ g t.1.card)
    (hev : ∀ E : Config n, HH (rel E) → Realises τ E → ∃ t ∈ s231_Pairs n, B t E) :
    prob (1 / 2) (fun E : Config n => Realises τ E) ≤
      (n : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (n - 2) +
        ∑ k ∈ Icc 1 n, (n.choose k : ℝ) * k * ((n - k : ℕ) : ℝ) * g k := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  calc prob (1 / 2) (fun E : Config n => Realises τ E)
      ≤ prob (1 / 2) (fun E : Config n => ¬ HH (rel E) ∨ ∃ t ∈ s231_Pairs n, B t E) := by
        refine prob_mono hp hp1 fun E h => ?_
        by_cases hH : HH (rel E)
        · exact Or.inr (hev E hH h)
        · exact Or.inl hH
    _ ≤ prob (1 / 2) (fun E : Config n => ¬ HH (rel E)) +
          prob (1 / 2) (fun E : Config n => ∃ t ∈ s231_Pairs n, B t E) := prob_or_le hp hp1 _ _
    _ ≤ (n : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (n - 2) + ∑ t ∈ s231_Pairs n, g t.1.card := by
        refine add_le_add (s228_prob_notH n) ?_
        exact (prob_exists_le hp hp1 _ _).trans (Finset.sum_le_sum hB)
    _ = _ := by rw [s231_count n g]

/-- **S228(b) for `τ₂'`**, the union bound. -/
theorem s231_union' (n : ℕ) :
    prob (1 / 2) (fun E : Config n => Realises tau2' E) ≤
      (n : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (n - 2) +
        ∑ k ∈ Icc 1 n, ∑ m ∈ range (n - k - 1 + 1), s231_e' n k m := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  rw [Finset.sum_congr rfl fun k _ => s231_e'_sum n k]
  refine s231_union_aux tau2' (fun t E => ∃ S ∈ (s231_Rst t.1 t.2.2).powerset,
    s231_Ev' t.1 S t.2.1 t.2.2 (xs E)) (s231_g' n) ?_ s231_realises_ev'
  rintro ⟨D, y, r⟩ ht
  simp only [s231_Pairs, Finset.mem_filter, Finset.mem_univ, true_and] at ht
  refine (prob_exists_le hp hp1 _ _).trans (le_of_eq ?_)
  rw [← s231_sum_S' ht.1 ht.2]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [prob_eq_pr]
  exact pr_congr fun x => Iff.rfl

/-- **S228(b) for `τ₂''`**, the union bound. -/
theorem s231_union'' (n : ℕ) :
    prob (1 / 2) (fun E : Config n => Realises tau2'' E) ≤
      (n : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (n - 2) +
        ∑ k ∈ Icc 1 n, ∑ j ∈ range (n - k - 1 + 1), s231_e'' n k j := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  rw [Finset.sum_congr rfl fun k _ => s231_e''_sum n k]
  refine s231_union_aux tau2'' (fun t E => ∃ S ∈ (s231_Rst t.1 t.2.2).powerset,
    s231_Ev'' t.1 S t.2.1 t.2.2 (xs E)) (s231_g'' n) ?_ s231_realises_ev''
  rintro ⟨D, r, y⟩ ht
  simp only [s231_Pairs, Finset.mem_filter, Finset.mem_univ, true_and] at ht
  refine (prob_exists_le hp hp1 _ _).trans (le_of_eq ?_)
  rw [← s231_sum_S'' ht.1 ht.2]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [prob_eq_pr]
  exact pr_congr fun x => Iff.rfl

end Modal.S231
