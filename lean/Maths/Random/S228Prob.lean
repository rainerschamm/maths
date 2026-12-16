import Maths.Random.S236Types
import Maths.Statements.S217.Bound

/-!
# S228(a), (b) for `τ₂`: the structure lemma and the union bound

Types as in `Maths/Random/S236Types.lean` (one variable, colour `true` = the variable holds):
`g₀ = (0,{0,1})`, `d₁ = (1,{0})`, `e₀ = (0,{0})`, `A = (0,{g₀,d₁,e₀})`, `B₀ = (0,{g₀})`,
`B₁ = (1,{g₀})`, and

  `τ₂ = (0,{A,B₀})`, `τ₂' = (0,{A,B₁})`, `τ₂'' = (1,{A,B₀})`.

`H`: every two points `r, c` (equal or not) have some `v` with `r → v → c`.

* `s228_structure`: on a frame in `H`, if `r` has the type `τ₂`, then with `D` the points of
  colour 1 and `E` the points of colour 0 without an arrow into `D`: `D ≠ ∅`, no arrow inside
  `D`, `r ∈ E`, `r ↛ r`, some `y ∈ E`, `y ≠ r`, `r → y`, `y` without arrow into `E`; every
  successor of `r` in `E` has no arrow into `E`; every successor outside `D ∪ E` has one.
* `s228_prob_notH`: `P(¬H) ≤ n² (3/4)^{n-2}`.
* `s228_union`: `P(𝒢_n realises τ₂) ≤ n² (3/4)^{n-2} + ∑_{k=1}^n ∑_{j=0}^{n-k-2} e(n,k,j)`
  with the book's `e^{τ₂}_{k,m}` at `m = j + 2` (`s228e`).
-/

namespace Modal.S228

open Modal.S236 Modal.Random Finset

/-! ## The types -/

/-- `g₀ = (0,{0,1})`. -/
def g0 : T1 := (false, {false, true})
/-- `d₁ = (1,{0})`. -/
def d1 : T1 := (true, {false})
/-- `e₀ = (0,{0})`. -/
def e0 : T1 := (false, {false})
/-- `A = (0,{g₀,d₁,e₀})`. -/
def tA : T2 := (false, {g0, d1, e0})
/-- `B₀ = (0,{g₀})`. -/
def tB0 : T2 := (false, {g0})
/-- `B₁ = (1,{g₀})`. -/
def tB1 : T2 := (true, {g0})
/-- `τ₂ = (0,{A,B₀})`. -/
def tau2 : T3 := (false, {tA, tB0})
/-- `τ₂' = (0,{A,B₁})`. -/
def tau2' : T3 := (false, {tA, tB1})
/-- `τ₂'' = (1,{A,B₀})`. -/
def tau2'' : T3 := (true, {tA, tB0})

/-! ## (a) The structure lemma for `τ₂` -/

section structure228

variable {W : Type*} {R : W → W → Prop} {V : ℕ → Set W}

/-- The event `H`. -/
def HH (R : W → W → Prop) : Prop := ∀ r c, ∃ v, R r v ∧ R v c

/-- `u ∈ E`: colour 0 and no arrow into the colour-1 points. -/
def InE (R : W → W → Prop) (V : ℕ → Set W) (u : W) : Prop :=
  col V u = false ∧ ∀ w, R u w → col V w = false

lemma col_of_tp1 {u : W} {t : T1} (h : tp1 R V u = t) : col V u = t.1 := by
  rw [← tp1_fst (R := R), h]

lemma col_of_tp2 {u : W} {s : T2} (h : tp2 R V u = s) : col V u = s.1 := by
  have : (tp2 R V u).1 = col V u := rfl
  rw [← this, h]

lemma succ_col_mem {u w : W} (huw : R u w) : col V w ∈ (tp1 R V u).2 :=
  (mem_tp1 u _).2 ⟨w, huw, rfl⟩

lemma succ_tp1_mem {u w : W} (huw : R u w) : tp1 R V w ∈ (tp2 R V u).2 :=
  (mem_tp2 u _).2 ⟨w, huw, rfl⟩

lemma succ_tp2_mem {u w : W} (huw : R u w) : tp2 R V w ∈ (tp3 R V u).2 :=
  (mem_tp3 u _).2 ⟨w, huw, rfl⟩

/-- A point of 1-type `e₀` is in `E`. -/
lemma inE_of_e0 {w : W} (hw : tp1 R V w = e0) : InE R V w := by
  refine ⟨col_of_tp1 hw, fun w' hww' => ?_⟩
  have := succ_col_mem (V := V) hww'
  rw [hw] at this
  simpa [e0] using this

/-- A point of `E` does not have the 1-type `g₀`. -/
lemma not_g0_of_inE {w : W} (hw : InE R V w) : tp1 R V w ≠ g0 := by
  intro h
  have : true ∈ (tp1 R V w).2 := by rw [h]; simp [g0]
  obtain ⟨w', hww', hc⟩ := (mem_tp1 w true).1 this
  rw [hw.2 w' hww'] at hc
  exact Bool.false_ne_true hc

/-- `B₀` gives `E` with no arrow into `E`. -/
lemma of_tB0 {v : W} (hv : tp2 R V v = tB0) :
    InE R V v ∧ ∀ w, R v w → ¬ InE R V w := by
  have hsucc : ∀ w, R v w → tp1 R V w = g0 := fun w hvw => by
    have := succ_tp1_mem (V := V) hvw
    rw [hv] at this
    simpa [tB0] using this
  refine ⟨⟨col_of_tp2 hv, fun w hvw => ?_⟩, fun w hvw hw => not_g0_of_inE hw (hsucc w hvw)⟩
  rw [col_of_tp1 (hsucc w hvw)]; rfl

/-- `A` gives a successor of colour 1 and a successor in `E`. -/
lemma of_tA {v : W} (hv : tp2 R V v = tA) :
    (∃ w, R v w ∧ col V w = true) ∧ ∃ w, R v w ∧ InE R V w := by
  have h1 : d1 ∈ (tp2 R V v).2 := by rw [hv]; simp [tA]
  have h2 : e0 ∈ (tp2 R V v).2 := by rw [hv]; simp [tA]
  obtain ⟨w, hvw, hw⟩ := (mem_tp2 v d1).1 h1
  obtain ⟨w', hvw', hw'⟩ := (mem_tp2 v e0).1 h2
  exact ⟨⟨w, hvw, col_of_tp1 hw⟩, ⟨w', hvw', inE_of_e0 hw'⟩⟩

/-- The successors of a point of type `τ₂` have the 2-type `A` or `B₀`. -/
lemma succ_cases {r : W} (hr : tp3 R V r = tau2) {v : W} (hv : R r v) :
    tp2 R V v = tA ∨ tp2 R V v = tB0 := by
  have := succ_tp2_mem (V := V) hv
  rw [hr] at this
  simpa [tau2] using this

/-- **S228(a) for `τ₂`**, the structure lemma. -/
theorem s228_structure (hH : HH R) {r : W} (hr : tp3 R V r = tau2) :
    (∃ u, col V u = true) ∧
    (∀ u v, col V u = true → col V v = true → ¬ R u v) ∧
    (InE R V r ∧ ¬ R r r) ∧
    (∃ y, y ≠ r ∧ R r y ∧ InE R V y ∧ ∀ w, R y w → ¬ InE R V w) ∧
    (∀ v, R r v → InE R V v → ∀ w, R v w → ¬ InE R V w) ∧
    (∀ v, R r v → col V v = false → ¬ InE R V v → ∃ w, R v w ∧ InE R V w) := by
  -- every successor of `r` has colour 0
  have hrsucc : ∀ w, R r w → col V w = false := fun w hrw => by
    rcases succ_cases hr hrw with h | h <;> rw [col_of_tp2 h] <;> rfl
  have hrE : InE R V r := ⟨by
    have : (tp3 R V r).1 = col V r := rfl
    rw [← this, hr]; rfl, hrsucc⟩
  -- the point `y`
  have hyB : tB0 ∈ (tp3 R V r).2 := by rw [hr]; simp [tau2]
  obtain ⟨y, hry, hy⟩ := (mem_tp3 r tB0).1 hyB
  obtain ⟨hyE, hyno⟩ := of_tB0 hy
  have hrr : ¬ R r r := by
    intro hrr
    rcases succ_cases hr hrr with h | h
    · obtain ⟨⟨w, hrw, hw⟩, -⟩ := of_tA h
      rw [hrsucc w hrw] at hw; exact Bool.false_ne_true hw
    · exact (of_tB0 h).2 y hry hyE
  refine ⟨?_, ?_, ⟨hrE, hrr⟩, ⟨y, fun h => hrr (h ▸ hry), hry, hyE, hyno⟩, ?_, ?_⟩
  · have hAm : tA ∈ (tp3 R V r).2 := by rw [hr]; simp [tau2]
    obtain ⟨v, -, hv⟩ := (mem_tp3 r tA).1 hAm
    obtain ⟨⟨w, -, hw⟩, -⟩ := of_tA hv
    exact ⟨w, hw⟩
  · intro u v hu hv huv
    obtain ⟨w, hrw, hwu⟩ := hH r u
    have h1 : tp1 R V u ∈ (tp2 R V w).2 := succ_tp1_mem hwu
    have hud : tp1 R V u = d1 := by
      rcases succ_cases hr hrw with h | h <;> rw [h] at h1
      · simp only [tA, Finset.mem_insert, Finset.mem_singleton] at h1
        rcases h1 with h1 | h1 | h1
        · rw [col_of_tp1 h1] at hu; exact absurd hu (by simp [g0])
        · exact h1
        · rw [col_of_tp1 h1] at hu; exact absurd hu (by simp [e0])
      · simp only [tB0, Finset.mem_singleton] at h1
        rw [col_of_tp1 h1] at hu; exact absurd hu (by simp [g0])
    have := succ_col_mem (V := V) huv
    rw [hud, hv] at this
    simp [d1] at this
  · intro v hrv hvE w hvw hwE
    rcases succ_cases hr hrv with h | h
    · obtain ⟨⟨w', hvw', hw'⟩, -⟩ := of_tA h
      rw [hvE.2 w' hvw'] at hw'; exact Bool.false_ne_true hw'
    · exact (of_tB0 h).2 w hvw hwE
  · intro v hrv _ hvE
    rcases succ_cases hr hrv with h | h
    · exact (of_tA h).2
    · exact absurd (of_tB0 h).1 hvE

end structure228

/-! ## (b) The event for one triple and its probability -/

section prob

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma s228_pr_or {A B : (ι → Bool) → Prop} {K K' : Set ι} (hA : Modal.Random.DependsOn A K)
    (hB : Modal.Random.DependsOn B K') (hd : Disjoint K K') :
    pr (1 / 2) (fun x => A x ∨ B x) = 1 - (1 - pr (1 / 2) A) * (1 - pr (1 / 2) B) := by
  have h1 := pr_add_not (p := (1 / 2 : ℝ)) (fun x => A x ∨ B x)
  have h2 : pr (1 / 2) (fun x => ¬ (A x ∨ B x)) =
      pr (1 / 2) (fun x => ¬ A x) * pr (1 / 2) (fun x => ¬ B x) := by
    rw [← pr_and hA.not hB.not hd]
    exact pr_congr fun x => by tauto
  have h3 := pr_add_not (p := (1 / 2 : ℝ)) A
  have h4 := pr_add_not (p := (1 / 2 : ℝ)) B
  rw [h2] at h1
  have e3 : pr (1 / 2) (fun x => ¬ A x) = 1 - pr (1 / 2) A := by linarith
  have e4 : pr (1 / 2) (fun x => ¬ B x) = 1 - pr (1 / 2) B := by linarith
  rw [e3, e4] at h1
  linarith

omit [Fintype ι] [DecidableEq ι] in
lemma s228_dep_or {A B : (ι → Bool) → Prop} {K K' : Set ι} (hA : Modal.Random.DependsOn A K)
    (hB : Modal.Random.DependsOn B K') : Modal.Random.DependsOn (fun x => A x ∨ B x) (K ∪ K') :=
  fun x y h => or_congr (hA x y fun i hi => h i (Or.inl hi)) (hB x y fun i hi => h i (Or.inr hi))

end prob

variable {n : ℕ}

/-- The points outside `D ∪ {r, y}`. -/
def Rest (D : Finset (Fin n)) (r y : Fin n) : Finset (Fin n) := univ \ insert r (insert y D)

/-- The set `E = S ∪ {r, y}`. -/
def Sx (S : Finset (Fin n)) (r y : Fin n) : Finset (Fin n) := insert r (insert y S)

/-- The pattern: no arrows inside `D`, none from `E = S ∪ {r,y}` into `D`, and every other point
of `Rest` has an arrow into `D`. -/
def Pat (D S : Finset (Fin n)) (r y : Fin n) (x : Fin n × Fin n → Bool) : Prop :=
  (∀ i ∈ D ×ˢ D, x i = false) ∧ (∀ i ∈ Sx S r y ×ˢ D, x i = false) ∧
    ∀ v ∈ Rest D r y \ S, ∃ i ∈ ({v} : Finset (Fin n)) ×ˢ D, x i = true

/-- The conditions on `r` and `y` themselves: `r ↛ r`, `y ↛ y`, `y ↛ r`, `r → y`. -/
def Qb (r y : Fin n) (x : Fin n × Fin n → Bool) : Prop :=
  (∀ i ∈ ({(r, r), (y, y), (y, r)} : Finset (Fin n × Fin n)), x i = false) ∧
    ∀ i ∈ ({(r, y)} : Finset (Fin n × Fin n)), x i = true

/-- For `v ∈ E \ {r,y}`: `y ↛ v`, and `r ↛ v` or `v` has no arrow into `E`. -/
def QS (S : Finset (Fin n)) (r y v : Fin n) (x : Fin n × Fin n → Bool) : Prop :=
  (∀ i ∈ ({(y, v)} : Finset (Fin n × Fin n)), x i = false) ∧
    ((∀ i ∈ ({(r, v)} : Finset (Fin n × Fin n)), x i = false) ∨
      ∀ i ∈ ({v} : Finset (Fin n)) ×ˢ Sx S r y, x i = false)

/-- For `v ∉ D ∪ E`: `r ↛ v`, or `v` has an arrow into `E`. -/
def QT (S : Finset (Fin n)) (r y v : Fin n) (x : Fin n × Fin n → Bool) : Prop :=
  (∀ i ∈ ({(r, v)} : Finset (Fin n × Fin n)), x i = false) ∨
    ∃ i ∈ ({v} : Finset (Fin n)) ×ˢ Sx S r y, x i = true

/-- The conditions on the arrows with heads outside `D`. -/
def Q (D S : Finset (Fin n)) (r y : Fin n) (x : Fin n × Fin n → Bool) : Prop :=
  Qb r y x ∧ (∀ v ∈ S, QS S r y v x) ∧ ∀ v ∈ Rest D r y \ S, QT S r y v x

section probs

variable {D S : Finset (Fin n)} {r y : Fin n}

lemma mem_Rest {v : Fin n} : v ∈ Rest D r y ↔ v ≠ r ∧ v ≠ y ∧ v ∉ D := by
  simp [Rest]

lemma mem_Sx {v : Fin n} : v ∈ Sx S r y ↔ v = r ∨ v = y ∨ v ∈ S := by
  simp [Sx]

lemma card_Sx (hry : r ≠ y) (hS : S ⊆ Rest D r y) : (Sx S r y).card = S.card + 2 := by
  have hrS : r ∉ S := fun h => (mem_Rest.1 (hS h)).1 rfl
  have hyS : y ∉ S := fun h => (mem_Rest.1 (hS h)).2.1 rfl
  unfold Sx
  rw [Finset.card_insert_of_notMem (by simp [hry, hrS]), Finset.card_insert_of_notMem hyS]

lemma card_Rest (hr : r ∉ D) (hy : y ∉ D) (hry : r ≠ y) :
    (Rest D r y).card = n - D.card - 2 := by
  unfold Rest
  rw [Finset.card_sdiff, Finset.card_univ, Fintype.card_fin, Finset.inter_univ,
    Finset.card_insert_of_notMem (by simp [hry, hr]), Finset.card_insert_of_notMem hy]
  omega

/-- Disjointness of sets of arrows, by unfolding the memberships. -/
macro "s228_disj" : tactic => `(tactic| (
  rw [Set.disjoint_left]
  rintro ⟨u, w⟩ h1 h2
  simp only [Set.mem_union, Finset.coe_union, Finset.mem_coe, Finset.mem_product,
    Finset.mem_insert, Finset.mem_singleton, Set.mem_iUnion, Prod.mk.injEq, Modal.S228.Rest,
    Modal.S228.Sx, Finset.mem_sdiff, Finset.mem_univ, true_and, not_or, exists_prop,
    Finset.coe_product, Set.mem_prod, Finset.coe_singleton, Set.mem_singleton_iff,
    Finset.coe_insert, Set.mem_insert_iff] at h1 h2
  try simp_all
  try aesop))

lemma half_sub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num

/-! ### Disjointness of the sets of arrows -/

lemma dP1 (hr : r ∉ D) (hy : y ∉ D) (hSD : ∀ v ∈ S, v ∉ D) :
    Disjoint (↑(D ×ˢ D) : Set (Fin n × Fin n)) ↑(Sx S r y ×ˢ D) := by
  rw [Finset.disjoint_coe, Finset.disjoint_left]
  rintro ⟨u, w⟩ h1 h2
  simp only [Finset.mem_product, mem_Sx] at h1 h2
  rcases h2.1 with h | h | h
  · exact hr (h ▸ h1.1)
  · exact hy (h ▸ h1.1)
  · exact hSD u h h1.1

lemma dP2 {v : Fin n} (hv : v ∉ D) :
    Disjoint (↑(D ×ˢ D) : Set (Fin n × Fin n)) ↑(({v} : Finset (Fin n)) ×ˢ D) := by
  rw [Finset.disjoint_coe, Finset.disjoint_left]
  rintro ⟨u, w⟩ h1 h2
  simp only [Finset.mem_product, Finset.mem_singleton] at h1 h2
  exact hv (h2.1 ▸ h1.1)

lemma dP3 {v : Fin n} (hv : v ∉ Sx S r y) :
    Disjoint (↑(Sx S r y ×ˢ D) : Set (Fin n × Fin n)) ↑(({v} : Finset (Fin n)) ×ˢ D) := by
  rw [Finset.disjoint_coe, Finset.disjoint_left]
  rintro ⟨u, w⟩ h1 h2
  simp only [Finset.mem_product, Finset.mem_singleton] at h1 h2
  exact hv (h2.1 ▸ h1.1)

lemma dP4 {v v' : Fin n} (h : v ≠ v') :
    Disjoint (↑(({v} : Finset (Fin n)) ×ˢ D) : Set (Fin n × Fin n))
      ↑(({v'} : Finset (Fin n)) ×ˢ D) := by
  rw [Finset.disjoint_coe, Finset.disjoint_left]
  rintro ⟨u, w⟩ h1 h2
  simp only [Finset.mem_product, Finset.mem_singleton] at h1 h2
  exact h (h1.1.symm.trans h2.1)

variable (S r y) in
/-- The arrows of the conditions at `v`. -/
def KS (v : Fin n) : Finset (Fin n × Fin n) :=
  {(y, v)} ∪ ({(r, v)} ∪ ({v} : Finset (Fin n)) ×ˢ Sx S r y)

variable (r y) in
/-- The arrows of `Qb`. -/
def Kb : Finset (Fin n × Fin n) := {(r, r), (y, y), (y, r)} ∪ {(r, y)}

lemma dQ1 {v : Fin n} (hvr : v ≠ r) (hvy : v ≠ y) :
    Disjoint (↑(Kb r y) : Set (Fin n × Fin n)) ↑(KS S r y v) := by
  rw [Finset.disjoint_coe, Finset.disjoint_left]
  rintro ⟨u, w⟩ h1 h2
  simp only [Kb, KS, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_product, Prod.mk.injEq] at h1 h2
  rcases h2 with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨rfl, -⟩ <;> rcases h1 with (h | h | h) | h <;>
    simp_all

lemma dQ2 {v v' : Fin n} (hvr : v ≠ r) (hvy : v ≠ y) (hvr' : v' ≠ r) (hvy' : v' ≠ y)
    (h : v ≠ v') : Disjoint (↑(KS S r y v) : Set (Fin n × Fin n)) ↑(KS S r y v') := by
  rw [Finset.disjoint_coe, Finset.disjoint_left]
  rintro ⟨u, w⟩ h1 h2
  simp only [KS, Finset.mem_union, Finset.mem_singleton, Finset.mem_product,
    Prod.mk.injEq] at h1 h2
  rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, -⟩ <;>
    rcases h1 with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, -⟩ <;> simp_all

lemma KT_sub (v : Fin n) : ((({(r, v)} : Finset (Fin n × Fin n)) : Set (Fin n × Fin n)) ∪
    ↑(({v} : Finset (Fin n)) ×ˢ Sx S r y)) ⊆ ↑(KS S r y v) := by
  intro i hi
  simp only [KS, Finset.coe_union, Set.mem_union] at hi ⊢
  tauto

/-- The probability of the pattern. -/
lemma pr_Pat (hr : r ∉ D) (hy : y ∉ D) (hry : r ≠ y) (hS : S ⊆ Rest D r y) :
    pr (1 / 2) (Pat D S r y) = (1 / 2 : ℝ) ^ (D.card * D.card) *
      (1 / 2 : ℝ) ^ ((S.card + 2) * D.card) * (1 - (1 / 2 : ℝ) ^ D.card) ^ (Rest D r y \ S).card
      := by
  classical
  have hSD : ∀ v ∈ S, v ∉ D := fun v hv => (mem_Rest.1 (hS hv)).2.2
  have hRS : ∀ v ∈ Rest D r y \ S, v ∉ D ∧ v ∉ Sx S r y := fun v hv => by
    obtain ⟨hv1, hv2⟩ := Finset.mem_sdiff.1 hv
    obtain ⟨h1, h2, h3⟩ := mem_Rest.1 hv1
    refine ⟨h3, fun h => ?_⟩
    rcases mem_Sx.1 h with h | h | h
    · exact h1 h
    · exact h2 h
    · exact hv2 h
  have hdC : ∀ v ∈ Rest D r y \ S, Modal.Random.DependsOn
      (fun x : Fin n × Fin n → Bool => ∃ i ∈ ({v} : Finset (Fin n)) ×ˢ D, x i = true)
      ↑(({v} : Finset (Fin n)) ×ˢ D) := fun v _ => Modal.S217.dep_someTrue _
  have hC := DependsOn.forall_finset (Rest D r y \ S) _ _ hdC
  unfold Pat
  rw [pr_and (Modal.S217.dep_allEq _ _) ((Modal.S217.dep_allEq _ _).and hC) (by
    rw [Set.disjoint_union_right]
    exact ⟨dP1 hr hy hSD, Set.disjoint_iUnion₂_right.2 fun v hv => dP2 (hRS v hv).1⟩)]
  rw [pr_and (Modal.S217.dep_allEq _ _) hC
    (Set.disjoint_iUnion₂_right.2 fun v hv => dP3 (hRS v hv).2)]
  rw [pr_forall_finset _ _ _ hdC (fun v _ v' _ hvv' => dP4 hvv')]
  rw [pr_allFalse, pr_allFalse, Finset.prod_congr rfl (fun v _ => pr_someTrue _)]
  simp only [Finset.card_product, Finset.card_singleton, one_mul, card_Sx hry hS, half_sub,
    Finset.prod_const]
  ring

/-- The probability of the conditions with heads outside `D`. -/
lemma pr_Q (hry : r ≠ y) (hS : S ⊆ Rest D r y) :
    pr (1 / 2) (Q D S r y) = (1 / 2 : ℝ) ^ 4 *
      ((1 + (1 / 2 : ℝ) ^ (S.card + 2)) / 4) ^ S.card *
      (1 - (1 / 2 : ℝ) ^ (S.card + 3)) ^ (Rest D r y \ S).card := by
  classical
  have hSR : ∀ v ∈ S, v ≠ r ∧ v ≠ y := fun v hv =>
    ⟨(mem_Rest.1 (hS hv)).1, (mem_Rest.1 (hS hv)).2.1⟩
  have hTR : ∀ v ∈ Rest D r y \ S, v ≠ r ∧ v ≠ y ∧ v ∉ S := fun v hv =>
    ⟨(mem_Rest.1 (Finset.mem_sdiff.1 hv).1).1, (mem_Rest.1 (Finset.mem_sdiff.1 hv).1).2.1,
      (Finset.mem_sdiff.1 hv).2⟩
  have hdS : ∀ v ∈ S, Modal.Random.DependsOn (QS S r y v) ↑(KS S r y v) := fun v _ =>
    ((Modal.S217.dep_allEq ({(y, v)} : Finset (Fin n × Fin n)) false).and
      (s228_dep_or (Modal.S217.dep_allEq ({(r, v)} : Finset (Fin n × Fin n)) false)
        (Modal.S217.dep_allEq (({v} : Finset (Fin n)) ×ˢ Sx S r y) false))).mono (by
      intro i hi; simp only [KS, Finset.coe_union, Set.mem_union] at hi ⊢; tauto)
  have hdT : ∀ v ∈ Rest D r y \ S, Modal.Random.DependsOn (QT S r y v) ↑(KS S r y v) :=
    fun v _ => (s228_dep_or (Modal.S217.dep_allEq ({(r, v)} : Finset (Fin n × Fin n)) false)
        (Modal.S217.dep_someTrue (({v} : Finset (Fin n)) ×ˢ Sx S r y))).mono (KT_sub v)
  have hFS := DependsOn.forall_finset S _ _ hdS
  have hFT := DependsOn.forall_finset (Rest D r y \ S) _ _ hdT
  have hdb : Modal.Random.DependsOn (Qb r y) ↑(Kb r y) :=
    ((Modal.S217.dep_allEq ({(r, r), (y, y), (y, r)} : Finset (Fin n × Fin n)) false).and
      (Modal.S217.dep_allEq ({(r, y)} : Finset (Fin n × Fin n)) true)).mono (by
      intro i hi; simp only [Kb, Finset.coe_union, Set.mem_union] at hi ⊢; tauto)
  unfold Q
  rw [pr_and hdb (hFS.and hFT) (by
    rw [Set.disjoint_union_right]
    exact ⟨Set.disjoint_iUnion₂_right.2 fun v hv => dQ1 (hSR v hv).1 (hSR v hv).2,
      Set.disjoint_iUnion₂_right.2 fun v hv => dQ1 (hTR v hv).1 (hTR v hv).2.1⟩)]
  rw [pr_and hFS hFT (by
    refine Set.disjoint_iUnion₂_left.2 fun v hv => Set.disjoint_iUnion₂_right.2 fun v' hv' => ?_
    exact dQ2 (hSR v hv).1 (hSR v hv).2 (hTR v' hv').1 (hTR v' hv').2.1
      (fun h => (hTR v' hv').2.2 (h ▸ hv)))]
  rw [pr_forall_finset _ _ _ hdS (fun v hv v' hv' hvv' =>
    dQ2 (hSR v hv).1 (hSR v hv).2 (hSR v' hv').1 (hSR v' hv').2 hvv')]
  rw [pr_forall_finset _ _ _ hdT (fun v hv v' hv' hvv' =>
    dQ2 (hTR v hv).1 (hTR v hv).2.1 (hTR v' hv').1 (hTR v' hv').2.1 hvv')]
  have hcx := card_Sx hry hS
  have hb : pr (1 / 2) (Qb r y) = (1 / 2 : ℝ) ^ 4 := by
    unfold Qb
    rw [pr_and (Modal.S217.dep_allEq _ _) (Modal.S217.dep_allEq _ _) (by
      rw [Finset.disjoint_coe, Finset.disjoint_left]
      rintro ⟨u, w⟩ h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h2
      obtain ⟨rfl, rfl⟩ := h2
      rcases h1 with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact hry h.symm
      · exact hry h
      · exact hry h)]
    rw [pr_allFalse, pr_allTrue]
    have h3 : ({(r, r), (y, y), (y, r)} : Finset (Fin n × Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hry]), Finset.card_insert_of_notMem
        (by simp [hry.symm])]
      rfl
    rw [h3, Finset.card_singleton, half_sub]; ring
  have hsr : ∀ v, v ≠ r → Disjoint (↑({(r, v)} : Finset (Fin n × Fin n)) : Set (Fin n × Fin n))
      ↑(({v} : Finset (Fin n)) ×ˢ Sx S r y) := fun v hv => by
    rw [Finset.disjoint_coe, Finset.disjoint_left]
    rintro ⟨u, w⟩ h1 h2
    simp only [Finset.mem_singleton, Finset.mem_product, Prod.mk.injEq] at h1 h2
    exact hv (h2.1.symm.trans h1.1)
  have hQS : ∀ v ∈ S, pr (1 / 2) (QS S r y v) = (1 + (1 / 2 : ℝ) ^ (S.card + 2)) / 4 := by
    intro v hv
    unfold QS
    rw [pr_and (Modal.S217.dep_allEq _ _) (s228_dep_or (Modal.S217.dep_allEq _ _)
      (Modal.S217.dep_allEq _ _)) (by
        rw [Set.disjoint_union_right]
        constructor
        · rw [Finset.disjoint_coe, Finset.disjoint_left]
          rintro ⟨u, w⟩ h1 h2
          simp only [Finset.mem_singleton, Prod.mk.injEq] at h1 h2
          exact hry (h2.1.symm.trans h1.1)
        · rw [Finset.disjoint_coe, Finset.disjoint_left]
          rintro ⟨u, w⟩ h1 h2
          simp only [Finset.mem_singleton, Finset.mem_product, Prod.mk.injEq] at h1 h2
          exact (hSR v hv).2 (h2.1.symm.trans h1.1))]
    rw [s228_pr_or (Modal.S217.dep_allEq _ _) (Modal.S217.dep_allEq _ _) (hsr v (hSR v hv).1)]
    rw [pr_allFalse, pr_allFalse, pr_allFalse]
    simp only [Finset.card_singleton, Finset.card_product, one_mul, hcx, half_sub]
    ring
  have hQT : ∀ v ∈ Rest D r y \ S,
      pr (1 / 2) (QT S r y v) = 1 - (1 / 2 : ℝ) ^ (S.card + 3) := by
    intro v hv
    unfold QT
    rw [s228_pr_or (Modal.S217.dep_allEq _ _) (Modal.S217.dep_someTrue _) (hsr v (hTR v hv).1)]
    rw [pr_allFalse, pr_someTrue]
    simp only [Finset.card_singleton, Finset.card_product, one_mul, hcx, half_sub]
    ring
  rw [hb, Finset.prod_congr rfl hQS, Finset.prod_congr rfl hQT, Finset.prod_const,
    Finset.prod_const]
  ring

end probs

/-! ### The union bound -/

/-- The summand `e^{τ₂}_{k,m}` of S228(b), written with `j = m - 2 = |E \ {r,y}|`. -/
noncomputable def s228e (n k j : ℕ) : ℝ :=
  (n.choose k : ℝ) * ((n - k : ℕ) : ℝ) * ((n - k - 1 : ℕ) : ℝ) *
    (1 / 2 : ℝ) ^ (k ^ 2 + 2 * k + 4) * ((n - k - 2).choose j : ℝ) * (1 / 2 : ℝ) ^ (k * j) *
    (1 - (1 / 2 : ℝ) ^ k) ^ (n - k - 2 - j) * ((1 + (1 / 2 : ℝ) ^ (j + 2)) / 4) ^ j *
    (1 - (1 / 2 : ℝ) ^ (j + 3)) ^ (n - k - 2 - j)

/-- The sum for one triple. -/
noncomputable def s228g (n k : ℕ) : ℝ :=
  ∑ j ∈ range (n - k - 2 + 1), ((n - k - 2).choose j : ℝ) *
    ((1 / 2 : ℝ) ^ (k ^ 2 + 2 * k + 4) * (1 / 2 : ℝ) ^ (k * j) *
    (1 - (1 / 2 : ℝ) ^ k) ^ (n - k - 2 - j) * ((1 + (1 / 2 : ℝ) ^ (j + 2)) / 4) ^ j *
    (1 - (1 / 2 : ℝ) ^ (j + 3)) ^ (n - k - 2 - j))

lemma s228e_sum (n k : ℕ) : ∑ j ∈ range (n - k - 2 + 1), s228e n k j =
    (n.choose k : ℝ) * ((n - k : ℕ) : ℝ) * ((n - k - 1 : ℕ) : ℝ) * s228g n k := by
  unfold s228g s228e
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The summand of `s228g` as a function of `j`. -/
noncomputable def s228f (n k j : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (k ^ 2 + 2 * k + 4) * (1 / 2 : ℝ) ^ (k * j) *
    (1 - (1 / 2 : ℝ) ^ k) ^ (n - k - 2 - j) * ((1 + (1 / 2 : ℝ) ^ (j + 2)) / 4) ^ j *
    (1 - (1 / 2 : ℝ) ^ (j + 3)) ^ (n - k - 2 - j)

lemma sum_S {D : Finset (Fin n)} {r y : Fin n} (hr : r ∉ D) (hy : y ∉ D) (hry : r ≠ y) :
    ∑ S ∈ (Rest D r y).powerset, pr (1 / 2) (Pat D S r y) * pr (1 / 2) (Q D S r y) =
      s228g n D.card := by
  have hterm : ∀ S ∈ (Rest D r y).powerset,
      pr (1 / 2) (Pat D S r y) * pr (1 / 2) (Q D S r y) = s228f n D.card S.card := by
    intro S hS
    have hS' := Finset.mem_powerset.1 hS
    rw [pr_Pat hr hy hry hS', pr_Q hry hS', Finset.card_sdiff_of_subset hS',
      card_Rest hr hy hry, s228f]
    ring
  rw [Finset.sum_congr rfl hterm]
  rw [Finset.sum_powerset_apply_card (s228f n D.card), card_Rest hr hy hry]
  unfold s228g
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [nsmul_eq_mul, s228f]

/-- Realising a type somewhere under some valuation. -/
def Realises (τ : T3) (E : Config n) : Prop := ∃ V : ℕ → Set (Fin n), ∃ w, tp3 (rel E) V w = τ

/-- The arrows of a configuration as coordinates. -/
def xs (E : Config n) : Fin n × Fin n → Bool := fun i => E i.1 i.2

/-- The admissible triples. -/
noncomputable def Trip (n : ℕ) : Finset (Finset (Fin n) × Fin n × Fin n) :=
  univ.filter fun t => t.1.Nonempty ∧ t.2.1 ∉ t.1 ∧ t.2.2 ∉ t.1 ∧ t.2.1 ≠ t.2.2

/-- **(a) gives the events**: realising `τ₂` on a frame in `H` gives a triple and a set `S`. -/
theorem realises_ev (E : Config n) (hH : HH (rel E)) (h : Realises tau2 E) :
    ∃ t ∈ Trip n, ∃ S ∈ (Rest t.1 t.2.1 t.2.2).powerset,
      Pat t.1 S t.2.1 t.2.2 (xs E) ∧ Q t.1 S t.2.1 t.2.2 (xs E) := by
  classical
  obtain ⟨V, r, hr⟩ := h
  obtain ⟨⟨u0, hu0⟩, hind, ⟨hrE, hrr⟩, ⟨y, hyr, hry, hyE, hyno⟩, h5, h6⟩ :=
    s228_structure (R := rel E) hH hr
  set D : Finset (Fin n) := univ.filter fun u => col V u = true with hD
  have hmem : ∀ u, u ∈ D ↔ col V u = true := fun u => by simp [hD]
  have hf : ∀ {u v : Fin n}, ¬ rel E u v → E u v = false := fun h => by simpa [rel] using h
  have hrD : r ∉ D := fun h => by rw [hmem, hrE.1] at h; exact Bool.false_ne_true h
  have hyD : y ∉ D := fun h => by rw [hmem, hyE.1] at h; exact Bool.false_ne_true h
  -- `InE` in terms of the coordinates
  have hInE : ∀ w, w ∉ D → (InE (rel E) V w ↔ ∀ d ∈ D, E w d = false) := by
    intro w hw
    have hcw : col V w = false := by
      rw [hmem] at hw; simpa using hw
    constructor
    · intro hE d hd
      refine hf fun hwd => ?_
      have h1 := hE.2 d hwd
      rw [(hmem d).1 hd] at h1
      exact absurd h1 (by simp)
    · intro hE
      refine ⟨hcw, fun d hwd => ?_⟩
      by_contra hc
      have hd : d ∈ D := (hmem d).2 (by simpa using hc)
      rw [rel, hE d hd] at hwd; exact Bool.false_ne_true hwd
  set S : Finset (Fin n) := (Rest D r y).filter fun v => ∀ d ∈ D, E v d = false with hSdef
  have hSR : S ⊆ Rest D r y := Finset.filter_subset _ _
  -- the points of `E`
  have hSxE : ∀ w ∈ Sx S r y, InE (rel E) V w := by
    intro w hw
    rcases mem_Sx.1 hw with rfl | rfl | hw
    · exact hrE
    · exact hyE
    · have := Finset.mem_filter.1 hw
      exact (hInE w (mem_Rest.1 this.1).2.2).2 this.2
  have hEin : ∀ w, InE (rel E) V w → w ∈ Sx S r y := by
    intro w hw
    by_cases hwr : w = r
    · rw [hwr]; simp [Sx]
    by_cases hwy : w = y
    · rw [hwy]; simp [Sx]
    have hwD : w ∉ D := fun h => by rw [hmem, hw.1] at h; exact Bool.false_ne_true h
    refine mem_Sx.2 (Or.inr (Or.inr (Finset.mem_filter.2 ⟨mem_Rest.2 ⟨hwr, hwy, hwD⟩, ?_⟩)))
    exact (hInE w hwD).1 hw
  refine ⟨(D, r, y), ?_, S, Finset.mem_powerset.2 hSR, ?_, ?_⟩
  · simp only [Trip, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨⟨u0, (hmem u0).2 hu0⟩, hrD, hyD, fun h => hyr h.symm⟩
  · refine ⟨?_, ?_, ?_⟩
    · rintro ⟨u, v⟩ hi
      obtain ⟨hu, hv⟩ := Finset.mem_product.1 hi
      exact hf (hind u v ((hmem u).1 hu) ((hmem v).1 hv))
    · rintro ⟨u, d⟩ hi
      obtain ⟨hu, hd⟩ := Finset.mem_product.1 hi
      have hu' := hSxE u hu
      have huD : u ∉ D := fun h => by rw [hmem, hu'.1] at h; exact Bool.false_ne_true h
      exact (hInE u huD).1 hu' d hd
    · intro v hv
      obtain ⟨hv1, hv2⟩ := Finset.mem_sdiff.1 hv
      have : ¬ ∀ d ∈ D, E v d = false := fun h => hv2 (Finset.mem_filter.2 ⟨hv1, h⟩)
      push Not at this
      obtain ⟨d, hd, hvd⟩ := this
      exact ⟨(v, d), Finset.mem_product.2 ⟨Finset.mem_singleton_self v, hd⟩,
        by simpa [xs] using hvd⟩
  · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · exact hf hrr
      · exact hf fun h => hyno y h hyE
      · exact hf fun h => hyno r h hrE
    · intro i hi
      rw [Finset.mem_singleton] at hi; subst hi
      exact hry
    · intro v hv
      have hvE := hSxE v (mem_Sx.2 (Or.inr (Or.inr hv)))
      refine ⟨fun i hi => ?_, ?_⟩
      · rw [Finset.mem_singleton] at hi; subst hi
        exact hf fun h => hyno v h hvE
      · by_cases hrv : rel E r v
        · right
          rintro ⟨u, w⟩ hi
          obtain ⟨hu, hw⟩ := Finset.mem_product.1 hi
          rw [Finset.mem_singleton] at hu; subst hu
          exact hf fun h => h5 u hrv hvE w h (hSxE w hw)
        · left
          intro i hi
          rw [Finset.mem_singleton] at hi; subst hi
          exact hf hrv
    · intro v hv
      obtain ⟨hv1, hv2⟩ := Finset.mem_sdiff.1 hv
      by_cases hrv : rel E r v
      · right
        have hvD : v ∉ D := (mem_Rest.1 hv1).2.2
        have hcv : col V v = false := by rw [hmem] at hvD; simpa using hvD
        have hvnE : ¬ InE (rel E) V v := fun h =>
          hv2 (Finset.mem_filter.2 ⟨hv1, (hInE v hvD).1 h⟩)
        obtain ⟨w, hvw, hwE⟩ := h6 v hrv hcv hvnE
        exact ⟨(v, w), Finset.mem_product.2 ⟨Finset.mem_singleton_self v, hEin w hwE⟩,
          hvw⟩
      · left
        intro i hi
        rw [Finset.mem_singleton] at hi; subst hi
        exact hf hrv

/-! ### `P(¬H)` -/

/-- **`P(¬H) ≤ n² (3/4)^{n-2}`.** -/
theorem s228_prob_notH (n : ℕ) :
    prob (1 / 2) (fun E : Config n => ¬ HH (rel E)) ≤ (n : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (n - 2) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set K : Fin n → Fin n → Fin n → Finset (Fin n × Fin n) := fun r c v => {(r, v), (v, c)}
  set A : Fin n × Fin n → Config n → Prop := fun rc E =>
    ∀ v ∈ univ \ {rc.1, rc.2}, ¬ ∀ i ∈ K rc.1 rc.2 v, xs E i = true
  calc prob (1 / 2) (fun E : Config n => ¬ HH (rel E))
      ≤ prob (1 / 2) (fun E => ∃ rc ∈ (univ : Finset (Fin n × Fin n)), A rc E) := by
        refine prob_mono hp hp1 fun E h => ?_
        simp only [HH, not_forall, not_exists] at h
        obtain ⟨r, c, h⟩ := h
        refine ⟨(r, c), Finset.mem_univ _, fun v _ hall => h v ⟨?_, ?_⟩⟩
        · exact hall (r, v) (by simp [K])
        · exact hall (v, c) (by simp [K])
    _ ≤ ∑ rc ∈ (univ : Finset (Fin n × Fin n)), prob (1 / 2) (A rc) := prob_exists_le hp hp1 _ _
    _ ≤ ∑ rc ∈ (univ : Finset (Fin n × Fin n)), (3 / 4 : ℝ) ^ (n - 2) := by
        refine Finset.sum_le_sum fun rc _ => ?_
        obtain ⟨r, c⟩ := rc
        rw [prob_eq_pr]
        have hdep : ∀ v ∈ univ \ {r, c}, Modal.Random.DependsOn
            (fun x : Fin n × Fin n → Bool => ¬ ∀ i ∈ K r c v, x i = true) ↑(K r c v) :=
          fun v _ => (Modal.S217.dep_allEq _ _).not
        have hv : ∀ v ∈ univ \ {r, c}, v ≠ r ∧ v ≠ c := fun v hv => by
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, not_or] at hv
          exact hv
        have e : pr (1 / 2) (fun x : Fin n × Fin n → Bool =>
            A (r, c) (fun u v => x (u, v))) =
            pr (1 / 2) (fun x => ∀ v ∈ univ \ {r, c}, ¬ ∀ i ∈ K r c v, x i = true) :=
          pr_congr fun x => Iff.rfl
        rw [e, pr_forall_finset _ _ _ hdep (fun v hv' v' hv'' hvv' => by
          have h1 := hv v hv'; have h2 := hv v' hv''
          rw [Finset.disjoint_coe, Finset.disjoint_left]
          rintro ⟨u, w⟩ hi hi'
          simp only [K, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hi hi'
          rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hi' with ⟨h3, h4⟩ | ⟨h3, h4⟩
          · exact hvv' h4
          · exact h2.1 h3.symm
          · exact h1.1 h3
          · exact hvv' h3)]
        have hterm : ∀ v ∈ univ \ {r, c},
            pr (1 / 2) (fun x : Fin n × Fin n → Bool => ¬ ∀ i ∈ K r c v, x i = true) = 3 / 4 := by
          intro v hv'
          have h1 := hv v hv'
          have := pr_add_not (p := (1 / 2 : ℝ)) (fun x : Fin n × Fin n → Bool =>
            ∀ i ∈ K r c v, x i = true)
          rw [pr_allTrue] at this
          have hK : (K r c v).card = 2 := by
            simp only [K]
            rw [Finset.card_insert_of_notMem (by simp [Ne.symm h1.1]), Finset.card_singleton]
          rw [hK] at this
          linarith
        rw [Finset.prod_congr rfl hterm, Finset.prod_const]
        refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
        have := Finset.card_le_two (a := r) (b := c)
        rw [Finset.card_sdiff, Finset.card_univ, Fintype.card_fin]
        have h2 : (({r, c} : Finset (Fin n)) ∩ univ).card ≤ 2 := by
          rw [Finset.inter_univ]; exact Finset.card_le_two
        omega
    _ = (n : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (n - 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast; ring

/-! ### The main bound -/

lemma dep_Pat {D S : Finset (Fin n)} {r y : Fin n} :
    Modal.Random.DependsOn (Pat D S r y) {i | i.2 ∈ D} := by
  intro x x' h
  have h' : ∀ u, ∀ d ∈ D, x (u, d) = x' (u, d) := fun u d hd => h (u, d) hd
  unfold Pat
  refine and_congr ?_ (and_congr ?_ ?_)
  · exact Modal.S217.dep_allEq _ _ x x' fun i hi =>
      h i (Finset.mem_product.1 (Finset.mem_coe.1 hi)).2
  · exact Modal.S217.dep_allEq _ _ x x' fun i hi =>
      h i (Finset.mem_product.1 (Finset.mem_coe.1 hi)).2
  · exact forall₂_congr fun v _ => Modal.S217.dep_someTrue _ x x' fun i hi =>
      h i (Finset.mem_product.1 (Finset.mem_coe.1 hi)).2

lemma dep_Q {D S : Finset (Fin n)} {r y : Fin n} (hr : r ∉ D) (hy : y ∉ D)
    (hS : S ⊆ Rest D r y) :
    Modal.Random.DependsOn (Q D S r y) {i | i.2 ∉ D} := by
  intro x x' h
  have hSx : ∀ w ∈ Sx S r y, w ∉ D := fun w hw => by
    rcases mem_Sx.1 hw with rfl | rfl | hw
    · exact hr
    · exact hy
    · exact (mem_Rest.1 (hS hw)).2.2
  have hRD : ∀ v ∈ Rest D r y, v ∉ D := fun v hv => (mem_Rest.1 hv).2.2
  have hS' : ∀ v ∈ S, v ∉ D := fun v hv => hRD v (hS hv)
  have hc : ∀ u w, w ∉ D → x (u, w) = x' (u, w) := fun u w hw => h (u, w) hw
  unfold Q Qb QS QT
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
    Finset.mem_product, and_imp, Prod.forall, Prod.exists]
  rw [hc r r hr, hc y y hy, hc y r hr, hc r y hy]
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · refine forall₂_congr fun v hv => ?_
    rw [hc y v (hS' v hv), hc r v (hS' v hv)]
    refine and_congr Iff.rfl (or_congr Iff.rfl ?_)
    exact forall_congr' fun a => forall_congr' fun b => imp_congr_right fun _ =>
      imp_congr_right fun hb => by rw [hc a b (hSx b hb)]
  · refine forall₂_congr fun v hv => ?_
    rw [hc r v (hRD v (Finset.mem_sdiff.1 hv).1)]
    refine or_congr Iff.rfl ?_
    exact exists_congr fun a => exists_congr fun b => and_congr_right fun ⟨_, hb⟩ => by
      rw [hc a b (hSx b hb)]

/-- Counting the triples. -/
lemma s228_count (n : ℕ) : ∑ t ∈ Trip n, s228g n t.1.card =
    ∑ k ∈ Icc 1 n, (n.choose k : ℝ) * ((n - k : ℕ) : ℝ) * ((n - k - 1 : ℕ) : ℝ) * s228g n k := by
  classical
  have hpairs : ∀ D : Finset (Fin n),
      (univ.filter fun p : Fin n × Fin n => p.1 ∉ D ∧ p.2 ∉ D ∧ p.1 ≠ p.2).card =
        (n - D.card) * (n - D.card - 1) := by
    intro D
    have : (univ.filter fun p : Fin n × Fin n => p.1 ∉ D ∧ p.2 ∉ D ∧ p.1 ≠ p.2) =
        Dᶜ.offDiag := by
      ext p; simp [Finset.mem_offDiag]
    rw [this, Finset.offDiag_card, Finset.card_compl, Fintype.card_fin]
    rw [Nat.mul_sub (n - D.card) (n - D.card) 1, mul_one]
  unfold Trip
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  have hinner : ∀ D : Finset (Fin n), ∑ p : Fin n × Fin n,
      (if D.Nonempty ∧ p.1 ∉ D ∧ p.2 ∉ D ∧ p.1 ≠ p.2 then s228g n D.card else 0) =
      if D.Nonempty then (((n - D.card) * (n - D.card - 1) : ℕ) : ℝ) * s228g n D.card
        else 0 := by
    intro D
    by_cases hD : D.Nonempty
    · simp only [hD, true_and, ↓reduceIte]
      rw [← Finset.sum_filter, Finset.sum_const, hpairs D, nsmul_eq_mul]
    · simp [hD]
  rw [Finset.sum_congr rfl fun D _ => hinner D, ← Finset.sum_filter]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun D : Finset (Fin n) => D.card)
    (t := Icc 1 n) (fun D hD => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hD
      simp only [Finset.mem_Icc]
      exact ⟨Finset.card_pos.2 hD, by simpa using Finset.card_le_univ D⟩)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).1
  have hfib : (univ.filter (fun D : Finset (Fin n) => D.Nonempty)).filter
      (fun D => D.card = k) = powersetCard k univ := by
    ext D
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ]
    exact ⟨fun h => h.2, fun h => ⟨Finset.card_pos.1 (by omega), h⟩⟩
  rw [hfib]
  have hterm : ∀ D ∈ powersetCard k (univ : Finset (Fin n)),
      (((n - D.card) * (n - D.card - 1) : ℕ) : ℝ) * s228g n D.card =
        (((n - k) * (n - k - 1) : ℕ) : ℝ) * s228g n k := by
    intro D hD
    rw [(Finset.mem_powersetCard.1 hD).2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- **S228(b) for `τ₂`**, the union bound. -/
theorem s228_union (n : ℕ) :
    prob (1 / 2) (fun E : Config n => Realises tau2 E) ≤
      (n : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (n - 2) +
        ∑ k ∈ Icc 1 n, ∑ j ∈ range (n - k - 2 + 1), s228e n k j := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set B : (Finset (Fin n) × Fin n × Fin n) → Config n → Prop := fun t E =>
    ∃ S ∈ (Rest t.1 t.2.1 t.2.2).powerset,
      Pat t.1 S t.2.1 t.2.2 (xs E) ∧ Q t.1 S t.2.1 t.2.2 (xs E)
  have hB : ∀ t ∈ Trip n, prob (1 / 2) (B t) ≤ s228g n t.1.card := by
    intro t ht
    obtain ⟨D, r, y⟩ := t
    simp only [Trip, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    obtain ⟨-, hr, hy, hry⟩ := ht
    refine (prob_exists_le hp hp1 _ _).trans (le_of_eq ?_)
    rw [← sum_S hr hy hry]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hS' := Finset.mem_powerset.1 hS
    rw [prob_eq_pr, ← pr_and dep_Pat (dep_Q hr hy hS') (by
      rw [Set.disjoint_left]; intro i h1 h2; exact h2 h1)]
    exact pr_congr fun x => Iff.rfl
  calc prob (1 / 2) (fun E : Config n => Realises tau2 E)
      ≤ prob (1 / 2) (fun E : Config n => ¬ HH (rel E) ∨ ∃ t ∈ Trip n, B t E) := by
        refine prob_mono hp hp1 fun E h => ?_
        by_cases hH : HH (rel E)
        · exact Or.inr (realises_ev E hH h)
        · exact Or.inl hH
    _ ≤ prob (1 / 2) (fun E : Config n => ¬ HH (rel E)) +
          prob (1 / 2) (fun E : Config n => ∃ t ∈ Trip n, B t E) := prob_or_le hp hp1 _ _
    _ ≤ (n : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (n - 2) + ∑ t ∈ Trip n, s228g n t.1.card := by
        refine add_le_add (s228_prob_notH n) ?_
        exact (prob_exists_le hp hp1 _ _).trans (Finset.sum_le_sum hB)
    _ = _ := by
        congr 1
        rw [Finset.sum_congr rfl fun k _ => s228e_sum n k]
        exact s228_count n

end Modal.S228
