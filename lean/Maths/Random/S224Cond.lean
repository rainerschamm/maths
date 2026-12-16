import Maths.Random.S224Part

/-!
# S224: conditioning on the classes and the parts

The book's proof of Lemma B conditions on the sets `S_I` and `N_π` ("Condition on the sets `S_I`
and `N_π`", "condition on all the clusters"). Here this is done exactly: the key
`key x = (Ncls x, SpK x)` records, for every outside point, whether it is bulk and otherwise its
profile, and for every point of `S` its part. Given `D_Z` and `key x = y`:

* the event is a product (`cond_iff`): `Pre ∧ SpEq y.2 ∧ ∀ v outside, ok v ∧ cls v = y.1 v`;
* per-point events on `Kp v ∪ Kx v` (`Kx v` arrows into `v` from non-roles, or from `v` to
  outside points, pairwise disjoint) factorise (`pr_prodC`, `pr_prodC_le`);
* events on the remaining coordinates are independent of it (`pr_indepC`);
* the bounds are summed over the values `y` (`pr_sum_key`).
-/

set_option linter.unusedSectionVars false

namespace Modal.S224

open Modal.S223 Modal.Random Modal.S236 Finset
open Modal.S207 (Rx)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (d : Dat ι) {n : ℕ}
variable (S : Finset (Fin n)) (ρ : ι → Fin n)

/-- The class of an outside point: `none` if bulk, else its profile. -/
noncomputable def cls (v : Fin n) (x : St n) : Option (ι → Bool) := by
  classical exact if bulk S v x then none else some (ob ρ v x)

/-- The classes of all points. -/
noncomputable def Ncls (x : St n) : Fin n → Option (ι → Bool) := by
  classical exact fun u => if u ∈ Zs S ρ then none else cls S ρ u x

/-- The parts of the points of `S`. -/
noncomputable def SpK (x : St n) : Fin n → ι → Bool := by
  classical exact fun a => if a ∈ S then Spart d ρ x a else fun _ => false

/-- The key. -/
noncomputable def key (x : St n) : (Fin n → Option (ι → Bool)) × (Fin n → ι → Bool) :=
  (Ncls S ρ x, SpK d S ρ x)

/-- The arrows from `S` to `P₀` have the values `s₀`. -/
def SpEq (s₀ : Fin n → ι → Bool) (x : St n) : Prop :=
  ∀ a ∈ S, ∀ j, d.cin j = false → x (a, ρ j) = s₀ a j

/-- The coordinates of `SpEq`. -/
def SPset : Finset (Fin n × Fin n) := S ×ˢ (P0 d).image ρ

/-- The class `N_π` of a key. -/
noncomputable def N0 (y : (Fin n → Option (ι → Bool)) × (Fin n → ι → Bool)) (π : ι → Bool) :
    Finset (Fin n) := by
  classical exact (Zs S ρ)ᶜ.filter fun v => y.1 v = some π

/-- The outside points that are not bulk, for a key. -/
noncomputable def Nb (y : (Fin n → Option (ι → Bool)) × (Fin n → ι → Bool)) :
    Finset (Fin n) := by
  classical exact (Zs S ρ)ᶜ.filter fun v => y.1 v ≠ none

/-- The part `S_I` of a key. -/
noncomputable def S0 (y : (Fin n → Option (ι → Bool)) × (Fin n → ι → Bool)) (I : ι → Bool) :
    Finset (Fin n) := by
  classical exact S.filter fun a => y.2 a = I

variable {d S ρ} {k : ℕ} {x : St n}

lemma cls_eq_none {v : Fin n} : cls S ρ v x = none ↔ bulk S v x := by
  unfold cls; split_ifs with h <;> simp [h]

lemma cls_eq_some {v : Fin n} {π : ι → Bool} :
    cls S ρ v x = some π ↔ ¬ bulk S v x ∧ ob ρ v x = π := by
  unfold cls; split_ifs with h <;> simp [h]

lemma dep_cls (v : Fin n) (c : Option (ι → Bool)) :
    Modal.Random.DependsOn (fun x : St n => cls S ρ v x = c) ↑(Kp S ρ v) := by
  intro x y h
  have hb := dep_bulk (S := S) (ρ := ρ) v x y h
  by_cases h1 : bulk S v x
  · have h2 := hb.1 h1; simp [cls, h1, h2]
  · have h2 : ¬ bulk S v y := fun h2 => h1 (hb.2 h2); simp [cls, h1, h2, ob_eq h]

lemma mem_N0 {y : (Fin n → Option (ι → Bool)) × (Fin n → ι → Bool)} {π : ι → Bool}
    {v : Fin n} : v ∈ N0 S ρ y π ↔ v ∉ Zs S ρ ∧ y.1 v = some π := by
  classical unfold N0; simp

lemma mem_Nb {y : (Fin n → Option (ι → Bool)) × (Fin n → ι → Bool)} {v : Fin n} :
    v ∈ Nb S ρ y ↔ v ∉ Zs S ρ ∧ y.1 v ≠ none := by
  classical unfold Nb; simp

lemma mem_S0 {y : (Fin n → Option (ι → Bool)) × (Fin n → ι → Bool)} {I : ι → Bool}
    {a : Fin n} : a ∈ S0 S y I ↔ a ∈ S ∧ y.2 a = I := by
  classical unfold S0; simp

/-- Under `key x = y` the classes are those of the key. -/
lemma Nset_eq {y : (Fin n → Option (ι → Bool)) × (Fin n → ι → Bool)}
    (h : key d S ρ x = y) (π : ι → Bool) : Nset S ρ π x = N0 S ρ y π := by
  ext v
  rw [mem_Nset, mem_N0, ← h]
  simp only [key, Ncls]
  constructor
  · rintro ⟨hv, hb, ho⟩; exact ⟨hv, by rw [if_neg hv]; exact cls_eq_some.2 ⟨hb, ho⟩⟩
  · rintro ⟨hv, hc⟩; rw [if_neg hv] at hc; exact ⟨hv, cls_eq_some.1 hc⟩

lemma Spart_eq {y : (Fin n → Option (ι → Bool)) × (Fin n → ι → Bool)}
    (h : key d S ρ x = y) {a : Fin n} (ha : a ∈ S) : Spart d ρ x a = y.2 a := by
  rw [← h]; simp [key, SpK, ha]

lemma Sset_eq {y : (Fin n → Option (ι → Bool)) × (Fin n → ι → Bool)}
    (h : key d S ρ x = y) (I : ι → Bool) :
    S.filter (fun a => Spart d ρ x a = I) = S0 S y I := by
  ext a; rw [mem_filter, mem_S0]
  exact ⟨fun ⟨ha, e⟩ => ⟨ha, (Spart_eq h ha) ▸ e⟩, fun ⟨ha, e⟩ => ⟨ha, (Spart_eq h ha) ▸ e⟩⟩

/-- **The conditioned event as a product.** -/
lemma cond_iff {y : (Fin n → Option (ι → Bool)) × (Fin n → ι → Bool)} {x₀ : St n}
    (hy : key d S ρ x₀ = y) (x : St n) :
    (D d S ρ x ∧ key d S ρ x = y) ↔
      Pre d S ρ x ∧ SpEq d S ρ y.2 x ∧ ∀ v ∈ (Zs S ρ)ᶜ, ok d S ρ v x ∧ cls S ρ v x = y.1 v := by
  subst hy
  constructor
  · rintro ⟨⟨hP, hok⟩, hk⟩
    refine ⟨hP, fun a ha j hj => ?_, fun v hv => ⟨hok v hv, ?_⟩⟩
    · have := congrFun (congrFun (congrArg Prod.snd hk) a) j
      simp only [key, SpK, ha, if_true, Spart, hj, Bool.false_eq_true, if_false] at this
      rw [this]; simp [key, SpK, ha, Spart, hj]
    · have := congrFun (congrArg Prod.fst hk) v
      simp only [key, Ncls, mem_compl.1 hv, if_false] at this
      rw [this]; simp [key, Ncls, mem_compl.1 hv]
  · rintro ⟨hP, hS, h⟩
    refine ⟨⟨hP, fun v hv => (h v hv).1⟩, ?_⟩
    simp only [key, Prod.mk.injEq]
    constructor
    · funext u
      simp only [Ncls]
      split_ifs with hu
      · rfl
      · rw [(h u (mem_compl.2 hu)).2]; simp [key, Ncls, hu]
    · funext a
      simp only [SpK]
      split_ifs with ha
      · funext j
        simp only [Spart]
        split_ifs with hj
        · rfl
        · rw [hS a ha j (by simpa using hj)]; simp [key, SpK, ha, Spart, hj]
      · rfl

lemma dep_SpEq (s₀ : Fin n → ι → Bool) :
    Modal.Random.DependsOn (SpEq d S ρ s₀) ↑(SPset d S ρ) := by
  intro x y h
  unfold SpEq
  refine forall₂_congr fun a ha => forall_congr' fun j => imp_congr_right fun hj => ?_
  rw [h (a, ρ j) (mem_coe.2 (mem_product.2 ⟨ha, mem_image.2 ⟨j, by simp [P0, hj], rfl⟩⟩))]

/-- The admissible extra coordinates of a point. -/
def KxOK (S : Finset (Fin n)) (ρ : ι → Fin n) (Kx : Fin n → Finset (Fin n × Fin n)) : Prop :=
  (∀ v ∉ Zs S ρ, ∀ a ∈ Kx v, (a.2 = v ∧ a.1 ∉ univ.image ρ) ∨ (a.1 = v ∧ a.2 ∉ Zs S ρ)) ∧
  (∀ v ∉ Zs S ρ, ∀ v' ∉ Zs S ρ, v ≠ v' → Disjoint (Kx v) (Kx v'))

lemma KxOK_Kp {Kx : Fin n → Finset (Fin n × Fin n)} (hK : KxOK S ρ Kx) {v v' : Fin n}
    (hv : v ∉ Zs S ρ) (hv' : v' ∉ Zs S ρ) : Disjoint (Kx v) (Kp S ρ v') := by
  rw [disjoint_left]
  intro a h1 h2
  rcases Kp_cases h2 with ⟨f1, f2⟩ | ⟨f1, f2⟩
  · rcases hK.1 v hv a h1 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1] at f2; exact hv f2
    · exact e2 f2
  · rcases hK.1 v hv a h1 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact e2 f2
    · rw [e1] at f2; exact hv (image_sub_Zs f2)

lemma notMem_SP_of_O {a : Fin n × Fin n} (h : a.1 ∉ Zs S ρ ∨ a.2 ∉ Zs S ρ) :
    a ∉ SPset d S ρ ∪ PreSet d S ρ := by
  intro ha
  have hsub : a.1 ∈ Zs S ρ ∧ a.2 ∈ Zs S ρ := by
    rcases mem_union.1 ha with h1 | h1
    · obtain ⟨h1, h2⟩ := mem_product.1 h1
      obtain ⟨j, -, hj⟩ := mem_image.1 h2
      exact ⟨S_sub_Zs h1, hj ▸ rho_mem_Zs j⟩
    · exact PreSet_sub a h1
  rcases h with h | h
  · exact h hsub.1
  · exact h hsub.2

lemma disj_block_C {Kx : Fin n → Finset (Fin n × Fin n)} (hK : KxOK S ρ Kx) {v v' : Fin n}
    (hv : v ∉ Zs S ρ) (hv' : v' ∉ Zs S ρ) (h : v ≠ v') :
    Disjoint (Kp S ρ v ∪ Kx v) (Kp S ρ v' ∪ Kx v') := by
  rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
  exact ⟨⟨disj_Kp hv hv' h, (KxOK_Kp hK hv' hv).symm⟩, KxOK_Kp hK hv hv', hK.2 v hv v' hv' h⟩

lemma Kp_notMem_SP {v : Fin n} (hv : v ∉ Zs S ρ) {a : Fin n × Fin n} (ha : a ∈ Kp S ρ v) :
    a ∉ SPset d S ρ ∪ PreSet d S ρ := by
  refine notMem_SP_of_O ?_
  rcases Kp_cases ha with ⟨f1, -⟩ | ⟨f1, -⟩
  · exact Or.inl (f1 ▸ hv)
  · exact Or.inr (f1 ▸ hv)

lemma Kx_notMem_SP {Kx : Fin n → Finset (Fin n × Fin n)} (hK : KxOK S ρ Kx) {v : Fin n}
    (hv : v ∉ Zs S ρ) {a : Fin n × Fin n} (ha : a ∈ Kx v) :
    a ∉ SPset d S ρ ∪ PreSet d S ρ := by
  refine notMem_SP_of_O ?_
  rcases hK.1 v hv a ha with ⟨e1, -⟩ | ⟨-, e2⟩
  · exact Or.inr (e1 ▸ hv)
  · exact Or.inr e2

lemma dep_PreSp (s₀ : Fin n → ι → Bool) :
    Modal.Random.DependsOn (fun x => Pre d S ρ x ∧ SpEq d S ρ s₀ x)
      ↑(SPset d S ρ ∪ PreSet d S ρ) :=
  (dep_Pre.and (dep_SpEq s₀)).mono (by
    intro a; simp only [coe_union, Set.mem_union]; tauto)

/-- **The product formula given the key.** -/
theorem pr_prodC (s₀ : Fin n → ι → Bool) (F : Fin n → St n → Prop)
    (Kx : Fin n → Finset (Fin n × Fin n)) (hK : KxOK S ρ Kx)
    (hF : ∀ v ∉ Zs S ρ, Modal.Random.DependsOn (F v) ↑(Kp S ρ v ∪ Kx v)) :
    pr (1 / 2) (fun x => (Pre d S ρ x ∧ SpEq d S ρ s₀ x) ∧ ∀ v ∈ (Zs S ρ)ᶜ, F v x) =
      pr (1 / 2) (fun x => Pre d S ρ x ∧ SpEq d S ρ s₀ x) *
        ∏ v ∈ (Zs S ρ)ᶜ, pr (1 / 2) (F v) := by
  have hall := pr_forall_finset (p := (1 / 2 : ℝ)) (Zs S ρ)ᶜ F (fun v => ↑(Kp S ρ v ∪ Kx v))
    (fun v hv => hF v (mem_compl.1 hv)) (fun v hv v' hv' h => by
      rw [Finset.disjoint_coe]; exact disj_block_C hK (mem_compl.1 hv) (mem_compl.1 hv') h)
  rw [← hall]
  refine pr_and (dep_PreSp s₀)
    (Modal.Random.DependsOn.forall_finset _ F _ fun v hv => hF v (mem_compl.1 hv)) ?_
  refine Set.disjoint_iUnion₂_right.2 fun v hv => ?_
  rw [Finset.disjoint_coe, disjoint_left]
  intro a h1 h2
  rcases mem_union.1 h2 with h2 | h2
  · exact Kp_notMem_SP (mem_compl.1 hv) h2 h1
  · exact Kx_notMem_SP hK (mem_compl.1 hv) h2 h1

/-- **Comparison of two products given the key.** -/
lemma pr_prodC_le (s₀ : Fin n → ι → Bool) (F G : Fin n → St n → Prop)
    (KF KG : Fin n → Finset (Fin n × Fin n)) (hKF : KxOK S ρ KF) (hKG : KxOK S ρ KG)
    (hF : ∀ v ∉ Zs S ρ, Modal.Random.DependsOn (F v) ↑(Kp S ρ v ∪ KF v))
    (hG : ∀ v ∉ Zs S ρ, Modal.Random.DependsOn (G v) ↑(Kp S ρ v ∪ KG v))
    (c : Fin n → ℝ) (hc : ∀ v ∉ Zs S ρ, pr (1 / 2) (F v) ≤ c v * pr (1 / 2) (G v)) :
    pr (1 / 2) (fun x => (Pre d S ρ x ∧ SpEq d S ρ s₀ x) ∧ ∀ v ∈ (Zs S ρ)ᶜ, F v x) ≤
      pr (1 / 2) (fun x => (Pre d S ρ x ∧ SpEq d S ρ s₀ x) ∧ ∀ v ∈ (Zs S ρ)ᶜ, G v x) *
        ∏ v ∈ (Zs S ρ)ᶜ, c v := by
  rw [pr_prodC s₀ F KF hKF hF, pr_prodC s₀ G KG hKG hG, mul_assoc, ← prod_mul_distrib]
  refine mul_le_mul_of_nonneg_left ?_ (pr_nonneg' _)
  refine Finset.prod_le_prod₀ (fun v _ => pr_nonneg' _) fun v hv => ?_
  rw [mul_comm]; exact hc v (mem_compl.1 hv)

/-- **An event on the other coordinates is independent of the conditioned product.** -/
lemma pr_indepC (s₀ : Fin n → ι → Bool) (F : Fin n → St n → Prop)
    (hF : ∀ v ∉ Zs S ρ, Modal.Random.DependsOn (F v) ↑(Kp S ρ v)) (X : St n → Prop)
    (K : Finset (Fin n × Fin n)) (hX : Modal.Random.DependsOn X ↑K)
    (hK : ∀ a ∈ K, a ∉ SPset d S ρ ∪ PreSet d S ρ ∧ ∀ v ∉ Zs S ρ, a ∉ Kp S ρ v) :
    pr (1 / 2) (fun x => ((Pre d S ρ x ∧ SpEq d S ρ s₀ x) ∧ ∀ v ∈ (Zs S ρ)ᶜ, F v x) ∧ X x) =
      pr (1 / 2) (fun x => (Pre d S ρ x ∧ SpEq d S ρ s₀ x) ∧ ∀ v ∈ (Zs S ρ)ᶜ, F v x) *
        pr (1 / 2) X := by
  refine pr_and ((dep_PreSp s₀).and
    (Modal.Random.DependsOn.forall_finset _ F (fun v => ↑(Kp S ρ v))
      fun v hv => hF v (mem_compl.1 hv))) hX ?_
  rw [Set.disjoint_union_left]
  refine ⟨?_, Set.disjoint_iUnion₂_left.2 fun v hv => ?_⟩
  · rw [Finset.disjoint_coe, disjoint_left]; exact fun a h1 h2 => (hK a h2).1 h1
  · rw [Finset.disjoint_coe, disjoint_left]
    exact fun a h1 h2 => (hK a h2).2 v (mem_compl.1 hv) h1

/-- **Summing over the keys.** -/
lemma pr_sum_key (hv : Valid S ρ k)
    (P : (Fin n → Option (ι → Bool)) × (Fin n → ι → Bool) → Prop)
    (Bad : (Fin n → Option (ι → Bool)) × (Fin n → ι → Bool) → St n → Prop) {β : ℝ}
    (hβ : 0 ≤ β)
    (h : ∀ x₀ : St n, P (key d S ρ x₀) →
      pr (1 / 2) (fun x => (D d S ρ x ∧ key d S ρ x = key d S ρ x₀) ∧ Bad (key d S ρ x₀) x) ≤
        β * pr (1 / 2) (fun x => D d S ρ x ∧ key d S ρ x = key d S ρ x₀)) :
    pr (1 / 2) (fun x => D d S ρ x ∧ P (key d S ρ x) ∧ Bad (key d S ρ x) x) ≤
      β * PD d n k := by
  classical
  rw [← pr_D hv]
  rw [pr_eq_sum_value (key d S ρ) (fun y x => D d S ρ x ∧ P y ∧ Bad y x),
    pr_eq_sum_value (key d S ρ) (fun _ x => D d S ρ x), Finset.mul_sum]
  refine Finset.sum_le_sum fun y hy => ?_
  obtain ⟨x₀, -, rfl⟩ := mem_image.1 hy
  by_cases hP : P (key d S ρ x₀)
  · have := h x₀ hP
    calc pr (1 / 2) (fun x => key d S ρ x = key d S ρ x₀ ∧ D d S ρ x ∧ P (key d S ρ x₀) ∧
          Bad (key d S ρ x₀) x)
        = pr (1 / 2) (fun x => (D d S ρ x ∧ key d S ρ x = key d S ρ x₀) ∧
          Bad (key d S ρ x₀) x) := pr_congr fun x => by tauto
      _ ≤ _ := this
      _ = _ := by congr 1; exact pr_congr fun x => by tauto
  · have h0 : pr (1 / 2) (fun x => key d S ρ x = key d S ρ x₀ ∧ D d S ρ x ∧
        P (key d S ρ x₀) ∧ Bad (key d S ρ x₀) x) = 0 := by
      rw [pr_congr (B := fun _ => False) (fun x => by tauto)]
      unfold pr; simp
    rw [h0]
    exact mul_nonneg hβ (pr_nonneg' _)

end Modal.S224
