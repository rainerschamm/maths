import Maths.Random.S224Key

/-!
# S224: the failures of `H_Z` given the key (the book's Lemma B, (P3) to (P6))

Given `D_Z ∧ key x = y` (`Cnd y`), `¬ H_Z` implies one of six failures written with the key
(`fail_of_not_Hev`); each has a bound `P(Cnd ∧ failure) ≤ P(Cnd) β_i(y)`:

* (P3) a point of `S` (`bnd3S`) or an outside point that is not bulk (`bnd3O`) misses a class:
  `2^{-|N_π|}` each;
* (P4) a role with `cout = 0` misses a part (`bnd4`): `2^{-|S_I|}`;
* (P5) no bulk point of the label `(K, o, M)` that all roles see (`bnd5`), and (P6) none that a
  given point that is not a role sees (`bnd6`): `(1 - c)^{|U|}` with `U` the bulk points of the
  key and `c ≥ 4^{-s} 2^{-|K| - |Π∖M|} 2^{-|S_A| - |N_B|}` (`S_A` the points of `S` in parts
  outside `K`, `N_B` the points of the classes in `M`);
* (P5) a bulk point with a label `(K, M)` with `δ(K, M) ≥ 1` (`bnd7`): `2 · 2^{-|S_A| - |N_B|}`.
-/

set_option linter.unusedSectionVars false

namespace Modal.S224

open Modal.S223 Modal.Random Modal.S236 Finset
open Modal.S207 (Rx)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : Dat ι} {n : ℕ}
variable {S : Finset (Fin n)} {ρ : ι → Fin n} {k : ℕ}

variable (d) in
/-- The admissible bulk labels. -/
noncomputable def Tri (θ : ℝ) : Finset (Finset (ι → Bool) × (ι → Bool) × Finset (ι → Bool)) := by
  classical exact univ.filter fun t => vBlk d θ t.1 t.2.2

variable (d) in
/-- The labels `(K, M)` with `δ(K, M) ≥ 1`. -/
noncomputable def BadP (θ : ℝ) : Finset (Finset (ι → Bool) × Finset (ι → Bool)) := by
  classical exact univ.filter fun KM =>
    KM.1.Nonempty ∧ KM.1 ⊆ parts d ∧ KM.2 ⊆ Pi d ∧ 1 ≤ del d θ KM.1 KM.2

variable (S) in
/-- `Kset` from the key. -/
noncomputable def K0 (y : KeyT ι n) (v : Fin n) (x : St n) : Finset (ι → Bool) := by
  classical exact (S.filter fun a => x (v, a) = true).image y.2

variable (d S ρ) in
/-- `Mset` from the key. -/
noncomputable def M0 (y : KeyT ι n) (v : Fin n) (x : St n) : Finset (ι → Bool) := by
  classical exact (Pi d).filter fun π => ∀ e ∈ N0 S ρ y π, x (v, e) = false

variable (S) in
/-- The points of `S` in parts outside `K`. -/
noncomputable def SA (y : KeyT ι n) (K : Finset (ι → Bool)) : Finset (Fin n) := by
  classical exact S.filter fun a => y.2 a ∉ K

variable (S ρ) in
/-- The points of the classes in `M`. -/
noncomputable def NB (y : KeyT ι n) (M : Finset (ι → Bool)) : Finset (Fin n) := by
  classical exact (Zs S ρ)ᶜ.filter fun e => ∃ π ∈ M, y.1 e = some π

variable (d S ρ) in
/-- The event of (P5). -/
def Q5 (y : KeyT ι n) (t : Finset (ι → Bool) × (ι → Bool) × Finset (ι → Bool)) (v : Fin n)
    (x : St n) : Prop :=
  bulk S v x ∧ K0 S y v x = t.1 ∧ ob ρ v x = t.2.1 ∧ M0 d S ρ y v x = t.2.2 ∧
    ∀ j, x (ρ j, v) = true

variable (d S ρ) in
/-- The event of (P6). -/
def Q6 (y : KeyT ι n) (w : Fin n) (t : Finset (ι → Bool) × (ι → Bool) × Finset (ι → Bool))
    (v : Fin n) (x : St n) : Prop :=
  v ≠ w ∧ bulk S v x ∧ K0 S y v x = t.1 ∧ ob ρ v x = t.2.1 ∧ M0 d S ρ y v x = t.2.2 ∧
    x (w, v) = true

variable (d S ρ) in
/-- The event of (P5) for `δ ≥ 1`. -/
def B7 (y : KeyT ι n) (KM : Finset (ι → Bool) × Finset (ι → Bool)) (v : Fin n) (x : St n) :
    Prop :=
  bulk S v x ∧ K0 S y v x = KM.1 ∧ M0 d S ρ y v x = KM.2

lemma mem_K0 {y : KeyT ι n} {v : Fin n} {x : St n} {I : ι → Bool} :
    I ∈ K0 S y v x ↔ ∃ a ∈ S, x (v, a) = true ∧ y.2 a = I := by
  classical unfold K0; simp [and_assoc]

lemma mem_M0 {y : KeyT ι n} {v : Fin n} {x : St n} {π : ι → Bool} :
    π ∈ M0 d S ρ y v x ↔ π ∈ Pi d ∧ ∀ e ∈ N0 S ρ y π, x (v, e) = false := by
  classical unfold M0; simp

lemma mem_SA {y : KeyT ι n} {K : Finset (ι → Bool)} {a : Fin n} :
    a ∈ SA S y K ↔ a ∈ S ∧ y.2 a ∉ K := by
  classical unfold SA; simp

lemma mem_NB {y : KeyT ι n} {M : Finset (ι → Bool)} {e : Fin n} :
    e ∈ NB S ρ y M ↔ e ∉ Zs S ρ ∧ ∃ π ∈ M, y.1 e = some π := by
  classical unfold NB; simp

lemma Kset_eq {y : KeyT ι n} {x : St n} (h : key d S ρ x = y) (v : Fin n) :
    Kset d S ρ v x = K0 S y v x := by
  ext I; rw [mem_Kset, mem_K0]
  exact exists_congr fun a => and_congr_right fun ha => and_congr_right fun _ => by
    rw [Spart_eq h ha]

lemma Mset_eq {y : KeyT ι n} {x : St n} (h : key d S ρ x = y) (v : Fin n) :
    Mset d S ρ v x = M0 d S ρ y v x := by
  ext π; rw [mem_Mset, mem_M0, Nset_eq h]

/-! ## The reduction -/

/-- **`¬ H_Z` gives one of six failures.** -/
theorem fail_of_not_Hev {θ : ℝ} {y : KeyT ι n} {x : St n}
    (hC : Cnd d S ρ y x) (hS0 : ∀ I ∈ parts d, (S0 S y I).Nonempty) (hH : ¬ Hev d S ρ θ x) :
    (∃ a ∈ S, ∃ π ∈ Pi d, ∀ e ∈ N0 S ρ y π, x (a, e) = false) ∨
    (∃ u ∈ Nb S ρ y, ∃ π ∈ Pi d, ∀ e ∈ N0 S ρ y π, x (u, e) = false) ∨
    (∃ j ∈ univ.filter (fun j => d.cout j = false), ∃ I ∈ parts d,
      ∀ a ∈ S0 S y I, x (ρ j, a) = false) ∨
    (∃ t ∈ Tri d θ, ¬ ∃ v ∉ Zs S ρ, Q5 d S ρ y t v x) ∨
    (∃ w ∈ univ.filter (fun w => w ∉ univ.image ρ), ∃ t ∈ Tri d θ,
      ¬ ∃ v ∉ Zs S ρ, Q6 d S ρ y w t v x) ∨
    (∃ v ∈ (Zs S ρ)ᶜ, ∃ KM ∈ BadP d θ, B7 d S ρ y KM v x) := by
  classical
  obtain ⟨hD, hk⟩ := hC
  by_contra hno
  simp only [not_or, not_exists, not_and, not_not, not_forall] at hno
  obtain ⟨n3S, n3O, n4, n5, n6, n7⟩ := hno
  apply hH
  refine ⟨fun I hI => ?_, fun a ha π hπ => ?_, fun u hu hb π hπ => ?_, fun j hj I hI => ?_,
    fun K o M hKM => ?_, fun w hw K o M hKM => ?_, fun v hv' hb => ?_⟩
  · obtain ⟨a, ha⟩ := hS0 I hI
    obtain ⟨haS, e⟩ := mem_S0.1 ha
    exact ⟨a, haS, by rw [Spart_eq hk haS, e]⟩
  · obtain ⟨e, he, hx⟩ := n3S a ha π hπ
    exact ⟨e, by rw [Nset_eq hk]; exact he, by simpa using hx⟩
  · have hu' : u ∈ Nb S ρ y := by
      rw [mem_Nb, ← hk]
      refine ⟨hu, ?_⟩
      simp only [key, Ncls, if_neg hu]
      rw [Ne, cls_eq_none]; exact hb
    obtain ⟨e, he, hx⟩ := n3O u hu' π hπ
    exact ⟨e, by rw [Nset_eq hk]; exact he, by simpa using hx⟩
  · obtain ⟨a, ha, hx⟩ := n4 j (by simpa using hj) I hI
    obtain ⟨haS, e⟩ := mem_S0.1 ha
    exact ⟨a, haS, by rw [Spart_eq hk haS, e], by simpa using hx⟩
  · obtain ⟨v, hvZ, hb, hK, ho, hM, hx⟩ := n5 (K, o, M) (by simp [Tri, hKM])
    exact ⟨v, hvZ, hb, by rw [Kset_eq hk]; exact hK, ho, by rw [Mset_eq hk]; exact hM, hx⟩
  · obtain ⟨v, hvZ, -, hb, hK, ho, hM, hx⟩ := n6 w (by simpa using hw) (K, o, M)
      (by simp [Tri, hKM])
    exact ⟨v, hvZ, hb, by rw [Kset_eq hk]; exact hK, ho, by rw [Mset_eq hk]; exact hM, hx⟩
  · by_contra hlt
    push Not at hlt
    have hmem : (Kset d S ρ v x, Mset d S ρ v x) ∈ BadP d θ := by
      simp only [BadP, mem_filter, mem_univ, true_and]
      refine ⟨?_, fun I hI => ?_, fun π hπ => (mem_Mset.1 hπ).1, hlt⟩
      · obtain ⟨a, ha, hx⟩ := hb
        exact ⟨Spart d ρ x a, mem_Kset.2 ⟨a, ha, hx, rfl⟩⟩
      obtain ⟨a, -, -, rfl⟩ := mem_Kset.1 hI
      exact mem_parts.2 (vPart_Spart a)
    have := n7 v (mem_compl.2 hv') _ hmem
    exact this ⟨hb, by rw [← Kset_eq hk], by rw [← Mset_eq hk]⟩

/-! ## The bounds -/

/-- A union bound inside the conditioned event. -/
lemma pr_cnd_exists_le {y : KeyT ι n} {κ : Type*} (s : Finset κ) (A : κ → St n → Prop)
    (b : κ → ℝ) (h : ∀ i ∈ s, pr (1 / 2) (fun x => Cnd d S ρ y x ∧ A i x) ≤
      pr (1 / 2) (Cnd d S ρ y) * b i) :
    pr (1 / 2) (fun x => Cnd d S ρ y x ∧ ∃ i ∈ s, A i x) ≤
      pr (1 / 2) (Cnd d S ρ y) * ∑ i ∈ s, b i := by
  rw [pr_congr (B := fun x => ∃ i ∈ s, Cnd d S ρ y x ∧ A i x) (fun x => by
    constructor
    · rintro ⟨h1, i, hi, h2⟩; exact ⟨i, hi, h1, h2⟩
    · rintro ⟨i, hi, h1, h2⟩; exact ⟨h1, i, hi, h2⟩), Finset.mul_sum]
  exact (pr_exists_le half_pos' half_le_one' _ _).trans (Finset.sum_le_sum h)

/-- (P3) for the points of `S`. -/
lemma bnd3S (hv : Valid S ρ k) {y : KeyT ι n} {x₀ : St n} (hy : key d S ρ x₀ = y) :
    pr (1 / 2) (fun x => Cnd d S ρ y x ∧
      ∃ a ∈ S, ∃ π ∈ Pi d, ∀ e ∈ N0 S ρ y π, x (a, e) = false) ≤
      pr (1 / 2) (Cnd d S ρ y) * ∑ a ∈ S, ∑ π ∈ Pi d, (1 / 2) ^ (N0 S ρ y π).card := by
  refine pr_cnd_exists_le _ _ _ fun a ha => pr_cnd_exists_le _ _ _ fun π _ => ?_
  have h := pr_cnd_miss hy ({a} ×ˢ N0 S ρ y π) (fun c hc => by
    obtain ⟨h1, h2⟩ := mem_product.1 hc
    rw [mem_singleton] at h1
    have h2' := (mem_N0.1 h2).1
    refine ⟨notMem_SP_of_O (Or.inr h2'), fun v hv' hK => ?_⟩
    rcases Kp_cases hK with ⟨-, e2⟩ | ⟨-, e2⟩
    · exact h2' e2
    · exact notMem_image_of_S hv (h1 ▸ ha) e2)
  rw [card_product, card_singleton, one_mul] at h
  rw [← h]
  exact le_of_eq (pr_congr fun x => by simp)

/-- (P3) for the outside points that are not bulk. -/
lemma bnd3O {y : KeyT ι n} {x₀ : St n} (hy : key d S ρ x₀ = y) :
    pr (1 / 2) (fun x => Cnd d S ρ y x ∧
      ∃ u ∈ Nb S ρ y, ∃ π ∈ Pi d, ∀ e ∈ N0 S ρ y π, x (u, e) = false) ≤
      pr (1 / 2) (Cnd d S ρ y) * ∑ u ∈ Nb S ρ y, ∑ π ∈ Pi d, (1 / 2) ^ (N0 S ρ y π).card := by
  refine pr_cnd_exists_le _ _ _ fun u hu => pr_cnd_exists_le _ _ _ fun π _ => ?_
  have hu' := (mem_Nb.1 hu).1
  have h := pr_cnd_miss hy ({u} ×ˢ N0 S ρ y π) (fun c hc => by
    obtain ⟨h1, h2⟩ := mem_product.1 hc
    rw [mem_singleton] at h1
    have h2' := (mem_N0.1 h2).1
    refine ⟨notMem_SP_of_O (Or.inr h2'), fun v hv' hK => ?_⟩
    rcases Kp_cases hK with ⟨-, e2⟩ | ⟨-, e2⟩
    · exact h2' e2
    · exact hu' (h1 ▸ image_sub_Zs e2))
  rw [card_product, card_singleton, one_mul] at h
  rw [← h]
  exact le_of_eq (pr_congr fun x => by simp)

lemma rhoS_notMem_Pre (hv : Valid S ρ k) {j : ι} (hj : d.cout j = false) {a : Fin n}
    (ha : a ∈ S) : (ρ j, a) ∉ PreSet d S ρ := by
  intro h
  unfold PreSet at h
  simp only [mem_union, mem_product, mem_biUnion, mem_filter, mem_univ, true_and,
    mem_singleton, mem_image] at h
  rcases h with ((⟨h, -⟩ | ⟨j', -, h, -⟩) | ⟨j', hj', h, -⟩) | ⟨⟨j1, j2⟩, h⟩
  · exact hv.2.2 j h
  · exact hv.2.2 j h
  · rw [← hv.2.1 h] at hj'; simp [hj] at hj'
  · simp only [Prod.mk.injEq] at h; exact hv.2.2 j2 (h.2 ▸ ha)

/-- (P4): a role with `cout = 0` misses a part. -/
lemma bnd4 (hv : Valid S ρ k) {y : KeyT ι n} {x₀ : St n} (hy : key d S ρ x₀ = y) :
    pr (1 / 2) (fun x => Cnd d S ρ y x ∧ ∃ j ∈ univ.filter (fun j => d.cout j = false),
      ∃ I ∈ parts d, ∀ a ∈ S0 S y I, x (ρ j, a) = false) ≤
      pr (1 / 2) (Cnd d S ρ y) * ∑ j ∈ univ.filter (fun j => d.cout j = false),
        ∑ I ∈ parts d, (1 / 2) ^ (S0 S y I).card := by
  refine pr_cnd_exists_le _ _ _ fun j hj => pr_cnd_exists_le _ _ _ fun I _ => ?_
  have hj' : d.cout j = false := (mem_filter.1 hj).2
  have h := pr_cnd_miss hy ({ρ j} ×ˢ S0 S y I) (fun c hc => by
    obtain ⟨h1, h2⟩ := mem_product.1 hc
    rw [mem_singleton] at h1
    have h2' := (mem_S0.1 h2).1
    refine ⟨fun hc' => ?_, fun v hv' hK => ?_⟩
    · rcases mem_union.1 hc' with h3 | h3
      · exact hv.2.2 j (h1 ▸ (mem_product.1 h3).1)
      · rcases c with ⟨c1, c2⟩
        simp only at h1 h2'
        subst h1
        exact rhoS_notMem_Pre hv hj' h2' h3
    · rcases Kp_cases hK with ⟨e1, -⟩ | ⟨e1, -⟩
      · exact hv' (e1 ▸ h1 ▸ rho_mem_Zs j)
      · exact hv' (e1 ▸ S_sub_Zs h2'))
  rw [card_product, card_singleton, one_mul] at h
  rw [← h]
  exact le_of_eq (pr_congr fun x => by simp)

/-! ## Hitting the classes and parts of a label, missing the others -/

variable (S ρ) in
/-- Hit the parts in `K` and the classes outside `M`, miss `S_A` and `N_B`. -/
def HM (y : KeyT ι n) (K M : Finset (ι → Bool)) (v : Fin n) (x : St n) : Prop :=
  (∀ I ∈ K, ∃ a ∈ S0 S y I, x (v, a) = true) ∧
  (∀ π ∈ Pi d \ M, ∃ e ∈ N0 S ρ y π, x (v, e) = true) ∧
  ∀ c ∈ SA S y K ∪ NB S ρ y M, x (v, c) = false

lemma HM_imp {y : KeyT ι n} {K M : Finset (ι → Bool)} (hK : K.Nonempty) (hM : M ⊆ Pi d)
    {v : Fin n} {x : St n} (h : HM (d := d) S ρ y K M v x) :
    bulk S v x ∧ K0 S y v x = K ∧ M0 d S ρ y v x = M := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨I, hI⟩ := hK
    obtain ⟨a, ha, hx⟩ := h1 I hI
    exact ⟨a, (mem_S0.1 ha).1, hx⟩
  · ext I
    rw [mem_K0]
    constructor
    · rintro ⟨a, ha, hx, rfl⟩
      by_contra hI
      rw [h3 a (mem_union_left _ (mem_SA.2 ⟨ha, hI⟩))] at hx
      exact absurd hx (by simp)
    · intro hI
      obtain ⟨a, ha, hx⟩ := h1 I hI
      exact ⟨a, (mem_S0.1 ha).1, hx, (mem_S0.1 ha).2⟩
  · ext π
    rw [mem_M0]
    constructor
    · rintro ⟨hπ, hm⟩
      by_contra hπM
      obtain ⟨e, he, hx⟩ := h2 π (mem_sdiff.2 ⟨hπ, hπM⟩)
      rw [hm e he] at hx; exact absurd hx (by simp)
    · intro hπ
      refine ⟨hM hπ, fun e he => h3 e (mem_union_right _ (mem_NB.2 ⟨(mem_N0.1 he).1, π, hπ,
        (mem_N0.1 he).2⟩))⟩

/-- The coordinates of `HM`. -/
def Rv (S : Finset (Fin n)) (ρ : ι → Fin n) (v : Fin n) : Finset (Fin n × Fin n) :=
  {v} ×ˢ (S ∪ (Zs S ρ)ᶜ)

lemma dep_HM (y : KeyT ι n) (K M : Finset (ι → Bool)) (v : Fin n) :
    Modal.Random.DependsOn (HM (d := d) S ρ y K M v) ↑(Rv S ρ v) := by
  intro x z h
  have e : ∀ c ∈ S ∪ (Zs S ρ)ᶜ, x (v, c) = z (v, c) := fun c hc =>
    h (v, c) (mem_coe.2 (mem_product.2 ⟨mem_singleton_self v, hc⟩))
  have eS : ∀ c ∈ S, x (v, c) = z (v, c) := fun c hc => e c (mem_union_left _ hc)
  have eO : ∀ c, c ∉ Zs S ρ → x (v, c) = z (v, c) := fun c hc =>
    e c (mem_union_right _ (mem_compl.2 hc))
  unfold HM
  refine and_congr (forall₂_congr fun I _ => exists_congr fun a => and_congr_right fun ha => by
    rw [eS a (mem_S0.1 ha).1]) (and_congr (forall₂_congr fun π _ => exists_congr fun e' =>
      and_congr_right fun he => by rw [eO e' (mem_N0.1 he).1]) (forall₂_congr fun c hc => ?_))
  rcases mem_union.1 hc with hc | hc
  · rw [eS c (mem_SA.1 hc).1]
  · rw [eO c (mem_NB.1 hc).1]

lemma Rv_disj_roles (hv : Valid S ρ k) {v : Fin n} (hvZ : v ∉ Zs S ρ) :
    Disjoint (↑(Rv S ρ v) : Set (Fin n × Fin n)) (Set.range (roleArr ρ v)) := by
  rw [Set.disjoint_left]
  rintro a ha ⟨c, rfl⟩
  simp only [Rv, coe_product, coe_singleton, Set.mem_prod, Set.mem_singleton_iff, mem_coe,
    mem_union, mem_compl] at ha
  cases c with
  | inl j => rcases ha.2 with h | h
             · exact hv.2.2 j h
             · exact h (rho_mem_Zs j)
  | inr j => exact hvZ (ha.1 ▸ rho_mem_Zs j)

lemma card_T {K M : Finset (ι → Bool)} :
    (K.disjSum (Pi d \ M)).card = K.card + (Pi d \ M).card := card_disjSum _ _

/-- **The lower bound for (P5)**. -/
lemma pr_HM_roles_ge (hv : Valid S ρ k) {y : KeyT ι n} {K M : Finset (ι → Bool)}
    (hK : K ⊆ parts d) (hS0 : ∀ I ∈ parts d, (S0 S y I).Nonempty)
    (hN0 : ∀ π ∈ Pi d, (N0 S ρ y π).Nonempty) {v : Fin n} (hvZ : v ∉ Zs S ρ) (o i : ι → Bool) :
    (1 / 4 : ℝ) ^ Fintype.card ι * ((1 / 2) ^ (K.card + (Pi d \ M).card) *
      (1 / 2) ^ ((SA S y K).card + (NB S ρ y M).card)) ≤
      pr (1 / 2) (fun x => HM (d := d) S ρ y K M v x ∧ (ob ρ v x = o ∧ ib ρ v x = i)) := by
  classical
  rw [pr_and (dep_HM y K M v) (dep_roles v (fun o' i' => o' = o ∧ i' = i))
    (Rv_disj_roles hv hvZ), pr_roles hv hvZ (fun o' i' => o' = o ∧ i' = i), shareP_single,
    mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  let C : (ι → Bool) ⊕ (ι → Bool) → Finset (Fin n × Fin n) := fun t => match t with
    | .inl I => {v} ×ˢ S0 S y I
    | .inr π => {v} ×ˢ N0 S ρ y π
  have hSA_NB : Disjoint (SA S y K) (NB S ρ y M) := by
    rw [disjoint_left]; intro a h1 h2
    exact (mem_NB.1 h2).1 (S_sub_Zs (mem_SA.1 h1).1)
  have hZc : ({v} ×ˢ (SA S y K ∪ NB S ρ y M)).card =
      (SA S y K).card + (NB S ρ y M).card := by
    rw [card_product, card_singleton, one_mul, card_union_of_disjoint hSA_NB]
  have h := pr_hit_miss_ge (K.disjSum (Pi d \ M)) C ({v} ×ˢ (SA S y K ∪ NB S ρ y M))
    (fun t ht => by
      rcases t with I | π
      · exact (singleton_nonempty v).product (hS0 I (hK (by simpa using ht)))
      · exact (singleton_nonempty v).product (hN0 π (mem_sdiff.1 (by simpa using ht)).1))
    (fun t ht t' ht' htt => by
      rw [disjoint_left]
      intro c h1 h2
      rcases t with I | π <;> rcases t' with I' | π' <;>
        simp only [C, mem_product, mem_singleton] at h1 h2
      · exact htt (by rw [← (mem_S0.1 h1.2).2, (mem_S0.1 h2.2).2])
      · exact (mem_N0.1 h2.2).1 (S_sub_Zs (mem_S0.1 h1.2).1)
      · exact (mem_N0.1 h1.2).1 (S_sub_Zs (mem_S0.1 h2.2).1)
      · have := (mem_N0.1 h1.2).2.symm.trans (mem_N0.1 h2.2).2
        exact htt (by rw [Option.some_inj.1 this]))
    (fun t ht => by
      rw [disjoint_left]
      intro c h1 h2
      obtain ⟨-, h2⟩ := mem_product.1 h2
      rcases t with I | π <;> simp only [C, mem_product, mem_singleton] at h1
      · rcases mem_union.1 h2 with h2 | h2
        · exact (mem_SA.1 h2).2 ((mem_S0.1 h1.2).2 ▸ (by simpa using ht))
        · exact (mem_NB.1 h2).1 (S_sub_Zs (mem_S0.1 h1.2).1)
      · rcases mem_union.1 h2 with h2 | h2
        · exact (mem_N0.1 h1.2).1 (S_sub_Zs (mem_SA.1 h2).1)
        · obtain ⟨-, π', hπ', e⟩ := mem_NB.1 h2
          have := (mem_N0.1 h1.2).2.symm.trans e
          rw [Option.some_inj.1 this] at ht
          exact (mem_sdiff.1 (by simpa using ht)).2 hπ')
  rw [card_T, hZc] at h
  refine h.trans (pr_mono half_pos' half_le_one' fun x hx => ?_)
  obtain ⟨h1, h2⟩ := hx
  refine ⟨fun I hI => ?_, fun π hπ => ?_, fun c hc => h2 (v, c) (mem_product.2
    ⟨mem_singleton_self v, hc⟩)⟩
  · obtain ⟨c, hc, hx⟩ := h1 (.inl I) (by simpa using hI)
    simp only [C, mem_product, mem_singleton] at hc
    exact ⟨c.2, hc.2, by rw [← hc.1]; exact hx⟩
  · obtain ⟨c, hc, hx⟩ := h1 (.inr π) (by simpa using hπ)
    simp only [C, mem_product, mem_singleton] at hc
    exact ⟨c.2, hc.2, by rw [← hc.1]; exact hx⟩

end Modal.S224
