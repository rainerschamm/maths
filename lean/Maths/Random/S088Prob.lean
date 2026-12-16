import Maths.Random.Indep
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# S88: probabilities of configurations of small clusters

Generic lemmas for the proof of Theorem 88 (monograph Theorem 5.2, `thm:criterion`), on the
random frame `𝒢_n` (`Config n`). A *configuration* is a family `P_t` (`t ∈ S`) of pairwise
disjoint sets of points; `U = ⋃_{t ∈ S} P_t`, and the points outside `U` are the *outside points*.
Write `q = 1 - p` and `k_t = |P_t|`.

* `s088_prob_pattern`: the probability that no outside point `z` has the pattern `T`
  (`z` sends an arrow into `P_t` iff `t ∈ T`) and receives arrows from all `P_t` is
  `(1 - w)^{n - |U|}` with `w = ∏_{t ∈ T}(1 - q^{k_t}) ∏_{t ∈ S \ T} q^{k_t} ∏_{t ∈ S}(1 - q^{k_t})`
  (the book's (N2) for (E2) and for the bad configurations).
* `s088_prob_forcing`: no arrow from `P_c` to `P_u` for the pairs `(c,u)` of a set `D`, and every
  outside point sends arrows into all `P_t`, `t ∈ R`: probability
  `q^{∑_D k_c k_u} ∏_{t ∈ R} (1 - q^{k_t})^{n - |U|}` (the book's (N1) and (3)).
* `s088_prob_E3`: some `m` points send no arrow into (receive no arrow from) a set `T`:
  at most `C(n,m) q^{m |T|}` (the book's (N3)).
* `s088_prob_A`: two sets of `m` points with no arrow from the first to the second: at most
  `C(n,m)² q^{m²}` (the event `𝒜` of (E1); the sets need not be equal or disjoint).
* `s088_sum_by_sizes`: sums over configurations grouped by the sizes.
* `s088_pendants`: the pendants of the criterion are summed out
  (`∑_k C(n,k) q^{k k'} ≤ e^{n q^{k'}}`
  cancels the forcing `e^{-n q^{k'}}` of the anchor).
-/

namespace Modal.Random

open Finset
open scoped Nat

variable {p : ℝ}

/-! ## Events on blocks of arrows -/

lemma s088_dep_all {ι' : Type*} (K : Finset ι') (b : Bool) :
    DependsOn (fun x : ι' → Bool => ∀ c ∈ K, x c = b) ↑K := fun x y h =>
  forall₂_congr fun c hc => by rw [h c (Finset.mem_coe.2 hc)]

lemma s088_dep_some {ι' : Type*} (K : Finset ι') :
    DependsOn (fun x : ι' → Bool => ∃ c ∈ K, x c = true) ↑K := fun x y h => by
  show (∃ c ∈ K, x c = true) ↔ (∃ c ∈ K, y c = true)
  exact exists_congr fun c => and_congr_right fun hc => by rw [h c (Finset.mem_coe.2 hc)]

/-- The event on one block: some arrow present (`sg = true`) or all absent. -/
def s088Blk {ι' : Type*} (sg : Bool) (K : Finset ι') (x : ι' → Bool) : Prop :=
  if sg then ∃ c ∈ K, x c = true else ∀ c ∈ K, x c = false

lemma s088_dep_blk {ι' : Type*} (sg : Bool) (K : Finset ι') :
    DependsOn (s088Blk sg K) ↑K := by
  cases sg
  · exact s088_dep_all K false
  · exact s088_dep_some K

/-- Independent blocks. -/
lemma s088_pr_blocks {ι' κ : Type*} [Fintype ι'] [DecidableEq ι'] (J : Finset κ)
    (blk : κ → Finset ι') (sg : κ → Bool)
    (hd : ∀ j ∈ J, ∀ j' ∈ J, j ≠ j' → Disjoint (blk j) (blk j')) :
    pr p (fun x => ∀ j ∈ J, s088Blk (sg j) (blk j) x) =
      ∏ j ∈ J, (if sg j then 1 - (1 - p) ^ (blk j).card else (1 - p) ^ (blk j).card) := by
  rw [pr_forall_finset J (fun j => s088Blk (sg j) (blk j)) (fun j => ↑(blk j))
    (fun j _ => s088_dep_blk _ _) (fun j hj j' hj' h => Finset.disjoint_coe.2 (hd j hj j' hj' h))]
  refine Finset.prod_congr rfl fun j _ => ?_
  unfold s088Blk
  cases sg j
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact pr_allFalse _
  · simp only [↓reduceIte]; exact pr_someTrue _

/-! ## Outside points -/

section outside

variable {n : ℕ}

/-- The arrows between an outside point `z` and `U`. -/
def s088Kz (U : Finset (Fin n)) (z : Fin n) : Finset (Fin n × Fin n) :=
  ({z} ×ˢ U) ∪ (U ×ˢ {z})

lemma s088_Kz_disj {U : Finset (Fin n)} {z z' : Fin n} (hz : z ∉ U) (hz' : z' ∉ U)
    (h : z ≠ z') : Disjoint (s088Kz U z) (s088Kz U z') := by
  rw [Finset.disjoint_left]
  rintro ⟨a, b⟩ h1 h2
  simp only [s088Kz, Finset.mem_union, Finset.mem_product, Finset.mem_singleton] at h1 h2
  rcases h1 with ⟨rfl, hb⟩ | ⟨ha, rfl⟩ <;> rcases h2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
  · exact h h2a
  · exact hz' (h2b ▸ hb)
  · exact hz' (h2a ▸ ha)
  · exact h h2b

lemma s088_Kz_disj_UU {U : Finset (Fin n)} {z : Fin n} (hz : z ∉ U) :
    Disjoint (s088Kz U z) (U ×ˢ U) := by
  rw [Finset.disjoint_left]
  rintro ⟨a, b⟩ h1 h2
  simp only [s088Kz, Finset.mem_union, Finset.mem_product, Finset.mem_singleton] at h1 h2
  rcases h1 with ⟨rfl, -⟩ | ⟨-, rfl⟩
  · exact hz h2.1
  · exact hz h2.2

/-- The outside points. -/
def s088Out (U : Finset (Fin n)) : Finset (Fin n) := univ.filter fun z => z ∉ U

lemma s088_card_out (U : Finset (Fin n)) : (s088Out U).card = n - U.card := by
  have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (· ∈ U)
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at h
  unfold s088Out; omega

/-- Independence over the outside points, together with an event on `U × U`. -/
lemma s088_pr_outside (U : Finset (Fin n)) (D : (Fin n × Fin n → Bool) → Prop)
    (hD : DependsOn D ↑(U ×ˢ U)) (F : Fin n → (Fin n × Fin n → Bool) → Prop)
    (hF : ∀ z ∈ s088Out U, DependsOn (F z) ↑(s088Kz U z)) :
    pr p (fun x => D x ∧ ∀ z ∈ s088Out U, F z x) = pr p D * ∏ z ∈ s088Out U, pr p (F z) := by
  have hout : ∀ z ∈ s088Out U, z ∉ U := fun z hz => (Finset.mem_filter.1 hz).2
  have hall : DependsOn (fun x => ∀ z ∈ s088Out U, F z x) (⋃ z ∈ s088Out U, ↑(s088Kz U z)) :=
    DependsOn.forall_finset _ F _ hF
  rw [pr_and hD hall, pr_forall_finset _ F _ hF]
  · intro z hz z' hz' h
    exact Finset.disjoint_coe.2 (s088_Kz_disj (hout z hz) (hout z' hz') h)
  · refine Set.disjoint_iUnion₂_right.2 fun z hz => ?_
    exact Finset.disjoint_coe.2 (s088_Kz_disj_UU (hout z hz)).symm

end outside

/-! ## Configurations -/

section config

variable {ι : Type*} [DecidableEq ι] {n : ℕ}

/-- Pairwise disjoint on `S`. -/
def s088Disj (S : Finset ι) (P : ι → Finset (Fin n)) : Prop :=
  ∀ s ∈ S, ∀ t ∈ S, s ≠ t → Disjoint (P s) (P t)

omit [DecidableEq ι] in
lemma s088_mem_U {S : Finset ι} {P : ι → Finset (Fin n)} {t : ι} (ht : t ∈ S) {v : Fin n}
    (hv : v ∈ P t) : v ∈ S.biUnion P := Finset.mem_biUnion.2 ⟨t, ht, hv⟩

lemma s088_blk_out_true (z : Fin n) (A : Finset (Fin n)) (x : Fin n × Fin n → Bool) :
    s088Blk true ({z} ×ˢ A) x ↔ ∃ v ∈ A, x (z, v) = true := by
  simp only [s088Blk, ↓reduceIte, Finset.mem_product, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨h1, h2⟩, hx⟩; simp only at h1 h2; subst h1; exact ⟨b, h2, hx⟩
  · rintro ⟨v, hv, hx⟩; exact ⟨(z, v), ⟨rfl, hv⟩, hx⟩

lemma s088_blk_out_false (z : Fin n) (A : Finset (Fin n)) (x : Fin n × Fin n → Bool) :
    s088Blk false ({z} ×ˢ A) x ↔ ∀ v ∈ A, x (z, v) = false := by
  simp only [s088Blk, Bool.false_eq_true, ↓reduceIte, Finset.mem_product, Finset.mem_singleton]
  constructor
  · intro h v hv; exact h (z, v) ⟨rfl, hv⟩
  · rintro h ⟨a, b⟩ ⟨h1, h2⟩; simp only at h1 h2; subst h1; exact h b h2

lemma s088_blk_in_true (z : Fin n) (A : Finset (Fin n)) (x : Fin n × Fin n → Bool) :
    s088Blk true (A ×ˢ {z}) x ↔ ∃ v ∈ A, x (v, z) = true := by
  simp only [s088Blk, ↓reduceIte, Finset.mem_product, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨h1, h2⟩, hx⟩; simp only at h1 h2; subst h2; exact ⟨a, h1, hx⟩
  · rintro ⟨v, hv, hx⟩; exact ⟨(v, z), ⟨hv, rfl⟩, hx⟩

/-- **(N2): the pattern `T`.** The probability that no outside point has the pattern `T` and
receives arrows from all `P_t` (`t ∈ S`). -/
theorem s088_prob_pattern (S T : Finset ι) (P : ι → Finset (Fin n)) (hdisj : s088Disj S P) :
    prob p (fun E : Config n => ∀ z, z ∉ S.biUnion P →
      ¬ ((∀ t ∈ S, ((∃ v ∈ P t, E z v = true) ↔ t ∈ T)) ∧ ∀ t ∈ S, ∃ v ∈ P t, E v z = true)) =
      (1 - (∏ t ∈ S, (if t ∈ T then 1 - (1 - p) ^ (P t).card else (1 - p) ^ (P t).card)) *
        ∏ t ∈ S, (1 - (1 - p) ^ (P t).card)) ^ (n - (S.biUnion P).card) := by
  classical
  set U := S.biUnion P with hU
  let G1 : Fin n → (Fin n × Fin n → Bool) → Prop := fun z x =>
    ∀ t ∈ S, s088Blk (decide (t ∈ T)) ({z} ×ˢ P t) x
  let G2 : Fin n → (Fin n × Fin n → Bool) → Prop := fun z x =>
    ∀ t ∈ S, s088Blk true (P t ×ˢ {z}) x
  have hconv : ∀ x : Fin n × Fin n → Bool,
      (∀ z, z ∉ U → ¬ ((∀ t ∈ S, ((∃ v ∈ P t, x (z, v) = true) ↔ t ∈ T)) ∧
        ∀ t ∈ S, ∃ v ∈ P t, x (v, z) = true)) ↔
      (True ∧ ∀ z ∈ s088Out U, (fun z x => ¬ (G1 z x ∧ G2 z x)) z x) := by
    intro x
    simp only [true_and, s088Out, Finset.mem_filter, Finset.mem_univ]
    refine forall_congr' fun z => imp_congr_right fun _ => not_congr (and_congr ?_ ?_)
    · refine forall₂_congr fun t _ => ?_
      by_cases hT : t ∈ T
      · simp only [hT, decide_true, s088_blk_out_true, iff_true]
      · simp only [hT, decide_false, s088_blk_out_false, iff_false, not_exists, not_and,
          Bool.not_eq_true]
    · exact forall₂_congr fun t _ => (s088_blk_in_true z (P t) x).symm
  have hsub1 : ∀ z, ∀ t ∈ S, (({z} : Finset (Fin n)) ×ˢ P t) ⊆ {z} ×ˢ U := by
    intro z t ht c hc
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hc
    exact Finset.mem_product.2 ⟨h1, s088_mem_U ht h2⟩
  have hsub2 : ∀ z, ∀ t ∈ S, (P t ×ˢ ({z} : Finset (Fin n))) ⊆ U ×ˢ {z} := by
    intro z t ht c hc
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hc
    exact Finset.mem_product.2 ⟨s088_mem_U ht h1, h2⟩
  have hdep1 : ∀ z, DependsOn (G1 z) ↑(({z} : Finset (Fin n)) ×ˢ U) := fun z =>
    (DependsOn.forall_finset S _ (fun t => ↑(({z} : Finset (Fin n)) ×ˢ P t))
      (fun t _ => s088_dep_blk _ _)).mono
      (Set.iUnion₂_subset fun t ht => Finset.coe_subset.2 (hsub1 z t ht))
  have hdep2 : ∀ z, DependsOn (G2 z) ↑(U ×ˢ ({z} : Finset (Fin n))) := fun z =>
    (DependsOn.forall_finset S _ (fun t => ↑(P t ×ˢ ({z} : Finset (Fin n))))
      (fun t _ => s088_dep_blk _ _)).mono
      (Set.iUnion₂_subset fun t ht => Finset.coe_subset.2 (hsub2 z t ht))
  have hdisj12 : ∀ z, z ∉ U → Disjoint (↑(({z} : Finset (Fin n)) ×ˢ U) : Set (Fin n × Fin n))
      ↑(U ×ˢ ({z} : Finset (Fin n))) := by
    intro z hz
    rw [Finset.disjoint_coe, Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_singleton] at h1 h2
    exact hz (h1.1 ▸ h2.1)
  have hdepG : ∀ z, DependsOn (fun x => ¬ (G1 z x ∧ G2 z x)) ↑(s088Kz U z) := fun z =>
    ((hdep1 z).and (hdep2 z)).not.mono (by simp [s088Kz])
  have hblk1 : ∀ z, ∀ t ∈ S, ∀ t' ∈ S, t ≠ t' →
      Disjoint (({z} : Finset (Fin n)) ×ˢ P t) ({z} ×ˢ P t') := fun z t ht t' ht' h =>
    Finset.disjoint_product.2 (Or.inr (hdisj t ht t' ht' h))
  have hblk2 : ∀ z, ∀ t ∈ S, ∀ t' ∈ S, t ≠ t' →
      Disjoint (P t ×ˢ ({z} : Finset (Fin n))) (P t' ×ˢ {z}) := fun z t ht t' ht' h =>
    Finset.disjoint_product.2 (Or.inl (hdisj t ht t' ht' h))
  have hprG : ∀ z, z ∉ U → pr p (fun x => G1 z x ∧ G2 z x) =
      (∏ t ∈ S, (if t ∈ T then 1 - (1 - p) ^ (P t).card else (1 - p) ^ (P t).card)) *
        ∏ t ∈ S, (1 - (1 - p) ^ (P t).card) := by
    intro z hz
    rw [pr_and (hdep1 z) (hdep2 z) (hdisj12 z hz)]
    rw [s088_pr_blocks S (fun t => {z} ×ˢ P t) (fun t => decide (t ∈ T)) (hblk1 z),
      s088_pr_blocks S (fun t => P t ×ˢ {z}) (fun _ => true) (hblk2 z)]
    congr 1
    · refine Finset.prod_congr rfl fun t _ => ?_
      by_cases hT : t ∈ T <;> simp [hT]
    · refine Finset.prod_congr rfl fun t _ => ?_
      simp
  rw [prob_eq_pr, pr_congr hconv, s088_pr_outside U (fun _ => True) (fun _ _ _ => Iff.rfl)
    (fun z x => ¬ (G1 z x ∧ G2 z x)) (fun z _ => hdepG z), pr_true, one_mul]
  have hz' : ∀ z ∈ s088Out U, pr p (fun x => ¬ (G1 z x ∧ G2 z x)) =
      1 - (∏ t ∈ S, (if t ∈ T then 1 - (1 - p) ^ (P t).card else (1 - p) ^ (P t).card)) *
        ∏ t ∈ S, (1 - (1 - p) ^ (P t).card) := by
    intro z hz
    have := pr_add_not (p := p) (fun x => G1 z x ∧ G2 z x)
    rw [hprG z (Finset.mem_filter.1 hz).2] at this
    linarith
  rw [Finset.prod_congr rfl hz', Finset.prod_const, s088_card_out]

/-- **(N1) and (3).** No arrow from `P_c` to `P_u` for `(c, u) ∈ D`, and every outside point
sends arrows into all `P_t`, `t ∈ R`. -/
theorem s088_prob_forcing (S R : Finset ι) (D : Finset (ι × ι))
    (P : ι → Finset (Fin n)) (hdisj : s088Disj S P) (hR : R ⊆ S) (hD : D ⊆ S ×ˢ S) :
    prob p (fun E : Config n =>
      (∀ cu ∈ D, ∀ a ∈ P cu.1, ∀ b ∈ P cu.2, E a b = false) ∧
        ∀ z, z ∉ S.biUnion P → ∀ t ∈ R, ∃ v ∈ P t, E z v = true) =
      (1 - p) ^ (∑ cu ∈ D, (P cu.1).card * (P cu.2).card) *
        ∏ t ∈ R, (1 - (1 - p) ^ (P t).card) ^ (n - (S.biUnion P).card) := by
  classical
  set U := S.biUnion P with hU
  set DS : Finset (Fin n × Fin n) := D.biUnion fun cu => P cu.1 ×ˢ P cu.2 with hDS
  let Good : Fin n → (Fin n × Fin n → Bool) → Prop := fun z x =>
    ∀ t ∈ R, s088Blk true ({z} ×ˢ P t) x
  have hconv : ∀ x : Fin n × Fin n → Bool,
      ((∀ cu ∈ D, ∀ a ∈ P cu.1, ∀ b ∈ P cu.2, x (a, b) = false) ∧
        ∀ z, z ∉ U → ∀ t ∈ R, ∃ v ∈ P t, x (z, v) = true) ↔
      ((∀ c ∈ DS, x c = false) ∧ ∀ z ∈ s088Out U, Good z x) := by
    intro x
    refine and_congr ?_ ?_
    · simp only [hDS, Finset.mem_biUnion, Finset.mem_product]
      constructor
      · rintro h ⟨a, b⟩ ⟨cu, hcu, ha, hb⟩; exact h cu hcu a ha b hb
      · intro h cu hcu a ha b hb; exact h (a, b) ⟨cu, hcu, ha, hb⟩
    · simp only [s088Out, Finset.mem_filter, Finset.mem_univ, true_and, Good, s088Blk,
        ↓reduceIte, Finset.mem_product, Finset.mem_singleton]
      refine forall₂_congr fun z _ => forall₂_congr fun t _ => ?_
      constructor
      · rintro ⟨v, hv, hx⟩; exact ⟨(z, v), ⟨rfl, hv⟩, hx⟩
      · rintro ⟨⟨a, b⟩, ⟨rfl, hb⟩, hx⟩; exact ⟨b, hb, hx⟩
  have hDSsub : DS ⊆ U ×ˢ U := by
    intro c hc
    obtain ⟨cu, hcu, hc⟩ := Finset.mem_biUnion.1 hc
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 (hD hcu)
    obtain ⟨hc1, hc2⟩ := Finset.mem_product.1 hc
    exact Finset.mem_product.2 ⟨s088_mem_U h1 hc1, s088_mem_U h2 hc2⟩
  have hdepD : DependsOn (fun x : Fin n × Fin n → Bool => ∀ c ∈ DS, x c = false) ↑(U ×ˢ U) :=
    (s088_dep_all DS false).mono (Finset.coe_subset.2 hDSsub)
  have hdepG : ∀ z, DependsOn (Good z) ↑(s088Kz U z) := by
    intro z
    refine (DependsOn.forall_finset R (fun t => s088Blk true ({z} ×ˢ P t))
      (fun t => ↑(({z} : Finset (Fin n)) ×ˢ P t)) (fun t _ => s088_dep_blk _ _)).mono ?_
    refine Set.iUnion₂_subset fun t ht => Finset.coe_subset.2 fun c hc => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hc
    simp only [s088Kz, Finset.mem_union, Finset.mem_product]
    exact Or.inl ⟨h1, s088_mem_U (hR ht) h2⟩
  have hprG : ∀ z, pr p (Good z) = ∏ t ∈ R, (1 - (1 - p) ^ (P t).card) := by
    intro z
    rw [s088_pr_blocks R (fun t => {z} ×ˢ P t) (fun _ => true)]
    · simp
    · intro t ht t' ht' h
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      exact Finset.disjoint_left.1 (hdisj t (hR ht) t' (hR ht') h)
        (Finset.mem_product.1 h1).2 (Finset.mem_product.1 h2).2
  have hcardDS : DS.card = ∑ cu ∈ D, (P cu.1).card * (P cu.2).card := by
    rw [hDS, Finset.card_biUnion]
    · simp [Finset.card_product]
    · intro cu hcu cu' hcu' hne
      obtain ⟨h1, h2⟩ := Finset.mem_product.1 (hD hcu)
      obtain ⟨h1', h2'⟩ := Finset.mem_product.1 (hD hcu')
      rw [Function.onFun, Finset.disjoint_left]
      rintro ⟨a, b⟩ ha hb
      obtain ⟨ha1, ha2⟩ := Finset.mem_product.1 ha
      obtain ⟨hb1, hb2⟩ := Finset.mem_product.1 hb
      by_cases hc : cu.1 = cu'.1
      · have hu : cu.2 ≠ cu'.2 := fun h => hne (Prod.ext hc h)
        exact Finset.disjoint_left.1 (hdisj _ h2 _ h2' hu) ha2 hb2
      · exact Finset.disjoint_left.1 (hdisj _ h1 _ h1' hc) ha1 hb1
  rw [prob_eq_pr, pr_congr hconv, s088_pr_outside U _ hdepD Good (fun z _ => hdepG z),
    pr_allFalse, hcardDS, Finset.prod_congr rfl fun z _ => hprG z, Finset.prod_const,
    s088_card_out, Finset.prod_pow]

end config

/-! ## (N3) and the event `𝒜` -/

section sets

variable {n : ℕ}

/-- **(N3).** Some `m` points send no arrow into `T` (`dir = true`), or receive no arrow from `T`
(`dir = false`). -/
theorem s088_prob_E3 (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m : ℕ) (T : Finset (Fin n)) (dir : Bool) :
    prob p (fun E : Config n => ∃ Z : Finset (Fin n), Z.card = m ∧
      ∀ z ∈ Z, ∀ v ∈ T, (if dir then E z v else E v z) = false) ≤
      (n.choose m : ℝ) * (1 - p) ^ (m * T.card) := by
  classical
  calc _ ≤ prob p (fun E : Config n => ∃ Z ∈ powersetCard m (univ : Finset (Fin n)),
        ∀ z ∈ Z, ∀ v ∈ T, (if dir then E z v else E v z) = false) :=
        prob_mono hp0 hp1 fun E ⟨Z, hZ, h⟩ =>
          ⟨Z, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hZ⟩, h⟩
    _ ≤ ∑ Z ∈ powersetCard m (univ : Finset (Fin n)), prob p (fun E : Config n =>
        ∀ z ∈ Z, ∀ v ∈ T, (if dir then E z v else E v z) = false) := prob_exists_le hp0 hp1 _ _
    _ = ∑ _Z ∈ powersetCard m (univ : Finset (Fin n)), (1 - p) ^ (m * T.card) := by
        refine Finset.sum_congr rfl fun Z hZ => ?_
        have hZc := (Finset.mem_powersetCard.1 hZ).2
        rw [prob_eq_pr]
        cases dir
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [show m * T.card = (T ×ˢ Z).card by rw [Finset.card_product, hZc, mul_comm],
            ← pr_allFalse]
          refine pr_congr fun x => ?_
          simp only [Finset.mem_product, Prod.forall, and_imp]
          exact ⟨fun h a b ha hb => h b hb a ha, fun h z hz v hv => h v z hv hz⟩
        · simp only [↓reduceIte]
          rw [show m * T.card = (Z ×ˢ T).card by rw [Finset.card_product, hZc],
            ← pr_allFalse]
          refine pr_congr fun x => ?_
          simp only [Finset.mem_product, Prod.forall, and_imp]
          exact ⟨fun h a b ha hb => h a ha b hb, fun h z hz v hv => h z v hz hv⟩
    _ = _ := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]

/-- **The event `𝒜` of (E1).** Two sets of `m` points with no arrow from the first into the
second. -/
theorem s088_prob_A (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m : ℕ) :
    prob p (fun E : Config n => ∃ X Y : Finset (Fin n), X.card = m ∧ Y.card = m ∧
      ∀ u ∈ X, ∀ v ∈ Y, E u v = false) ≤ (n.choose m : ℝ) ^ 2 * (1 - p) ^ (m * m) := by
  classical
  set C := powersetCard m (univ : Finset (Fin n))
  calc _ ≤ prob p (fun E : Config n => ∃ XY ∈ C ×ˢ C,
        ∀ u ∈ XY.1, ∀ v ∈ XY.2, E u v = false) :=
        prob_mono hp0 hp1 fun E ⟨X, Y, hX, hY, h⟩ =>
          ⟨(X, Y), Finset.mem_product.2 ⟨Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hX⟩,
            Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hY⟩⟩, h⟩
    _ ≤ ∑ XY ∈ C ×ˢ C, prob p (fun E : Config n => ∀ u ∈ XY.1, ∀ v ∈ XY.2, E u v = false) :=
        prob_exists_le hp0 hp1 _ _
    _ = ∑ _XY ∈ C ×ˢ C, (1 - p) ^ (m * m) := by
        refine Finset.sum_congr rfl fun XY hXY => ?_
        obtain ⟨hX, hY⟩ := Finset.mem_product.1 hXY
        rw [show m * m = (XY.1 ×ˢ XY.2).card by
          rw [Finset.card_product, (Finset.mem_powersetCard.1 hX).2,
            (Finset.mem_powersetCard.1 hY).2], prob_eq_pr, ← pr_allFalse]
        refine pr_congr fun x => ?_
        simp only [Finset.mem_product, Prod.forall, and_imp]
        exact ⟨fun h a b ha hb => h a ha b hb, fun h u hu v hv => h u v hu hv⟩
    _ = _ := by
        rw [Finset.sum_const, Finset.card_product, Finset.card_powersetCard, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

end sets

/-! ## Sums over the sizes -/

section sums

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Grouping by sizes.** A sum over families of sets `P_t` with `|P_t| ∈ B_t` of a function of
the sizes. -/
theorem s088_sum_by_sizes {n : ℕ} (Bx : ι → Finset ℕ) (w : (ι → ℕ) → ℝ) :
    ∑ P ∈ Fintype.piFinset (fun t => (univ : Finset (Finset (Fin n))).filter
        (fun X => X.card ∈ Bx t)), w (fun t => (P t).card) =
      ∑ k ∈ Fintype.piFinset Bx, (∏ t, (n.choose (k t) : ℝ)) * w k := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun P : ι → Finset (Fin n) => fun t => (P t).card)
    (t := Fintype.piFinset Bx) (fun P hP => by
      simp only [Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hP
      simpa [Fintype.mem_piFinset] using hP)]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [Fintype.mem_piFinset] at hk
  have hfib : (Fintype.piFinset (fun t => (univ : Finset (Finset (Fin n))).filter
      (fun X => X.card ∈ Bx t))).filter (fun P => (fun t => (P t).card) = k) =
      Fintype.piFinset fun t => powersetCard (k t) (univ : Finset (Fin n)) := by
    ext P
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_univ, true_and,
      Finset.mem_powersetCard, Finset.subset_univ, funext_iff]
    exact ⟨fun h t => h.2 t, fun h => ⟨fun t => by rw [h t]; exact hk t, h⟩⟩
  rw [hfib, Finset.sum_congr rfl fun P hP => by
      simp only [Fintype.mem_piFinset, Finset.mem_powersetCard] at hP
      rw [show (fun t => (P t).card) = k from funext fun t => (hP t).2],
    Finset.sum_const, Fintype.card_piFinset, nsmul_eq_mul]
  simp

/-- Removing one coordinate from a sum over a box. -/
lemma s088_sum_split (Bx : ι → Finset ℕ) (w : ι) (x0 : ℕ) (F : (ι → ℕ) → ℝ) :
    ∑ k ∈ Fintype.piFinset Bx, F k =
      ∑ x ∈ Bx w, ∑ k ∈ Fintype.piFinset (Function.update Bx w {x0}),
        F (Function.update k w x) := by
  rw [← Finset.sum_product']
  refine (Finset.sum_nbij' (fun k => (k w, Function.update k w x0))
    (fun xk => Function.update xk.2 w xk.1) ?_ ?_ ?_ ?_ ?_)
  · intro k hk
    simp only [Fintype.mem_piFinset] at hk
    simp only [Finset.mem_product, Fintype.mem_piFinset]
    refine ⟨hk w, fun v => ?_⟩
    by_cases h : v = w
    · subst h; simp
    · simp [Function.update_of_ne h, hk v]
  · rintro ⟨x, k⟩ hxk
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hxk
    simp only [Fintype.mem_piFinset]
    intro v
    by_cases h : v = w
    · subst h; simpa using hxk.1
    · have := hxk.2 v
      simp only [Function.update_of_ne h] at this ⊢; exact this
  · intro k _; simp
  · rintro ⟨x, k⟩ hxk
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hxk
    have hkw : k w = x0 := by simpa using hxk.2 w
    simp only [Function.update_self, Function.update_idem, Prod.mk.injEq, true_and]
    rw [← hkw, Function.update_eq_self]
  · intro k _; simp

/-- `∑_{x ∈ B} C(n,x) a^x ≤ e^{n a}`. -/
lemma s088_binom_sum (n : ℕ) (B : Finset ℕ) {a : ℝ} (ha : 0 ≤ a) :
    ∑ x ∈ B, (n.choose x : ℝ) * a ^ x ≤ Real.exp (n * a) := by
  calc ∑ x ∈ B, (n.choose x : ℝ) * a ^ x
      = ∑ x ∈ B.filter (· ≤ n), (n.choose x : ℝ) * a ^ x := by
        rw [Finset.sum_filter_of_ne]
        intro x _ hx
        by_contra h
        apply hx
        rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    _ ≤ ∑ x ∈ range (n + 1), (n.choose x : ℝ) * a ^ x :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun x hx => Finset.mem_range.2 (by have := (Finset.mem_filter.1 hx).2; omega))
          (fun _ _ _ => by positivity)
    _ = (a + 1) ^ n := by
        rw [add_pow]; exact Finset.sum_congr rfl fun x _ => by simp; ring
    _ ≤ Real.exp a ^ n := pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp a) n
    _ = Real.exp (n * a) := (Real.exp_natCast_mul n a).symm

/-- No pendant returns to itself under `α`. -/
def s088NoReturn {V : Type*} (U : Finset V) (α : V → V) : Prop :=
  ∀ u ∈ U, ∀ i : ℕ, 1 ≤ i → (∀ j < i, α^[j] u ∈ U) → α^[i] u ≠ u

lemma s088NoReturn.ne {V : Type*} {U : Finset V} {α : V → V} (h : s088NoReturn U α)
    {u : V} (hu : u ∈ U) : α u ≠ u := by
  have := h u hu 1 le_rfl (fun j hj => by rw [show j = 0 by omega]; exact hu)
  simpa using this

lemma s088NoReturn.mono {V : Type*} {U U' : Finset V} {α : V → V} (h : s088NoReturn U α)
    (hU : U' ⊆ U) : s088NoReturn U' α := fun u hu i hi hj =>
  h u (hU hu) i hi fun j hji => hU (hj j hji)

/-- A pendant that is the anchor of no pendant. -/
lemma s088_exists_top {V : Type*} [DecidableEq V] (U : Finset V) (hU : U.Nonempty) (α : V → V)
    (hinj : Set.InjOn α U) (hnr : s088NoReturn U α) : ∃ w ∈ U, ∀ u ∈ U, α u ≠ w := by
  by_contra hcon
  push Not at hcon
  -- `α` maps `U` onto `U`
  have himg : U.image α = U := by
    refine (Finset.eq_of_subset_of_card_le (fun w hw => ?_) ?_).symm
    · obtain ⟨u, hu, h⟩ := hcon w hw
      exact Finset.mem_image.2 ⟨u, hu, h⟩
    · rw [Finset.card_image_of_injOn hinj]
  have hmaps : ∀ u ∈ U, α u ∈ U := fun u hu => himg ▸ Finset.mem_image_of_mem α hu
  obtain ⟨u0, hu0⟩ := hU
  have hit : ∀ j, α^[j] u0 ∈ U := by
    intro j
    induction j with
    | zero => exact hu0
    | succ j ih => rw [Function.iterate_succ_apply']; exact hmaps _ ih
  obtain ⟨i, hi, j, hj, hij, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := range (U.card + 1)) (t := U) (by simp) (f := fun j => α^[j] u0)
    (fun j _ => hit j)
  -- cancel the common iterates
  have hcancel : ∀ m a b, (∀ k, α^[k] a ∈ U) → (∀ k, α^[k] b ∈ U) →
      α^[m] a = α^[m] b → a = b := by
    intro m
    induction m with
    | zero => intro a b _ _ h; simpa using h
    | succ m ih =>
      intro a b ha hb h
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
      exact ih a b ha hb (hinj (ha m) (hb m) h)
  rcases lt_or_gt_of_ne hij with h | h
  · have : α^[j - i] u0 = u0 := by
      refine hcancel i _ _ (fun k => ?_) hit ?_
      · rw [← Function.iterate_add_apply]; exact hit _
      · rw [← Function.iterate_add_apply, show i + (j - i) = j by omega]; exact heq.symm
    exact hnr u0 hu0 (j - i) (by omega) (fun k _ => hit k) this
  · have : α^[i - j] u0 = u0 := by
      refine hcancel j _ _ (fun k => ?_) hit ?_
      · rw [← Function.iterate_add_apply]; exact hit _
      · rw [← Function.iterate_add_apply, show j + (i - j) = i by omega]; exact heq
    exact hnr u0 hu0 (i - j) (by omega) (fun k _ => hit k) this

/-- The weight of a pendant `u` with anchor `α u`: `C(n, k_u) q^{k_u k_{αu}} e^{-n q^{k_{αu}}}`. -/
noncomputable def s088pend (n : ℕ) (q : ℝ) (k k' : ℕ) : ℝ :=
  (n.choose k : ℝ) * q ^ (k * k') * Real.exp (-(n * q ^ k'))

lemma s088pend_nonneg (n : ℕ) {q : ℝ} (hq : 0 ≤ q) (k k' : ℕ) : 0 ≤ s088pend n q k k' := by
  unfold s088pend; positivity

lemma s088_pend_sum (n : ℕ) {q : ℝ} (hq : 0 ≤ q) (B : Finset ℕ) (k' : ℕ) :
    ∑ x ∈ B, s088pend n q x k' ≤ 1 := by
  unfold s088pend
  have h := s088_binom_sum n B (a := q ^ k') (by positivity)
  calc ∑ x ∈ B, (n.choose x : ℝ) * q ^ (x * k') * Real.exp (-(n * q ^ k'))
      = (∑ x ∈ B, (n.choose x : ℝ) * (q ^ k') ^ x) * Real.exp (-(n * q ^ k')) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ => by rw [← pow_mul, mul_comm k' x]
    _ ≤ Real.exp (n * q ^ k') * Real.exp (-(n * q ^ k')) :=
        mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; simp

/-- **Removing the pendants.** If `G` does not depend on the coordinates of the pendants, the
pendants can be summed out, one that is the anchor of no other pendant at a time. -/
theorem s088_pendants (n : ℕ) {q : ℝ} (hq : 0 ≤ q) (U : Finset ι) (α : ι → ι)
    (hinj : Set.InjOn α U) (hnr : s088NoReturn U α) (G : (ι → ℕ) → ℝ) (hG0 : ∀ k, 0 ≤ G k)
    (hGU : ∀ k k', (∀ v, v ∉ U → k v = k' v) → G k = G k') (Bx : ι → Finset ℕ) :
    ∑ k ∈ Fintype.piFinset Bx, G k * ∏ u ∈ U, s088pend n q (k u) (k (α u)) ≤
      ∑ k ∈ Fintype.piFinset (fun v => if v ∈ U then {0} else Bx v), G k := by
  induction h : U.card generalizing U Bx with
  | zero =>
    rw [Finset.card_eq_zero.1 h]
    simp
  | succ m ih =>
    obtain ⟨w, hwU, hw⟩ := s088_exists_top U (Finset.card_pos.1 (by omega)) α hinj hnr
    set U' := U.erase w with hU'
    have hαw : α w ≠ w := hnr.ne hwU
    set Bx' := Function.update Bx w {0} with hBx'
    have hsplit := s088_sum_split Bx w 0
      (fun k => G k * ∏ u ∈ U, s088pend n q (k u) (k (α u)))
    rw [hsplit]
    have hterm : ∀ x, ∀ k : ι → ℕ, G (Function.update k w x) *
        ∏ u ∈ U, s088pend n q (Function.update k w x u) (Function.update k w x (α u)) =
        (G k * ∏ u ∈ U', s088pend n q (k u) (k (α u))) * s088pend n q x (k (α w)) := by
      intro x k
      have hG : G (Function.update k w x) = G k :=
        hGU _ _ fun v hv => by rw [Function.update_of_ne (fun h => hv (by rw [h]; exact hwU))]
      rw [hG, ← Finset.mul_prod_erase U _ hwU, Function.update_self,
        Function.update_of_ne hαw]
      have : ∀ u ∈ U', s088pend n q (Function.update k w x u)
          (Function.update k w x (α u)) = s088pend n q (k u) (k (α u)) := by
        intro u hu
        have hu1 : u ≠ w := Finset.ne_of_mem_erase hu
        have hu2 : α u ≠ w := hw u (Finset.mem_of_mem_erase hu)
        rw [Function.update_of_ne hu1, Function.update_of_ne hu2]
      rw [Finset.prod_congr rfl this]
      ring
    simp only [hterm]
    rw [Finset.sum_comm]
    calc ∑ k ∈ Fintype.piFinset Bx', ∑ x ∈ Bx w,
          (G k * ∏ u ∈ U', s088pend n q (k u) (k (α u))) * s088pend n q x (k (α w))
        = ∑ k ∈ Fintype.piFinset Bx', (G k * ∏ u ∈ U', s088pend n q (k u) (k (α u))) *
            ∑ x ∈ Bx w, s088pend n q x (k (α w)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
      _ ≤ ∑ k ∈ Fintype.piFinset Bx', G k * ∏ u ∈ U', s088pend n q (k u) (k (α u)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have h0 : 0 ≤ G k * ∏ u ∈ U', s088pend n q (k u) (k (α u)) :=
            mul_nonneg (hG0 k) (Finset.prod_nonneg fun u _ => s088pend_nonneg n hq _ _)
          have := s088_pend_sum n hq (Bx w) (k (α w))
          nlinarith
      _ ≤ ∑ k ∈ Fintype.piFinset (fun v => if v ∈ U' then {0} else Bx' v), G k := by
          refine ih U' (hinj.mono (Finset.coe_subset.2 (Finset.erase_subset _ _)))
            (hnr.mono (Finset.erase_subset _ _)) (fun k k' hk => hGU k k' fun v hv =>
              hk v fun h => hv (Finset.mem_of_mem_erase h)) Bx' ?_
          rw [Finset.card_erase_of_mem hwU, h]; rfl
      _ = ∑ k ∈ Fintype.piFinset (fun v => if v ∈ U then {0} else Bx v), G k := by
          congr 2
          funext v
          by_cases hv : v = w
          · subst hv; simp [hU', hBx', hwU]
          · simp [hU', hBx', Finset.mem_erase, hv]

/-- `∑_{k ∈ B} y^k ≤ 2y` for `B ⊆ {k ≥ 1}` and `0 ≤ y ≤ 1/2`. -/
lemma s088_geom_le (B : Finset ℕ) (hB : ∀ k ∈ B, 1 ≤ k) {y : ℝ} (hy0 : 0 ≤ y)
    (hy : y ≤ 1 / 2) : ∑ k ∈ B, y ^ k ≤ 2 * y := by
  obtain ⟨N, hN⟩ : ∃ N, B ⊆ Icc 1 N := ⟨B.sup id, fun k hk =>
    Finset.mem_Icc.2 ⟨hB k hk, Finset.le_sup (f := id) hk⟩⟩
  have h1 : ∑ k ∈ B, y ^ k ≤ ∑ k ∈ Icc 1 N, y ^ k :=
    Finset.sum_le_sum_of_subset_of_nonneg hN fun _ _ _ => by positivity
  have h2 : ∀ N : ℕ, ∑ k ∈ Icc 1 N, y ^ k ≤ 2 * y - y ^ (N + 1) * 2 := by
    intro N
    induction N with
    | zero => simp; nlinarith
    | succ N ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have : y ^ (N + 1 + 1) ≤ y ^ (N + 1) / 2 := by
        rw [pow_succ]; nlinarith [pow_nonneg hy0 (N + 1)]
      linarith
  have := h2 N
  have : 0 ≤ y ^ (N + 1) * 2 := by positivity
  linarith

/-- The number of families of sets: `∑_{k ∈ box} ∏_t C(n, k_t) ≤ ((n+1)^b)^{|ι|}` when every
`B_t ⊆ [0, b]`. -/
lemma s088_count (n b : ℕ) (Bx : ι → Finset ℕ) (hB : ∀ t, Bx t ⊆ range (b + 1)) :
    ∑ k ∈ Fintype.piFinset Bx, ∏ t, (n.choose (k t) : ℝ) ≤
      (((n : ℝ) + 1) ^ b) ^ Fintype.card ι := by
  rw [← Finset.prod_univ_sum Bx (fun _ k => (n.choose k : ℝ)), ← Finset.card_univ,
    ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun t _ => Finset.sum_nonneg fun _ _ => by positivity)
    fun t _ => ?_
  calc ∑ k ∈ Bx t, (n.choose k : ℝ) ≤ ∑ k ∈ range (b + 1), (n.choose k : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (hB t) fun _ _ _ => by positivity
    _ ≤ ∑ k ∈ range (b + 1), (n : ℝ) ^ k * 1 ^ (b - k) * (b.choose k : ℝ) :=
        Finset.sum_le_sum fun k hk => by
          have h1 : (n.choose k : ℝ) ≤ (n : ℝ) ^ k := by exact_mod_cast Nat.choose_le_pow n k
          have h2 : (1 : ℝ) ≤ b.choose k := by
            exact_mod_cast Nat.choose_pos (by have := Finset.mem_range.1 hk; omega)
          rw [one_pow, mul_one]; nlinarith [pow_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) k]
    _ = ((n : ℝ) + 1) ^ b := (add_pow _ _ _).symm

end sums

end Modal.Random
