import Maths.Statements.S171.Paths
import Maths.Statements.S017
import Maths.Random.S059Tools

/-!
# S61 (Theorem 61): frame 40703 is present, for every `0 < p < 1`

Source: `thesis/statements/061-frame-40703-present.md`; monograph chapter 7, `thm:40703`.

Frame 40703 (`s017codeFrame 4 40703`; `none` the central point, `some i` the point `y_{i+1}`) has
all arrows except `y₃ → y₁`, `y₄ → y₂`, `y₄ → y₃` (`s061_frame_some`, by `decide`). With
`T, R, P₂, P₁` the clusters of `y₄, y₃, y₂, y₁`, a partition needs `Z(T) = ∅`,
`Z(R) = Z(P₂) = T`, `Z(P₁) = R`.

**Theorem 61** (`s061_present`): `Present p (s017codeFrame 4 40703)` for every `0 < p < 1`.

## The proof: the staged construction of S85, not the book's

The book builds `T` by the stages of Theorem 36 (Lemma 37 and the constants (K1)–(K3)) and finds
`R` inside the set `D` of points missed by `T` with Lemma 60. Here (as for the path frames `P_k`,
`Maths/Statements/S171/Paths.lean`, which is the construction of Theorem 85 that supersedes S61)
both `T` and `R` come from the covering lemma (Lemma 84, `stage_cover`):
* split `Fin n` by residues mod 5 into `W₀, …, W₄` (`part 4 n i`);
* `T` is a `ρ_T`-subset of `W₁` hit by every point (`stage_cover`, `a = ∅`,
  `γ_T = gm 1 = 80 κ_R`, `κ_T = kp 1`);
* `R` is a `ρ_R`-subset of `missed T W₂` hit by every point outside `T` (`stage_cover`, `a = T`,
  `γ_R = gm 0 = 80`, `κ_R = kp 0`): this is the book's Lemma 60 step;
* `P₂ = missed T W₃`, `P₁ = missed R W₄`; every point outside `T` hits `P₂`, every point outside
  `R` hits `P₁` (`stage_last`);
* the rest is the cluster `A` of `x`; it contains `W₀`, which every point hits.
Each stage looks only at arrows ending in its own part, the earlier sets are fixed by arrows ending
in earlier parts, and `pr_condition` makes the conditioning exact. The partition is checked with
Lemma 38 (`s059_mapsOnto_toF`). Limit only: no rate is claimed.
-/

namespace Modal.S061

open Modal Modal.Random Modal.Paths Finset Filter Topology

/-- Frame 40703. -/
abbrev frame40703 : Option (Fin 4) → Option (Fin 4) → Prop := s017codeFrame 4 40703

/-- The absent arrows of frame 40703 among the non-central points are exactly
`y₃ ↛ y₁`, `y₄ ↛ y₂`, `y₄ ↛ y₃`. -/
lemma s061_frame_some (a b : Fin 4) :
    frame40703 (some a) (some b) ↔ ¬ ((a = 2 ∧ b = 0) ∨ (a = 3 ∧ b = 1) ∨ (a = 3 ∧ b = 2)) := by
  fin_cases a <;> fin_cases b <;> decide

lemma s061_frame_none_left (b : Option (Fin 4)) : frame40703 none b := by
  cases b <;> rfl

lemma s061_frame_none_right (a : Option (Fin 4)) : frame40703 a none := by
  cases a <;> rfl

variable {n : ℕ}

/-! ## The construction -/

/-- `T`: a `ρ_T`-subset of `W₁` hit by every point, if there is one. -/
noncomputable def tSet (n ρT : ℕ) (x : Fin n × Fin n → Bool) : Finset (Fin n) :=
  pick (Good ∅ (missed ∅ (part 4 n 1) x) ρT x)

/-- `R`: a `ρ_R`-subset of `missed T W₂` hit by every point outside `T`, if there is one. -/
noncomputable def rSet (n ρR : ℕ) (T : Finset (Fin n)) (x : Fin n × Fin n → Bool) :
    Finset (Fin n) :=
  pick (Good T (missed T (part 4 n 2) x) ρR x)

/-- The four small clusters, indexed by the point: `y₁ ↦ P₁`, `y₂ ↦ P₂`, `y₃ ↦ R`, `y₄ ↦ T`. -/
noncomputable def clusters (n ρT ρR : ℕ) (x : Fin n × Fin n → Bool) : Fin 4 → Finset (Fin n) :=
  fun i => match i with
  | 0 => missed (rSet n ρR (tSet n ρT x) x) (part 4 n 4) x
  | 1 => missed (tSet n ρT x) (part 4 n 3) x
  | 2 => rSet n ρR (tSet n ρT x) x
  | 3 => tSet n ρT x

lemma pick_subset {a D : Finset (Fin n)} {ρ : ℕ} {x : Fin n × Fin n → Bool} :
    pick (Good a D ρ x) ⊆ D := by
  rcases pick_or (Good a D ρ x) with h | h
  · exact h.1
  · rw [h]; exact Finset.empty_subset _

lemma clusters_part (ρT ρR : ℕ) (x : Fin n × Fin n → Bool) (i : Fin 4) :
    clusters n ρT ρR x i ⊆ part 4 n (4 - i.val) := by
  fin_cases i
  · exact missed_subset _ _ _
  · exact missed_subset _ _ _
  · exact pick_subset.trans (missed_subset _ _ _)
  · exact pick_subset.trans (missed_subset _ _ _)

lemma part_disj {i j : ℕ} (hij : i ≠ j) {v : Fin n} (hi : v ∈ part 4 n i)
    (hj : v ∈ part 4 n j) : False := hij ((mem_part.1 hi).symm.trans (mem_part.1 hj))

lemma clusters_disj (ρT ρR : ℕ) (x : Fin n × Fin n → Bool) (i j : Fin 4) (hij : i ≠ j) :
    Disjoint (clusters n ρT ρR x i) (clusters n ρT ρR x j) := by
  refine Finset.disjoint_left.2 fun v hi hj => part_disj ?_ (clusters_part ρT ρR x i hi)
    (clusters_part ρT ρR x j hj)
  intro h
  apply hij
  have := i.isLt; have := j.isLt
  exact Fin.ext (by omega)

/-- **The deterministic step** (Lemma 38): if every point hits `W₀`, both cover stages succeed,
every point outside `T` hits `P₂` and every point outside `R` hits `P₁`, the clusters give a
surjective p-morphism onto frame 40703. -/
theorem mapsOnto_of_stages (hn : 0 < n) {ρT ρR : ℕ} {x : Fin n × Fin n → Bool}
    (hA : ∀ s, ∃ v ∈ part 4 n 0, x (s, v) = true)
    (h1 : ∃ Q, Good ∅ (missed ∅ (part 4 n 1) x) ρT x Q)
    (h2 : ∃ Q, Good (tSet n ρT x) (missed (tSet n ρT x) (part 4 n 2) x) ρR x Q)
    (h3 : ∀ s ∉ tSet n ρT x, ∃ v ∈ missed (tSet n ρT x) (part 4 n 3) x, x (s, v) = true)
    (h4 : ∀ s ∉ rSet n ρR (tSet n ρT x) x,
      ∃ v ∈ missed (rSet n ρR (tSet n ρT x) x) (part 4 n 4) x, x (s, v) = true) :
    MapsOnto (rel fun u v => x (u, v)) frame40703 := by
  classical
  set X := clusters n ρT ρR x with hX
  have hTg := pick_spec h1
  have hRg := pick_spec h2
  have hdisj := clusters_disj ρT ρR x
  rw [← hX] at hdisj
  have hz : (⟨0, hn⟩ : Fin n) ∈ part 4 n 0 := mem_part.2 (by simp)
  have hzX : ∀ i, (⟨0, hn⟩ : Fin n) ∉ X i := fun i h =>
    part_disj (by have := i.isLt; omega) hz (clusters_part ρT ρR x i h)
  -- every point outside the cluster of `i`'s parent hits `X i`
  have hT : ∀ s, ∃ v ∈ X 3, x (s, v) = true := fun s => hTg.2.2 s (Finset.notMem_empty s)
  have hR : ∀ s ∉ X 3, ∃ v ∈ X 2, x (s, v) = true := fun s hs => hRg.2.2 s hs
  have hP2 : ∀ s ∉ X 3, ∃ v ∈ X 1, x (s, v) = true := fun s hs => h3 s hs
  have hP1 : ∀ s ∉ X 2, ∃ v ∈ X 0, x (s, v) = true := fun s hs => h4 s hs
  have hne : ∀ i, (X i).Nonempty := by
    intro i
    fin_cases i
    · obtain ⟨v, hv, _⟩ := hP1 _ (hzX 2); exact ⟨v, hv⟩
    · obtain ⟨v, hv, _⟩ := hP2 _ (hzX 3); exact ⟨v, hv⟩
    · obtain ⟨v, hv, _⟩ := hR _ (hzX 3); exact ⟨v, hv⟩
    · obtain ⟨v, hv, _⟩ := hT ⟨0, hn⟩; exact ⟨v, hv⟩
  -- the absent arrows
  have hRT : ∀ u ∈ X 3, ∀ v ∈ X 2, x (u, v) = false := fun u hu v hv => by
    have := hRg.1 hv
    exact (Finset.mem_filter.1 this).2 u hu
  have hP2T : ∀ u ∈ X 3, ∀ v ∈ X 1, x (u, v) = false := fun u hu v hv =>
    (Finset.mem_filter.1 hv).2 u hu
  have hP1R : ∀ u ∈ X 2, ∀ v ∈ X 0, x (u, v) = false := fun u hu v hv =>
    (Finset.mem_filter.1 hv).2 u hu
  have hfi : ∀ v i, s059toF X v = some i ↔ v ∈ X i := fun v i => s059toF_eq_some hdisj v i
  have hfn : ∀ v, s059toF X v = none ↔ ∀ i, v ∉ X i := fun v => s059toF_eq_none hdisj v
  refine s059_mapsOnto_toF frame40703 x X hdisj hne ⟨_, hzX⟩ (fun u v huv => ?_)
    (fun u t ht => ?_)
  · rcases hfu : s059toF X u with _ | a
    · rw [hfu] at huv; exact absurd (s061_frame_none_left _) huv
    rcases hfv : s059toF X v with _ | b
    · rw [hfv] at huv; exact absurd (s061_frame_none_right _) huv
    rw [hfu, hfv, s061_frame_some, not_not] at huv
    have hu := (hfi u a).1 hfu
    have hv := (hfi v b).1 hfv
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hP1R u hu v hv
    · exact hP2T u hu v hv
    · exact hRT u hu v hv
  · rcases t with _ | j
    · obtain ⟨v, hv, hxv⟩ := hA u
      exact ⟨v, (hfn v).2 fun i h => part_disj (by have := i.isLt; omega) hv
        (clusters_part ρT ρR x i h), hxv⟩
    · -- `u` is not in the cluster of the parent of `j`
      have hpar : ∀ a : Fin 4, s059toF X u = some a →
          ¬ ((a = 2 ∧ j = 0) ∨ (a = 3 ∧ j = 1) ∨ (a = 3 ∧ j = 2)) := by
        intro a ha
        rw [ha, s061_frame_some] at ht
        exact ht
      have hnot : ∀ a : Fin 4, u ∈ X a → ¬ ((a = 2 ∧ j = 0) ∨ (a = 3 ∧ j = 1) ∨
          (a = 3 ∧ j = 2)) := fun a ha => hpar a ((hfi u a).2 ha)
      fin_cases j
      · obtain ⟨v, hv, hxv⟩ := hP1 u fun h => hnot 2 h (by simp)
        exact ⟨v, (hfi v 0).2 hv, hxv⟩
      · obtain ⟨v, hv, hxv⟩ := hP2 u fun h => hnot 3 h (by simp)
        exact ⟨v, (hfi v 1).2 hv, hxv⟩
      · obtain ⟨v, hv, hxv⟩ := hR u fun h => hnot 3 h (by simp)
        exact ⟨v, (hfi v 2).2 hv, hxv⟩
      · obtain ⟨v, hv, hxv⟩ := hT u
        exact ⟨v, (hfi v 3).2 hv, hxv⟩

/-! ## Which arrows each stage looks at -/

/-- A cover event for a fixed `a` depends only on the arrows ending in `W`. -/
lemma cover_dependsOn (a W : Finset (Fin n)) (ρ : ℕ) :
    Random.DependsOn (fun x => ¬ ∃ Q, Good a (missed a W x) ρ x Q) {c | c.2 ∈ W} := by
  intro x y h
  have hW : ∀ s, ∀ v ∈ W, x (s, v) = y (s, v) := fun s v hv => h (s, v) hv
  have hD : missed a W x = missed a W y := missed_congr _ _ fun u _ v hv => hW u v hv
  simp only
  rw [hD]
  exact not_congr (exists_congr fun Q =>
    good_congr (fun s v hv => hW s v (missed_subset _ _ _ hv)) Q)

/-- A last-stage event for a fixed `a` depends only on the arrows ending in `W`. -/
lemma last_dependsOn (a W : Finset (Fin n)) :
    Random.DependsOn (fun x => ¬ ∀ s ∉ a, ∃ v ∈ missed a W x, x (s, v) = true)
      {c | c.2 ∈ W} := by
  intro x y h
  have hW : ∀ s, ∀ v ∈ W, x (s, v) = y (s, v) := fun s v hv => h (s, v) hv
  have hD : missed a W x = missed a W y := missed_congr _ _ fun u _ v hv => hW u v hv
  simp only
  rw [hD]
  exact not_congr (forall₂_congr fun s _ => exists_congr fun v => and_congr_right fun hv => by
    rw [hW s v (missed_subset _ _ _ hv)])

lemma pick_good_congr {a D : Finset (Fin n)} {ρ : ℕ} {x y : Fin n × Fin n → Bool}
    (h : ∀ s, ∀ v ∈ D, x (s, v) = y (s, v)) : pick (Good a D ρ x) = pick (Good a D ρ y) := by
  have : Good a D ρ x = Good a D ρ y := funext fun Q => propext (good_congr h Q)
  rw [this]

lemma tSet_congr (ρT : ℕ) {x y : Fin n × Fin n → Bool}
    (h : ∀ c : Fin n × Fin n, c.2 ∈ part 4 n 1 → x c = y c) : tSet n ρT x = tSet n ρT y := by
  unfold tSet
  have hD : missed ∅ (part 4 n 1) x = missed ∅ (part 4 n 1) y :=
    missed_congr _ _ fun u _ v hv => h (u, v) hv
  rw [hD]
  exact pick_good_congr fun s v hv => h (s, v) (missed_subset _ _ _ hv)

lemma rSet_tSet_congr (ρT ρR : ℕ) {x y : Fin n × Fin n → Bool}
    (h : ∀ c : Fin n × Fin n, (c.2 ∈ part 4 n 1 ∨ c.2 ∈ part 4 n 2) → x c = y c) :
    rSet n ρR (tSet n ρT x) x = rSet n ρR (tSet n ρT y) y := by
  rw [tSet_congr ρT fun c hc => h c (Or.inl hc)]
  unfold rSet
  have hD : missed (tSet n ρT y) (part 4 n 2) x = missed (tSet n ρT y) (part 4 n 2) y :=
    missed_congr _ _ fun u _ v hv => h (u, v) (Or.inr hv)
  rw [hD]
  exact pick_good_congr fun s v hv => h (s, v) (Or.inr (missed_subset _ _ _ hv))

/-! ## The union bound -/

section Prob

variable {p : ℝ}

lemma pr_row_allFalse' (s : Fin n) (d : Finset (Fin n)) :
    pr p (fun x : Fin n × Fin n → Bool => ∀ v ∈ d, x (s, v) = false) = (1 - p) ^ d.card := by
  have hinj : Function.Injective (fun v : Fin n => (s, v)) := fun v v' h => by
    simpa using congrArg Prod.snd h
  rw [← Finset.card_image_of_injective d hinj, ← pr_allFalse]
  exact pr_congr fun x => by simp

/-- **The union bound over the stages.** -/
theorem prob_not_maps_le (hp : 0 ≤ p) (hp1 : p ≤ 1) (hn : 0 < n) (ρT ρR : ℕ) {e1 e2 e3 e4 : ℝ}
    (he2 : 0 ≤ e2) (he3 : 0 ≤ e3) (he4 : 0 ≤ e4)
    (b1 : pr p (fun x => ¬ ∃ Q, Good ∅ (missed ∅ (part 4 n 1) x) ρT x Q) ≤ e1)
    (b2 : ∀ a : Finset (Fin n), a.card = ρT →
      pr p (fun x => ¬ ∃ Q, Good a (missed a (part 4 n 2) x) ρR x Q) ≤ e2)
    (b3 : ∀ a : Finset (Fin n), a.card = ρT →
      pr p (fun x => ¬ ∀ s ∉ a, ∃ v ∈ missed a (part 4 n 3) x, x (s, v) = true) ≤ e3)
    (b4 : ∀ a : Finset (Fin n), a.card = ρR →
      pr p (fun x => ¬ ∀ s ∉ a, ∃ v ∈ missed a (part 4 n 4) x, x (s, v) = true) ≤ e4) :
    prob p (fun E : Config n => ¬ MapsOnto (rel E) frame40703) ≤
      n * (1 - p) ^ (part 4 n 0).card + e1 + e2 + e3 + e4 := by
  rw [prob_eq_pr]
  let T : (Fin n × Fin n → Bool) → Finset (Fin n) := fun x => tSet n ρT x
  let R : (Fin n × Fin n → Bool) → Finset (Fin n) := fun x => rSet n ρR (tSet n ρT x) x
  let F0 : (Fin n × Fin n → Bool) → Prop := fun x =>
    ∃ s ∈ (univ : Finset (Fin n)), ∀ v ∈ part 4 n 0, x (s, v) = false
  let F1 : (Fin n × Fin n → Bool) → Prop := fun x =>
    ¬ ∃ Q, Good ∅ (missed ∅ (part 4 n 1) x) ρT x Q
  let F2 : (Fin n × Fin n → Bool) → Prop := fun x => (T x).card = ρT ∧
    ¬ ∃ Q, Good (T x) (missed (T x) (part 4 n 2) x) ρR x Q
  let F3 : (Fin n × Fin n → Bool) → Prop := fun x => (T x).card = ρT ∧
    ¬ ∀ s ∉ T x, ∃ v ∈ missed (T x) (part 4 n 3) x, x (s, v) = true
  let F4 : (Fin n × Fin n → Bool) → Prop := fun x => (R x).card = ρR ∧
    ¬ ∀ s ∉ R x, ∃ v ∈ missed (R x) (part 4 n 4) x, x (s, v) = true
  have hcover : ∀ x, ¬ MapsOnto (rel fun u v => x (u, v)) frame40703 →
      F0 x ∨ F1 x ∨ F2 x ∨ F3 x ∨ F4 x := by
    intro x hx
    by_contra hc
    simp only [not_or] at hc
    obtain ⟨c0, c1, c2, c3, c4⟩ := hc
    have h1 : ∃ Q, Good ∅ (missed ∅ (part 4 n 1) x) ρT x Q := not_not.1 c1
    have hTc : (T x).card = ρT := (pick_spec h1).2.1
    have h2 : ∃ Q, Good (T x) (missed (T x) (part 4 n 2) x) ρR x Q :=
      not_not.1 fun h => c2 ⟨hTc, h⟩
    have hRc : (R x).card = ρR := (pick_spec h2).2.1
    refine hx (mapsOnto_of_stages hn (fun s => ?_) h1 h2
      (not_not.1 fun h => c3 ⟨hTc, h⟩) (not_not.1 fun h => c4 ⟨hRc, h⟩))
    by_contra hs
    push Not at hs
    exact c0 ⟨s, mem_univ _, fun v hv => by simpa using hs v hv⟩
  have s0 : pr p F0 ≤ n * (1 - p) ^ (part 4 n 0).card := by
    refine (pr_exists_le hp hp1 _ _).trans (le_of_eq ?_)
    simp only [pr_row_allFalse', sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have s2 : pr p F2 ≤ e2 :=
    pr_condition hp hp1 (K := {c : Fin n × Fin n | c.2 ∈ part 4 n 1}) T
      (fun x y hxy => tSet_congr ρT fun c hc => hxy c hc) (fun a => a.card = ρT)
      (fun a x => ¬ ∃ Q, Good a (missed a (part 4 n 2) x) ρR x Q)
      (fun a => (cover_dependsOn a _ ρR).mono fun c hc hK =>
        part_disj (by decide) hK hc) he2 b2
  have s3 : pr p F3 ≤ e3 :=
    pr_condition hp hp1 (K := {c : Fin n × Fin n | c.2 ∈ part 4 n 1}) T
      (fun x y hxy => tSet_congr ρT fun c hc => hxy c hc) (fun a => a.card = ρT)
      (fun a x => ¬ ∀ s ∉ a, ∃ v ∈ missed a (part 4 n 3) x, x (s, v) = true)
      (fun a => (last_dependsOn a _).mono fun c hc hK => part_disj (by decide) hK hc) he3 b3
  have s4 : pr p F4 ≤ e4 :=
    pr_condition hp hp1 (K := {c : Fin n × Fin n | c.2 ∈ part 4 n 1 ∨ c.2 ∈ part 4 n 2}) R
      (fun x y hxy => rSet_tSet_congr ρT ρR fun c hc => hxy c hc) (fun a => a.card = ρR)
      (fun a x => ¬ ∀ s ∉ a, ∃ v ∈ missed a (part 4 n 4) x, x (s, v) = true)
      (fun a => (last_dependsOn a _).mono fun c hc hK => by
        rcases hK with hK | hK
        · exact part_disj (by decide) hK hc
        · exact part_disj (by decide) hK hc) he4 b4
  calc pr p (fun x : Fin n × Fin n → Bool => ¬ MapsOnto (rel fun u v => x (u, v)) frame40703)
      ≤ pr p (fun x => F0 x ∨ F1 x ∨ F2 x ∨ F3 x ∨ F4 x) := pr_mono hp hp1 hcover
    _ ≤ pr p F0 + (pr p F1 + (pr p F2 + (pr p F3 + pr p F4))) := by
        refine (pr_or_le hp hp1 _ _).trans (add_le_add le_rfl ?_)
        refine (pr_or_le hp hp1 _ _).trans (add_le_add le_rfl ?_)
        refine (pr_or_le hp hp1 _ _).trans (add_le_add le_rfl ?_)
        exact pr_or_le hp hp1 _ _
    _ ≤ _ := by linarith [b1]

end Prob

/-! ## The asymptotics -/

/-- For every `ε > 0`, eventually `Pr(𝒢_n has no surjective p-morphism onto 40703) ≤ ε`. -/
theorem eventually_not_maps_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, prob p (fun E : Config n => ¬ MapsOnto (rel E) frame40703) ≤ ε := by
  have hp : 0 ≤ p := hp0.le
  have hp1' : p ≤ 1 := hp1.le
  have hq : 0 < 1 - p := by linarith
  set δ : ℝ := ε / 10 with hδ
  have hδ0 : 0 < δ := by positivity
  set γT := gm p 4 1 with hγT
  set γR := gm p 4 0 with hγR
  set κT := kp p 4 1 with hκT
  set κR := kp p 4 0 with hκR
  have hγT0 : 0 < γT := gm_pos 1
  have hγR0 : 0 < γR := gm_pos 0
  have hκR1 : 1 ≤ κR := one_le_kp hq 0
  have hγTe : γT = 80 * κR := by
    rw [hγT, hκR]; simp only [gm, kp]; norm_num
  have hγRe : γR = 80 := by rw [hγR]; simp only [gm]; norm_num
  obtain ⟨NT, hNT⟩ := stage_cover hp0 hp1 γT κT hγT0 (exp_lt_kp hq 1) (one_le_kp hq 1) δ hδ0
  obtain ⟨NR, hNR⟩ := stage_cover hp0 hp1 γR κR hγR0 (exp_lt_kp hq 0) hκR1 δ hδ0
  have hLt := tendsto_coverL hp0 hp1
  filter_upwards [eventually_ge_atTop NT, eventually_ge_atTop NR,
    eventually_coverL_le hp0 hp1 (γT / (1 - p)) 1 1 one_pos,
    eventually_coverL_le hp0 hp1 (γR / (1 - p)) 1 1 one_pos,
    eventually_coverL_le hp0 hp1 (2 * κT) 2 (1 / 10) (by norm_num),
    hLt.eventually_ge_atTop 1, hLt.eventually_ge_atTop (2 / δ), eventually_ge_atTop 5,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (1 / δ),
    eventually_nq hp0 hp1 4 (by positivity : 0 < δ)]
    with n hnT hnR hbT hbR hT1 hL hL2 hn5 hn1 hnq
  set L := coverL p n with hLdef
  have hn0 : 0 < n := by omega
  have hnR0 : (0 : ℝ) < n := by exact_mod_cast hn0
  set ρT := rhoN p γT n with hρT
  set ρR := rhoN p γR n with hρR
  have brT := rhoN_spec hp0 hp1 (γ := γT) (n := n) (by positivity) (by
    have e : γT * L / (1 - p) = γT / (1 - p) * L := by ring
    rw [e]; linarith)
  have brR := rhoN_spec hp0 hp1 (γ := γR) (n := n) (by positivity) (by
    have e : γR * L / (1 - p) = γR / (1 - p) * L := by ring
    rw [e]; linarith)
  rw [← hρT] at brT
  rw [← hρR] at brR
  have hpart : ∀ i, i ≤ 4 → (1 / 10 : ℝ) * n ≤ (part 4 n i).card := by
    intro i hi
    have := sigma_le_card_part (k := 4) (n := n) hi (by omega)
    have e : (n : ℝ) / (2 * ((4 : ℕ) + 1)) = 1 / 10 * n := by push_cast; ring
    linarith
  -- the lower tails
  have hcT : 2 * (⌈κT * L⌉₊ : ℝ) ≤ (part 4 n 1).card * (1 - p) ^ (∅ : Finset (Fin n)).card := by
    rw [Finset.card_empty, pow_zero, mul_one]
    have h1 : (⌈κT * L⌉₊ : ℝ) < κT * L + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg (by linarith [one_le_kp (k := 4) hq 1]) (by linarith))
    have := hpart 1 (by norm_num)
    linarith
  have hlow : ∀ (γ T : ℝ) (ρ : ℕ) (i : ℕ), i ≤ 4 → 1 ≤ T → 4 * T ≤ 1 / 10 * γ →
      γ * L < n * (1 - p) ^ ρ → 2 * (⌈T * L⌉₊ : ℝ) ≤ (part 4 n i).card * (1 - p) ^ ρ := by
    intro γ T ρ i hi hT hTγ hγ
    have hXY := mul_le_mul_of_nonneg_right (hpart i hi) (pow_nonneg hq.le ρ)
    exact two_ceil_le hT hL (by norm_num : (0 : ℝ) < 1 / 10) (by linarith) hγ hTγ
  have hb1 : pr p (fun x => ¬ ∃ Q, Good ∅ (missed ∅ (part 4 n 1) x) ρT x Q) ≤ 2 / L + δ :=
    hNT n hnT ∅ _ ρT hL hcT brT.1 brT.2
  have hb2 : ∀ a : Finset (Fin n), a.card = ρT →
      pr p (fun x => ¬ ∃ Q, Good a (missed a (part 4 n 2) x) ρR x Q) ≤ 2 / L + δ := by
    intro a ha
    refine hNR n hnR a _ ρR hL ?_ brR.1 brR.2
    rw [ha]
    exact hlow γT κR ρT 2 (by norm_num) hκR1 (by rw [hγTe]; linarith) brT.1
  have hb3 : ∀ a : Finset (Fin n), a.card = ρT →
      pr p (fun x => ¬ ∀ s ∉ a, ∃ v ∈ missed a (part 4 n 3) x, x (s, v) = true) ≤
        2 / L + 1 / n := by
    intro a ha
    refine stage_last hp0 hp1 a _ hL ?_
    rw [ha]
    exact hlow γT 2 ρT 3 (by norm_num) (by norm_num) (by rw [hγTe]; linarith) brT.1
  have hb4 : ∀ a : Finset (Fin n), a.card = ρR →
      pr p (fun x => ¬ ∀ s ∉ a, ∃ v ∈ missed a (part 4 n 4) x, x (s, v) = true) ≤
        2 / L + 1 / n := by
    intro a ha
    refine stage_last hp0 hp1 a _ hL ?_
    rw [ha]
    exact hlow γR 2 ρR 4 (by norm_num) (by norm_num) (by rw [hγRe]; norm_num) brR.1
  have h2L0 : 0 ≤ 2 / L := div_nonneg (by norm_num) (by linarith)
  have hmain := prob_not_maps_le hp hp1' hn0 ρT ρR (by positivity) (by positivity)
    (by positivity) hb1 hb2 hb3 hb4
  have hW0 : (n : ℝ) * (1 - p) ^ (part 4 n 0).card ≤ δ :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq.le (by linarith)
      (card_part_ge (Nat.zero_le 4))) hnR0.le) hnq
  have h2L : 2 / L ≤ δ := by
    rw [div_le_iff₀ (by linarith)]
    rw [div_le_iff₀ hδ0] at hL2
    linarith
  have h1n : 1 / (n : ℝ) ≤ δ := by
    rw [div_le_iff₀ hnR0]
    rw [div_le_iff₀ hδ0] at hn1
    linarith
  linarith

end Modal.S061

namespace Modal

open Modal.Random Filter Topology

/-- **Theorem 61**: for every `0 < p < 1`, frame 40703 is present. -/
theorem s061_present {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Present p (s017codeFrame 4 40703) := by
  unfold Present
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun a ha =>
    Eventually.of_forall fun n => (prob_le_one hp0.le hp1.le _).trans_lt ha⟩
  filter_upwards [S061.eventually_not_maps_le hp0 hp1 (by linarith : 0 < (1 - a) / 2)]
    with n hn
  have := prob_add_not (p := p) (fun E : Config n => MapsOnto (rel E) (s017codeFrame 4 40703))
  linarith

end Modal
