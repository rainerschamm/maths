import Maths.Random.S100Harris
import Maths.Random.GenSMMoment
import Maths.Random.S062Pair

/-!
# S154, part 1: the events of Lemma 154 and the probabilities of one and of two subsets

At `p = 1/2`, for sets `D, T, O` of points with `D ∩ O = ∅`.

* `s154X V O x`: the book's `X_V`, the points of `O` that receive no arrow from `V`;
  `s154H T O V xs`: the book's `H_V` ((A) every point outside `T` sends an arrow into `V`,
  (B) `|X_V| = xs`, (C) every point outside `V` sends an arrow into `X_V`);
  `s154Ev D T O v xs`: some `v`-subset `V ⊆ D` satisfies `H_V` (the book's `N ≥ 1`).
* The counted configurations are pairs `(V, X)` with `|V| = v`, `V ⊆ D`, `|X| = xs`, `X ⊆ O`;
  `s154G T O (V, X)`: (A), `X = X_V` written as prescribed arrows (`s154B`), and (C) for `X`
  (`s154Cv`). It implies `H_V` (`s154_G_H`), and `X` is determined by `V` (`s154_G_X`).
* `s154_pr_G`: `Pr(G) = (1 - q)^{|Tᶜ|} q^{xs} (1 - q)^{|O| - xs} (1 - 2^{-xs})^{n - v}` with
  `q = 2^{-v}` (exact; the three parts read disjoint arrows).
* `s154_pr_GG_le`: for two configurations, `Pr(G ∧ G') ≤ Pr(A ∧ A') ∏_{o ∈ O} f(o)` with the
  per-point factors of the book's leaf part (`(C)` dropped for both).
-/

namespace Modal.Random

open Finset

variable {n : ℕ}

/-! ## Definitions -/

/-- `X_V`: the points of `O` that receive no arrow from `V`. -/
def s154X (V O : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Finset (Fin n) :=
  O.filter fun o => ∀ w ∈ V, x (w, o) = false

/-- The book's event `H_V`. -/
def s154H (T O V : Finset (Fin n)) (xs : ℕ) (x : Fin n × Fin n → Bool) : Prop :=
  (∀ u, u ∉ T → ∃ w ∈ V, x (u, w) = true) ∧ (s154X V O x).card = xs ∧
    ∀ u, u ∉ V → ∃ o ∈ s154X V O x, x (u, o) = true

/-- Some `v`-subset of `D` satisfies `H_V`. -/
def s154Ev (D T O : Finset (Fin n)) (v xs : ℕ) (x : Fin n × Fin n → Bool) : Prop :=
  ∃ V ∈ powersetCard v D, s154H T O V xs x

/-- (A): every point outside `T` sends an arrow into `V`. -/
def s154A (T V : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  ∀ u ∈ univ \ T, ∃ w ∈ V, x (u, w) = true

/-- The leaf condition at one point `o` of `O`. -/
def s154Bo (V X : Finset (Fin n)) (o : Fin n) (x : Fin n × Fin n → Bool) : Prop :=
  (o ∈ X → ∀ w ∈ V, x (w, o) = false) ∧ (o ∉ X → ∃ w ∈ V, x (w, o) = true)

/-- `X = X_V` (on `O`). -/
def s154B (O V X : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  ∀ o ∈ O, s154Bo V X o x

/-- (C) for `X`: every point outside `V` sends an arrow into `X`. -/
def s154Cv (V X : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  ∀ u ∈ univ \ V, ∃ o ∈ X, x (u, o) = true

/-- The event of a configuration `(V, X)`. -/
def s154G (T O : Finset (Fin n)) (VX : Finset (Fin n) × Finset (Fin n))
    (x : Fin n × Fin n → Bool) : Prop :=
  s154A T VX.1 x ∧ s154B O VX.1 VX.2 x ∧ s154Cv VX.1 VX.2 x

/-- The configurations. -/
def s154Cfg (D O : Finset (Fin n)) (v xs : ℕ) : Finset (Finset (Fin n) × Finset (Fin n)) :=
  powersetCard v D ×ˢ powersetCard xs O

/-! ## The event of a configuration gives `H_V` -/

lemma s154_G_X {O V X : Finset (Fin n)} {x : Fin n × Fin n → Bool} (hX : X ⊆ O)
    (hB : s154B O V X x) : s154X V O x = X := by
  ext o
  simp only [s154X, mem_filter]
  constructor
  · rintro ⟨hO, hf⟩
    by_contra hx
    obtain ⟨w, hw, h⟩ := (hB o hO).2 hx
    rw [hf w hw] at h; exact Bool.false_ne_true h
  · intro hx
    exact ⟨hX hx, (hB o (hX hx)).1 hx⟩

lemma s154_G_H {T O V X : Finset (Fin n)} {xs : ℕ} {x : Fin n × Fin n → Bool} (hX : X ⊆ O)
    (hXc : X.card = xs) (hG : s154G T O (V, X) x) : s154H T O V xs x := by
  obtain ⟨hA, hB, hC⟩ := hG
  have e := s154_G_X hX hB
  refine ⟨fun u hu => hA u (mem_sdiff.2 ⟨mem_univ _, hu⟩), by rw [e, hXc], fun u hu => ?_⟩
  rw [e]; exact hC u (mem_sdiff.2 ⟨mem_univ _, hu⟩)

lemma s154_G_unique {T O V X X' : Finset (Fin n)} {x : Fin n × Fin n → Bool} (hX : X ⊆ O)
    (hX' : X' ⊆ O) (hG : s154G T O (V, X) x) (hG' : s154G T O (V, X') x) : X = X' := by
  rw [← s154_G_X hX hG.2.1, ← s154_G_X hX' hG'.2.1]

/-! ## Two tools -/

lemma s154_allF (K : Finset (Fin n × Fin n)) :
    pr (1 / 2) (fun x => ∀ i ∈ K, x i = false) = (1 / 2 : ℝ) ^ K.card := by
  rw [pr_allFalse]; norm_num

lemma s154_some (K : Finset (Fin n × Fin n)) :
    pr (1 / 2) (fun x => ∃ i ∈ K, x i = true) = 1 - (1 / 2 : ℝ) ^ K.card := by
  rw [pr_someTrue]; norm_num

/-- Both of two sets of coordinates contain a present one. -/
lemma s154_pr_two_some (K K' : Finset (Fin n × Fin n)) :
    pr (1 / 2) (fun x => (∃ i ∈ K, x i = true) ∧ ∃ i ∈ K', x i = true) =
      1 - (1 / 2 : ℝ) ^ K.card - (1 / 2 : ℝ) ^ K'.card + (1 / 2 : ℝ) ^ (K ∪ K').card := by
  classical
  have h1 := s100_pr_add_compl (p := (1 / 2 : ℝ)) (fun x => ∃ i ∈ K', x i = true)
    (fun x => ∃ i ∈ K, x i = true)
  have h2 := s100_pr_add_compl (p := (1 / 2 : ℝ)) (fun x => ∃ i ∈ K, x i = true)
    (fun x => ¬ ∃ i ∈ K', x i = true)
  have e1 := s154_some K
  have e2 : pr (1 / 2) (fun x => ¬ ∃ i ∈ K', x i = true) = (1 / 2 : ℝ) ^ K'.card := by
    rw [← s154_allF K']
    exact pr_congr fun x => by simp
  have e3 : pr (1 / 2) (fun x => ¬ (∃ i ∈ K, x i = true) ∧ ¬ ∃ i ∈ K', x i = true) =
      (1 / 2 : ℝ) ^ (K ∪ K').card := by
    rw [← s154_allF (K ∪ K')]
    refine pr_congr fun x => ?_
    simp only [not_exists, not_and, Bool.not_eq_true, mem_union]
    constructor
    · rintro ⟨h, h'⟩ i (hi | hi)
      exacts [h i hi, h' i hi]
    · intro h; exact ⟨fun i hi => h i (Or.inl hi), fun i hi => h i (Or.inr hi)⟩
  have e4 : pr (1 / 2) (fun x => (∃ i ∈ K, x i = true) ∧ ∃ i ∈ K', x i = true) =
      pr (1 / 2) (fun x => (∃ i ∈ K', x i = true) ∧ ∃ i ∈ K, x i = true) :=
    pr_congr fun x => and_comm
  have e5 : pr (1 / 2) (fun x => ¬ (∃ i ∈ K', x i = true) ∧ ∃ i ∈ K, x i = true) +
      pr (1 / 2) (fun x => ¬ (∃ i ∈ K, x i = true) ∧ ¬ ∃ i ∈ K', x i = true) =
      pr (1 / 2) (fun x => ¬ ∃ i ∈ K', x i = true) := by
    rw [← h2]
    congr 1
    exact pr_congr fun x => and_comm
  rw [e4]; linarith

/-- The arrows `{u} × V`. -/
lemma s154_card_row (u : Fin n) (V : Finset (Fin n)) : (({u} : Finset (Fin n)) ×ˢ V).card =
    V.card := by
  rw [card_product, card_singleton, one_mul]

lemma s154_card_col (o : Fin n) (V : Finset (Fin n)) : (V ×ˢ ({o} : Finset (Fin n))).card =
    V.card := by
  rw [card_product, card_singleton, mul_one]

/-! ## One configuration -/

section One

variable {T O V X : Finset (Fin n)}

lemma s154_dep_A : DependsOn (s154A T V) {i : Fin n × Fin n | i.2 ∈ V} := by
  intro x y h
  unfold s154A
  refine forall₂_congr fun u _ => exists_congr fun w => and_congr_right fun hw => ?_
  rw [h (u, w) hw]

lemma s154_dep_B : DependsOn (s154B O V X) {i : Fin n × Fin n | i.1 ∈ V ∧ i.2 ∈ O} := by
  intro x y h
  unfold s154B s154Bo
  refine forall₂_congr fun o ho => and_congr (imp_congr_right fun _ =>
    forall₂_congr fun w hw => ?_) (imp_congr_right fun _ =>
      exists_congr fun w => and_congr_right fun hw => ?_)
  · rw [h (w, o) ⟨hw, ho⟩]
  · rw [h (w, o) ⟨hw, ho⟩]

lemma s154_dep_C : DependsOn (s154Cv V X) {i : Fin n × Fin n | i.1 ∉ V ∧ i.2 ∈ X} := by
  intro x y h
  unfold s154Cv
  refine forall₂_congr fun u hu => exists_congr fun o => and_congr_right fun ho => ?_
  rw [h (u, o) ⟨(mem_sdiff.1 hu).2, ho⟩]

lemma s154_pr_A (T V : Finset (Fin n)) :
    pr (1 / 2) (s154A T V) = (1 - (1 / 2 : ℝ) ^ V.card) ^ (univ \ T).card := by
  have h := pr_forall_finset (p := (1 / 2 : ℝ)) (univ \ T)
    (fun u x => ∃ w ∈ V, x (u, w) = true) (fun u => ↑(({u} : Finset (Fin n)) ×ˢ V)) ?_ ?_
  · unfold s154A
    rw [h]
    have hone : ∀ u, pr (1 / 2) (fun x : Fin n × Fin n → Bool => ∃ w ∈ V, x (u, w) = true) =
        1 - (1 / 2 : ℝ) ^ V.card := by
      intro u
      have := s154_some (({u} : Finset (Fin n)) ×ˢ V)
      rw [s154_card_row] at this
      rw [← this]
      exact pr_congr fun x => by simp
    rw [Finset.prod_congr rfl fun u _ => hone u, prod_const]
  · intro u _ x x' hxy
    refine exists_congr fun v => and_congr_right fun hv => ?_
    rw [hxy (u, v) (by simp [hv])]
  · intro u _ u' _ huu'
    rw [Finset.disjoint_coe, Finset.disjoint_left]
    rintro ⟨a', a''⟩ h1 h2
    simp only [mem_product, mem_singleton] at h1 h2
    exact huu' (h1.1.symm.trans h2.1)

lemma s154_pr_C (V X : Finset (Fin n)) :
    pr (1 / 2) (s154Cv V X) = (1 - (1 / 2 : ℝ) ^ X.card) ^ (univ \ V).card := by
  have h := pr_forall_finset (p := (1 / 2 : ℝ)) (univ \ V)
    (fun u x => ∃ o ∈ X, x (u, o) = true) (fun u => ↑(({u} : Finset (Fin n)) ×ˢ X)) ?_ ?_
  · unfold s154Cv
    rw [h]
    have hone : ∀ u, pr (1 / 2) (fun x : Fin n × Fin n → Bool => ∃ o ∈ X, x (u, o) = true) =
        1 - (1 / 2 : ℝ) ^ X.card := by
      intro u
      have := s154_some (({u} : Finset (Fin n)) ×ˢ X)
      rw [s154_card_row] at this
      rw [← this]
      exact pr_congr fun x => by simp
    rw [Finset.prod_congr rfl fun u _ => hone u, prod_const]
  · intro u _ x x' hxy
    refine exists_congr fun v => and_congr_right fun hv => ?_
    rw [hxy (u, v) (by simp [hv])]
  · intro u _ u' _ huu'
    rw [Finset.disjoint_coe, Finset.disjoint_left]
    rintro ⟨a', a''⟩ h1 h2
    simp only [mem_product, mem_singleton] at h1 h2
    exact huu' (h1.1.symm.trans h2.1)

lemma s154_pr_Bo (V X : Finset (Fin n)) (o : Fin n) :
    pr (1 / 2) (s154Bo V X o) =
      if o ∈ X then (1 / 2 : ℝ) ^ V.card else 1 - (1 / 2 : ℝ) ^ V.card := by
  by_cases ho : o ∈ X
  · rw [if_pos ho, ← s154_card_col o V, ← s154_allF (V ×ˢ {o})]
    exact pr_congr fun x => by simp [s154Bo, ho]
  · rw [if_neg ho, ← s154_card_col o V]
    rw [← s154_some (V ×ˢ ({o} : Finset (Fin n)))]
    exact pr_congr fun x => by simp [s154Bo, ho]

lemma s154_pr_B (hX : X ⊆ O) : pr (1 / 2) (s154B O V X) =
    ((1 / 2 : ℝ) ^ V.card) ^ X.card * (1 - (1 / 2 : ℝ) ^ V.card) ^ (O.card - X.card) := by
  classical
  have h := pr_forall_finset (p := (1 / 2 : ℝ)) O (fun o => s154Bo V X o)
    (fun o => ↑(V ×ˢ ({o} : Finset (Fin n)))) ?_ ?_
  · unfold s154B
    rw [h, Finset.prod_congr rfl fun o _ => s154_pr_Bo V X o, Finset.prod_ite, prod_const,
      prod_const]
    have e1 : O.filter (fun o => o ∈ X) = X := by
      ext o; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hX h, h⟩⟩
    have e2 : (O.filter (fun o => o ∉ X)).card = O.card - X.card := by
      rw [← card_sdiff_of_subset hX]; congr 1; ext o; simp [mem_sdiff]
    rw [e1, e2]
  · intro o _ x x' hxy
    unfold s154Bo
    refine and_congr (imp_congr_right fun _ => forall₂_congr fun w hw => ?_)
      (imp_congr_right fun _ => exists_congr fun w => and_congr_right fun hw => ?_)
    · rw [hxy (w, o) (by simp [hw])]
    · rw [hxy (w, o) (by simp [hw])]
  · intro o _ o' _ hoo'
    rw [Finset.disjoint_coe, Finset.disjoint_left]
    rintro ⟨a', a''⟩ h1 h2
    simp only [mem_product, mem_singleton] at h1 h2
    exact hoo' (h1.2.symm.trans h2.2)

/-- **The probability of one configuration** (exact). -/
theorem s154_pr_G (hVO : Disjoint V O) (hX : X ⊆ O) : pr (1 / 2) (s154G T O (V, X)) =
    (1 - (1 / 2 : ℝ) ^ V.card) ^ (univ \ T).card *
      (((1 / 2 : ℝ) ^ V.card) ^ X.card * (1 - (1 / 2 : ℝ) ^ V.card) ^ (O.card - X.card)) *
      (1 - (1 / 2 : ℝ) ^ X.card) ^ (univ \ V).card := by
  have hBC := pr_and (p := (1 / 2 : ℝ)) (s154_dep_B (O := O) (V := V) (X := X))
    (s154_dep_C (V := V) (X := X)) (by
      rw [Set.disjoint_left]; rintro i ⟨h1, -⟩ ⟨h2, -⟩; exact h2 h1)
  have hA := pr_and (p := (1 / 2 : ℝ)) (s154_dep_A (T := T) (V := V))
    ((s154_dep_B (O := O) (V := V) (X := X)).and (s154_dep_C (V := V) (X := X))) (by
      rw [Set.disjoint_left]
      rintro i h1 (⟨-, h2⟩ | ⟨-, h2⟩)
      · exact Finset.disjoint_left.1 hVO h1 h2
      · exact Finset.disjoint_left.1 hVO h1 (hX h2))
  unfold s154G
  simp only
  rw [hA, hBC, s154_pr_A, s154_pr_B hX, s154_pr_C]
  ring

end One

/-! ## Two configurations -/

section Two

variable {T O V X V' X' : Finset (Fin n)}

/-- The per-point factor of the leaf part. -/
noncomputable def s154f (V V' X X' : Finset (Fin n)) (o : Fin n) : ℝ :=
  if o ∈ X ∧ o ∈ X' then (1 / 2 : ℝ) ^ (V ∪ V').card
  else if o ∈ X then (1 / 2 : ℝ) ^ V.card
  else if o ∈ X' then (1 / 2 : ℝ) ^ V'.card
  else 1 - (1 / 2 : ℝ) ^ V.card - (1 / 2 : ℝ) ^ V'.card + (1 / 2 : ℝ) ^ (V ∪ V').card

lemma s154_pr_AA (T V V' : Finset (Fin n)) :
    pr (1 / 2) (fun x => s154A T V x ∧ s154A T V' x) =
      (1 - (1 / 2 : ℝ) ^ V.card - (1 / 2 : ℝ) ^ V'.card + (1 / 2 : ℝ) ^ (V ∪ V').card) ^
        (univ \ T).card := by
  have h := pr_forall_finset (p := (1 / 2 : ℝ)) (univ \ T)
    (fun u x => (∃ w ∈ V, x (u, w) = true) ∧ ∃ w ∈ V', x (u, w) = true)
    (fun u => ↑(({u} : Finset (Fin n)) ×ˢ (V ∪ V'))) ?_ ?_
  · have e : pr (1 / 2) (fun x => s154A T V x ∧ s154A T V' x) =
        pr (1 / 2) (fun x => ∀ u ∈ univ \ T,
          (∃ w ∈ V, x (u, w) = true) ∧ ∃ w ∈ V', x (u, w) = true) :=
      pr_congr fun x => by unfold s154A; exact forall₂_and.symm
    rw [e, h]
    have hone : ∀ u, pr (1 / 2) (fun x : Fin n × Fin n → Bool =>
        (∃ w ∈ V, x (u, w) = true) ∧ ∃ w ∈ V', x (u, w) = true) =
        1 - (1 / 2 : ℝ) ^ V.card - (1 / 2 : ℝ) ^ V'.card + (1 / 2 : ℝ) ^ (V ∪ V').card := by
      intro u
      have := s154_pr_two_some (({u} : Finset (Fin n)) ×ˢ V) ({u} ×ˢ V')
      rw [s154_card_row, s154_card_row, ← product_union, s154_card_row] at this
      rw [← this]
      exact pr_congr fun x => by simp
    rw [Finset.prod_congr rfl fun u _ => hone u, prod_const]
  · intro u _ x x' hxy
    refine and_congr (exists_congr fun v => and_congr_right fun hv => ?_)
      (exists_congr fun v => and_congr_right fun hv => ?_)
    · rw [hxy (u, v) (by simp [hv])]
    · rw [hxy (u, v) (by simp [hv])]
  · intro u _ u' _ huu'
    rw [Finset.disjoint_coe, Finset.disjoint_left]
    rintro ⟨a', a''⟩ h1 h2
    simp only [mem_product, mem_singleton] at h1 h2
    exact huu' (h1.1.symm.trans h2.1)

lemma s154_pr_BBo (V V' X X' : Finset (Fin n)) (o : Fin n) :
    pr (1 / 2) (fun x => s154Bo V X o x ∧ s154Bo V' X' o x) ≤ s154f V V' X X' o := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  unfold s154f
  by_cases h1 : o ∈ X <;> by_cases h2 : o ∈ X'
  · rw [if_pos ⟨h1, h2⟩]
    have e : (1 / 2 : ℝ) ^ (V ∪ V').card = pr (1 / 2) (fun x => ∀ i ∈ (V ∪ V') ×ˢ
        ({o} : Finset (Fin n)), x i = false) := by
      rw [s154_allF, s154_card_col]
    rw [e]
    refine pr_mono hp hp1 fun x hx => ?_
    intro i hi
    obtain ⟨w, o'⟩ := i
    simp only [mem_product, mem_singleton, mem_union] at hi
    obtain ⟨hw | hw, rfl⟩ := hi
    · exact hx.1.1 h1 w hw
    · exact hx.2.1 h2 w hw
  · rw [if_neg (fun h => h2 h.2), if_pos h1]
    have e : (1 / 2 : ℝ) ^ V.card = pr (1 / 2) (fun x => ∀ i ∈ V ×ˢ
        ({o} : Finset (Fin n)), x i = false) := by
      rw [s154_allF, s154_card_col]
    rw [e]
    refine pr_mono hp hp1 fun x hx => ?_
    intro i hi
    obtain ⟨w, o'⟩ := i
    simp only [mem_product, mem_singleton] at hi
    obtain ⟨hw, rfl⟩ := hi
    exact hx.1.1 h1 w hw
  · rw [if_neg (fun h => h1 h.1), if_neg h1, if_pos h2]
    have e : (1 / 2 : ℝ) ^ V'.card = pr (1 / 2) (fun x => ∀ i ∈ V' ×ˢ
        ({o} : Finset (Fin n)), x i = false) := by
      rw [s154_allF, s154_card_col]
    rw [e]
    refine pr_mono hp hp1 fun x hx => ?_
    intro i hi
    obtain ⟨w, o'⟩ := i
    simp only [mem_product, mem_singleton] at hi
    obtain ⟨hw, rfl⟩ := hi
    exact hx.2.1 h2 w hw
  · rw [if_neg (fun h => h1 h.1), if_neg h1, if_neg h2]
    have := s154_pr_two_some (V ×ˢ ({o} : Finset (Fin n))) (V' ×ˢ {o})
    rw [s154_card_col, s154_card_col, ← union_product, s154_card_col] at this
    rw [← this]
    refine le_of_eq (pr_congr fun x => ?_)
    simp only [s154Bo, h1, h2, IsEmpty.forall_iff, not_false_eq_true, forall_const, true_and,
      mem_product, mem_singleton]
    constructor
    · rintro ⟨⟨w, hw, hx⟩, ⟨w', hw', hx'⟩⟩
      exact ⟨⟨(w, o), ⟨hw, rfl⟩, hx⟩, ⟨(w', o), ⟨hw', rfl⟩, hx'⟩⟩
    · rintro ⟨⟨⟨w, o1⟩, ⟨hw, rfl⟩, hx⟩, ⟨⟨w', o2⟩, ⟨hw', rfl⟩, hx'⟩⟩
      exact ⟨⟨w, hw, hx⟩, ⟨w', hw', hx'⟩⟩

lemma s154_pr_BB (O V V' X X' : Finset (Fin n)) :
    pr (1 / 2) (fun x => s154B O V X x ∧ s154B O V' X' x) ≤ ∏ o ∈ O, s154f V V' X X' o := by
  have h := pr_forall_finset (p := (1 / 2 : ℝ)) O
    (fun o x => s154Bo V X o x ∧ s154Bo V' X' o x)
    (fun o => ↑((V ∪ V') ×ˢ ({o} : Finset (Fin n)))) ?_ ?_
  · have e : pr (1 / 2) (fun x => s154B O V X x ∧ s154B O V' X' x) =
        pr (1 / 2) (fun x => ∀ o ∈ O, s154Bo V X o x ∧ s154Bo V' X' o x) :=
      pr_congr fun x => by unfold s154B; exact forall₂_and.symm
    rw [e, h]
    exact Finset.prod_le_prod₀ (fun o _ => pr_nonneg (by norm_num) (by norm_num) _)
      (fun o _ => s154_pr_BBo V V' X X' o)
  · intro o _ x x' hxy
    unfold s154Bo
    refine and_congr (and_congr (imp_congr_right fun _ => forall₂_congr fun w hw => ?_)
      (imp_congr_right fun _ => exists_congr fun w => and_congr_right fun hw => ?_))
      (and_congr (imp_congr_right fun _ => forall₂_congr fun w hw => ?_)
      (imp_congr_right fun _ => exists_congr fun w => and_congr_right fun hw => ?_))
    all_goals rw [hxy (w, o) (by simp [hw])]
  · intro o _ o' _ hoo'
    rw [Finset.disjoint_coe, Finset.disjoint_left]
    rintro ⟨a', a''⟩ h1 h2
    simp only [mem_product, mem_singleton] at h1 h2
    exact hoo' (h1.2.symm.trans h2.2)

/-- **The pair bound**: `Pr(G ∧ G') ≤ Pr(A ∧ A') ∏_{o ∈ O} f(o)` (`(C)` dropped). -/
theorem s154_pr_GG_le (hVO : Disjoint (V ∪ V') O) :
    pr (1 / 2) (fun x => s154G T O (V, X) x ∧ s154G T O (V', X') x) ≤
      (1 - (1 / 2 : ℝ) ^ V.card - (1 / 2 : ℝ) ^ V'.card + (1 / 2 : ℝ) ^ (V ∪ V').card) ^
        (univ \ T).card * ∏ o ∈ O, s154f V V' X X' o := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hdA : DependsOn (fun x => s154A T V x ∧ s154A T V' x)
      {i : Fin n × Fin n | i.2 ∈ V ∪ V'} := by
    have := (s154_dep_A (T := T) (V := V)).and (s154_dep_A (T := T) (V := V'))
    refine this.mono ?_
    rintro i (h | h)
    · exact mem_union_left _ h
    · exact mem_union_right _ h
  have hdB : DependsOn (fun x => s154B O V X x ∧ s154B O V' X' x)
      {i : Fin n × Fin n | i.2 ∈ O} := by
    have := (s154_dep_B (O := O) (V := V) (X := X)).and (s154_dep_B (O := O) (V := V') (X := X'))
    refine this.mono ?_
    rintro i (h | h)
    · exact h.2
    · exact h.2
  have hind := pr_and (p := (1 / 2 : ℝ)) hdA hdB (by
    rw [Set.disjoint_left]; intro i h1 h2; exact Finset.disjoint_left.1 hVO h1 h2)
  calc pr (1 / 2) (fun x => s154G T O (V, X) x ∧ s154G T O (V', X') x)
      ≤ pr (1 / 2) (fun x => (s154A T V x ∧ s154A T V' x) ∧
          (s154B O V X x ∧ s154B O V' X' x)) :=
        pr_mono hp hp1 fun x ⟨⟨a, b, _⟩, ⟨a', b', _⟩⟩ => ⟨⟨a, a'⟩, ⟨b, b'⟩⟩
    _ = _ := hind
    _ ≤ _ := by
        rw [s154_pr_AA]
        refine mul_le_mul_of_nonneg_left (s154_pr_BB O V V' X X') ?_
        rw [← s154_pr_AA T V V']
        exact pr_nonneg hp hp1 _

end Two

end Modal.Random
