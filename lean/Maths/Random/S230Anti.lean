import Maths.Random.S207Bad
import Maths.Random.Condition
import Maths.Random.PathStages

/-!
# S230, part 3: anticoncentration of the class sizes

The book's condition (S4) (no borderline `s(M)` within `2 log k` of `log n`) holds with
probability `1 - O(log k / √k)` "by the local limit theorem". Here the elementary substitute:

* `s230_pr_cnt`: the number of coordinates of a set `K` in prescribed states is binomial,
  `P(count = j) = C(|K|, j) / 2^{|K|}`;
* `s230_point`: `C(h, j) / 2^h ≤ 1/w` if `4 w² ≤ h + 1` (from `C(2m, m)² (2m + 1) ≤ 16^m`);
* `s230_ac`: for points `u ∈ Q` with two fair coins `x (a u)`, `x (b u)` each and a function `g`
  of the two coins with `g(·, β₀)` not constant, the number of `u` with `g = 1` takes every
  value with probability at most `1/w + 8/|Q|` if `16 w² ≤ |Q|` (condition on the coins
  `x (b u)`; at least `|Q|/4` points have `x (b u) = β₀` by Chebyshev, `s207_cheb`, and these
  contribute a fair binomial).
-/

namespace Modal.S230

open Finset Modal.Random

local notation "Dep" => Modal.Random.DependsOn

section fair

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma s230_pr_or_disj {A B : (ι → Bool) → Prop} (h : ∀ x, ¬ (A x ∧ B x)) :
    pr (1 / 2) (fun x => A x ∨ B x) = pr (1 / 2) A + pr (1 / 2) B := by
  have h1 := pr_and_add_or (p := (1 / 2 : ℝ)) A B
  have h2 : pr (1 / 2) (fun x => A x ∧ B x) = 0 := by
    rw [pr_congr fun x => iff_false_intro (h x)]; exact pr_false
  linarith

lemma s230_pr_le_one (A : (ι → Bool) → Prop) : pr (1 / 2) A ≤ 1 := by
  have := pr_mono (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (A := A) (B := fun _ => True)
    (fun _ _ => trivial)
  rwa [pr_true] at this

lemma s230_pr_nonneg (A : (ι → Bool) → Prop) : 0 ≤ pr (1 / 2) A :=
  pr_nonneg (by norm_num) (by norm_num) A

omit [Fintype ι] [DecidableEq ι] in
lemma s230_dep_eq (a : ι) (b : Bool) : Dep (fun x : ι → Bool => x a = b) {a} := fun x y h => by
  change x a = b ↔ y a = b
  rw [h a rfl]

lemma s230_pr_eq (a : ι) (b : Bool) : pr (1 / 2) (fun x : ι → Bool => x a = b) = 1 / 2 := by
  have h := pr_allEq (p := (1 / 2 : ℝ)) ({a} : Finset ι) (fun _ => b)
  rw [Finset.prod_singleton] at h
  rw [← pr_congr (p := (1 / 2 : ℝ)) (fun x => (by simp : (∀ i ∈ ({a} : Finset ι), x i = b) ↔
    x a = b)), h]
  unfold af; split_ifs <;> norm_num

lemma s230_pr_ne (a : ι) (b : Bool) : pr (1 / 2) (fun x : ι → Bool => ¬ x a = b) = 1 / 2 := by
  have h := pr_add_not (p := (1 / 2 : ℝ)) (fun x : ι → Bool => x a = b)
  rw [s230_pr_eq] at h; linarith

omit [Fintype ι] [DecidableEq ι] in
lemma s230_dep_eq2 (a b : ι) (α β : Bool) :
    Dep (fun x : ι → Bool => x a = α ∧ x b = β) {i | i = a ∨ i = b} := fun x y h => by
  change (x a = α ∧ x b = β) ↔ (y a = α ∧ y b = β)
  rw [h a (Or.inl rfl), h b (Or.inr rfl)]

omit [Fintype ι] [DecidableEq ι] in
lemma s230_dep_eq3 (a b c : ι) (α β γ : Bool) :
    Dep (fun x : ι → Bool => x a = α ∧ x b = β ∧ x c = γ) {i | i = a ∨ i = b ∨ i = c} :=
  fun x y h => by
    change (x a = α ∧ x b = β ∧ x c = γ) ↔ (y a = α ∧ y b = β ∧ y c = γ)
    rw [h a (Or.inl rfl), h b (Or.inr (Or.inl rfl)), h c (Or.inr (Or.inr rfl))]

lemma s230_pr_eq2 {a b : ι} (h : a ≠ b) (α β : Bool) :
    pr (1 / 2) (fun x : ι → Bool => x a = α ∧ x b = β) = 1 / 4 := by
  rw [pr_and (s230_dep_eq a α) (s230_dep_eq b β) (by
    rw [Set.disjoint_singleton]; exact h), s230_pr_eq, s230_pr_eq]
  norm_num

lemma s230_pr_eq3 {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (α β γ : Bool) :
    pr (1 / 2) (fun x : ι → Bool => x a = α ∧ x b = β ∧ x c = γ) = 1 / 8 := by
  rw [pr_and (s230_dep_eq a α) (s230_dep_eq2 b c β γ) (by
    rw [Set.disjoint_left]
    rintro i hi (h | h)
    · exact hab ((Set.mem_singleton_iff.1 hi).symm.trans h)
    · exact hac ((Set.mem_singleton_iff.1 hi).symm.trans h)), s230_pr_eq, s230_pr_eq2 hbc]
  norm_num

/-- The number of coordinates of `K` in the state `c`. -/
def s230_cnt (K : Finset ι) (c : ι → Bool) (x : ι → Bool) : ℕ :=
  (K.filter fun i => x i = c i).card

omit [Fintype ι] [DecidableEq ι] in
lemma s230_cnt_congr (K : Finset ι) (c : ι → Bool) {x y : ι → Bool}
    (h : ∀ i ∈ (↑K : Set ι), x i = y i) : s230_cnt K c x = s230_cnt K c y := by
  unfold s230_cnt
  congr 1
  exact filter_congr fun i hi => by rw [h i (mem_coe.2 hi)]

omit [Fintype ι] [DecidableEq ι] in
lemma s230_dep_cnt (K : Finset ι) (c : ι → Bool) (P : ℕ → Prop) :
    Dep (fun x => P (s230_cnt K c x)) ↑K := fun x y h => by
  change P _ ↔ P _
  rw [s230_cnt_congr K c h]

omit [Fintype ι] in
lemma s230_cnt_insert {K : Finset ι} {a : ι} (ha : a ∉ K) (c : ι → Bool) (x : ι → Bool) :
    s230_cnt (insert a K) c x = s230_cnt K c x + if x a = c a then 1 else 0 := by
  unfold s230_cnt
  rw [filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp [ha])]
  · rfl

/-- **The number of coordinates in prescribed states is binomial.** -/
theorem s230_pr_cnt (K : Finset ι) (c : ι → Bool) (j : ℕ) :
    pr (1 / 2) (fun x => s230_cnt K c x = j) = (K.card.choose j : ℝ) / 2 ^ K.card := by
  induction K using Finset.induction_on generalizing j with
  | empty =>
    cases j with
    | zero => simp [s230_cnt, pr_true]
    | succ j => simp [s230_cnt, pr_false]
  | insert a K ha ih =>
    have hd : Disjoint ({a} : Set ι) ↑K := by
      rw [Set.disjoint_left]; intro i hi hK; rw [Set.mem_singleton_iff.1 hi] at hK
      exact ha (mem_coe.1 hK)
    rw [card_insert_of_notMem ha]
    cases j with
    | zero =>
      have e : ∀ x, s230_cnt (insert a K) c x = 0 ↔ (¬ x a = c a) ∧ s230_cnt K c x = 0 := by
        intro x; rw [s230_cnt_insert ha]; split_ifs with h <;> simp [h]
      rw [pr_congr e, pr_and ((s230_dep_eq a (c a)).not) (s230_dep_cnt K c (· = 0)) hd,
        s230_pr_ne, ih]
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_succ]
      field_simp
    | succ j =>
      have e : ∀ x, s230_cnt (insert a K) c x = j + 1 ↔
          ((x a = c a) ∧ s230_cnt K c x = j) ∨ ((¬ x a = c a) ∧ s230_cnt K c x = j + 1) := by
        intro x; rw [s230_cnt_insert ha]; split_ifs with h <;> simp [h]
      rw [pr_congr e, s230_pr_or_disj (fun x ⟨h1, h2⟩ => h2.1 h1.1),
        pr_and (s230_dep_eq a (c a)) (s230_dep_cnt K c (· = j)) hd,
        pr_and ((s230_dep_eq a (c a)).not) (s230_dep_cnt K c (· = j + 1)) hd,
        s230_pr_eq, s230_pr_ne, ih, ih, Nat.choose_succ_succ]
      push_cast
      rw [pow_succ]
      field_simp

end fair

/-! ## The central binomial coefficient -/

lemma s230_cb_sq (m : ℕ) : (Nat.centralBinom m) ^ 2 * (2 * m + 1) ≤ 16 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := Nat.succ_mul_centralBinom_succ m
    have h1 : (m + 1) ^ 2 * ((Nat.centralBinom (m + 1)) ^ 2 * (2 * (m + 1) + 1)) ≤
        (m + 1) ^ 2 * 16 ^ (m + 1) := by
      calc (m + 1) ^ 2 * ((Nat.centralBinom (m + 1)) ^ 2 * (2 * (m + 1) + 1))
          = ((m + 1) * Nat.centralBinom (m + 1)) ^ 2 * (2 * m + 3) := by ring
        _ = (2 * (2 * m + 1) * Nat.centralBinom m) ^ 2 * (2 * m + 3) := by rw [h]
        _ = 4 * (2 * m + 1) * (2 * m + 3) * ((Nat.centralBinom m) ^ 2 * (2 * m + 1)) := by ring
        _ ≤ 4 * (2 * m + 1) * (2 * m + 3) * 16 ^ m := Nat.mul_le_mul_left _ ih
        _ ≤ 16 * (m + 1) ^ 2 * 16 ^ m := Nat.mul_le_mul_right _ (by nlinarith)
        _ = (m + 1) ^ 2 * 16 ^ (m + 1) := by ring
    exact Nat.le_of_mul_le_mul_left h1 (by positivity)

lemma s230_choose_le (h j : ℕ) : (h.choose j) ^ 2 * (h + 1) ≤ 4 * 4 ^ h := by
  rcases Nat.even_or_odd' h with ⟨m, rfl | rfl⟩
  · have h1 := Nat.choose_le_centralBinom j m
    have h2 := s230_cb_sq m
    calc ((2 * m).choose j) ^ 2 * (2 * m + 1) ≤ (Nat.centralBinom m) ^ 2 * (2 * m + 1) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h1 2)
      _ ≤ 16 ^ m := h2
      _ = 4 ^ (2 * m) := by rw [pow_mul]; norm_num
      _ ≤ 4 * 4 ^ (2 * m) := Nat.le_mul_of_pos_left _ (by norm_num)
  · have h1 : (2 * m + 1).choose j ≤ Nat.centralBinom (m + 1) := by
      have := Nat.choose_le_centralBinom (j + 1) (m + 1)
      have e : (2 * (m + 1)).choose (j + 1) = (2 * m + 1).choose j + (2 * m + 1).choose (j + 1) :=
        Nat.choose_succ_succ _ _
      omega
    have h2 := s230_cb_sq (m + 1)
    calc ((2 * m + 1).choose j) ^ 2 * (2 * m + 1 + 1)
        ≤ (Nat.centralBinom (m + 1)) ^ 2 * (2 * (m + 1) + 1) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left h1 2) (by omega)
      _ ≤ 16 ^ (m + 1) := h2
      _ = 4 * 4 ^ (2 * m + 1) := by
          rw [show (16 : ℕ) = 4 ^ 2 by norm_num, ← pow_mul]; ring

/-- `C(h, j) / 2^h ≤ 1/w` if `4 w² ≤ h + 1`. -/
lemma s230_point {h w : ℕ} (j : ℕ) (hw : 0 < w) (hh : 4 * w ^ 2 ≤ h + 1) :
    (h.choose j : ℝ) / 2 ^ h ≤ 1 / w := by
  have h1 := s230_choose_le h j
  have h2 : (h.choose j * w) ^ 2 ≤ (2 ^ h) ^ 2 := by
    have : (h.choose j) ^ 2 * (4 * w ^ 2) ≤ 4 * 4 ^ h :=
      (Nat.mul_le_mul_left _ hh).trans h1
    have e : ((2 : ℕ) ^ h) ^ 2 = 4 ^ h := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [e]
    nlinarith
  have h3 : h.choose j * w ≤ 2 ^ h := by
    by_contra hc
    exact absurd h2 (not_le.2 (Nat.pow_lt_pow_left (not_le.1 hc) (by norm_num)))
  have h4 : (h.choose j : ℝ) * w ≤ 2 ^ h := by exact_mod_cast h3
  rw [div_le_div_iff₀ (by positivity) (by exact_mod_cast hw)]
  linarith

/-! ## Anticoncentration of a pattern count -/

section ac

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]

/-- The coordinates `a u`, `b u` (`u ∈ Q`) are pairwise different. -/
structure s230_Coords (Q : Finset κ) (a b : κ → ι) : Prop where
  inja : Set.InjOn a ↑Q
  injb : Set.InjOn b ↑Q
  ne : ∀ u ∈ Q, ∀ u' ∈ Q, a u ≠ b u'

/-- The number of the `u ∈ Q` with `g (x (a u)) (x (b u)) = 1`. -/
def s230_pcnt (Q : Finset κ) (a b : κ → ι) (g : Bool → Bool → Bool) (x : ι → Bool) : ℕ :=
  (Q.filter fun u => g (x (a u)) (x (b u)) = true).card

omit [Fintype ι] [DecidableEq κ] in
lemma s230_pcnt_congr (Q : Finset κ) (a b : κ → ι) (g : Bool → Bool → Bool) {x y : ι → Bool}
    (h : ∀ i ∈ (↑(Q.image a ∪ Q.image b) : Set ι), x i = y i) :
    s230_pcnt Q a b g x = s230_pcnt Q a b g y := by
  unfold s230_pcnt
  congr 1
  refine filter_congr fun u hu => ?_
  rw [h (a u) (mem_coe.2 (mem_union_left _ (mem_image_of_mem a hu))),
    h (b u) (mem_coe.2 (mem_union_right _ (mem_image_of_mem b hu)))]

variable {Q : Finset κ} {a b : κ → ι}

/-- Given the coins `β`, a fair binomial part. -/
lemma s230_ac_cond (hco : s230_Coords Q a b) (g : Bool → Bool → Bool) {β0 : Bool}
    (hg : g true β0 ≠ g false β0) {w : ℕ} (hw : 0 < w) (β : κ → Bool)
    (hH : 4 * w ^ 2 ≤ (Q.filter fun u => β u = β0).card + 1) (j : ℕ) :
    pr (1 / 2) (fun x : ι → Bool => (Q.filter fun u => g (x (a u)) (β u) = true).card = j) ≤
      1 / w := by
  classical
  set H := Q.filter fun u => β u = β0 with hHdef
  set αs : Bool := g true β0 with hαs
  have hgα : ∀ α : Bool, g α β0 = true ↔ α = αs := by
    intro α
    cases α <;> cases h1 : g true β0 <;> cases h2 : g false β0 <;> simp_all
  have hHQ : H ⊆ Q := filter_subset _ _
  set X2 : (ι → Bool) → ℕ := fun x => ((Q \ H).filter fun u => g (x (a u)) (β u) = true).card
    with hX2
  have hsplit : ∀ x : ι → Bool, (Q.filter fun u => g (x (a u)) (β u) = true).card =
      s230_cnt (H.image a) (fun _ => αs) x + X2 x := by
    intro x
    have e1 : Q.filter (fun u => g (x (a u)) (β u) = true) =
        H.filter (fun u => g (x (a u)) (β u) = true) ∪
          (Q \ H).filter (fun u => g (x (a u)) (β u) = true) := by
      rw [← filter_union, union_sdiff_of_subset hHQ]
    have e2 : (H.filter fun u => g (x (a u)) (β u) = true).card =
        s230_cnt (H.image a) (fun _ => αs) x := by
      unfold s230_cnt
      rw [filter_image, card_image_of_injOn]
      · congr 1
        refine filter_congr fun u hu => ?_
        rw [(mem_filter.1 hu).2, hgα]
      · exact hco.inja.mono fun u hu => mem_coe.2 (hHQ (mem_filter.1 (mem_coe.1 hu)).1)
    rw [e1, card_union_of_disjoint, e2]
    exact disjoint_filter_filter disjoint_sdiff
  rw [pr_congr fun x => by rw [hsplit x]]
  -- condition on `X₂`
  have hK2 : ∀ x y : ι → Bool, (∀ i ∈ (↑((Q \ H).image a) : Set ι), x i = y i) → X2 x = X2 y := by
    intro x y h
    simp only [hX2]
    congr 1
    refine filter_congr fun u hu => ?_
    rw [h (a u) (mem_coe.2 (mem_image_of_mem a hu))]
  have hdisj : (↑(H.image a) : Set ι) ⊆ (↑((Q \ H).image a) : Set ι)ᶜ := by
    intro i hi hi'
    obtain ⟨u, hu, rfl⟩ := mem_image.1 (mem_coe.1 hi)
    obtain ⟨u', hu', he⟩ := mem_image.1 (mem_coe.1 hi')
    have := hco.inja (mem_coe.2 (mem_sdiff.1 hu').1) (mem_coe.2 (hHQ hu)) he
    exact (mem_sdiff.1 hu').2 (this ▸ hu)
  have hc := pr_condition (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    (K := (↑((Q \ H).image a) : Set ι)) X2 hK2 (fun _ => True)
    (fun e x => s230_cnt (H.image a) (fun _ => αs) x + e = j)
    (fun e => (s230_dep_cnt (H.image a) (fun _ => αs) (fun c => c + e = j)).mono hdisj)
    (ε := 1 / w) (by positivity) (fun e _ => by
      refine (pr_mono (by norm_num) (by norm_num) (B := fun x =>
        s230_cnt (H.image a) (fun _ => αs) x = j - e) fun x hx => by omega).trans ?_
      rw [s230_pr_cnt]
      refine s230_point _ hw ?_
      rw [card_image_of_injOn (hco.inja.mono fun u hu => mem_coe.2 (hHQ (mem_coe.1 hu)))]
      exact hH)
  refine le_trans (le_of_eq (pr_congr fun x => ?_)) hc
  simp

/-- **Anticoncentration**: the number of the `u ∈ Q` with `g = 1` takes every value with
probability at most `1/w + 8/|Q|`. -/
theorem s230_ac (hco : s230_Coords Q a b) (g : Bool → Bool → Bool) {β0 : Bool}
    (hg : g true β0 ≠ g false β0) {w : ℕ} (hw : 0 < w) (hQ : 16 * w ^ 2 ≤ Q.card) (j : ℕ) :
    pr (1 / 2) (fun x => s230_pcnt Q a b g x = j) ≤ 1 / w + 8 / Q.card := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hQ0 : 0 < Q.card := lt_of_lt_of_le (by positivity) hQ
  set βf : (ι → Bool) → κ → Bool := fun x u => if u ∈ Q then x (b u) else false with hβf
  set Good : (κ → Bool) → Prop := fun β => 4 * w ^ 2 ≤ (Q.filter fun u => β u = β0).card + 1
    with hGood
  set F : (κ → Bool) → (ι → Bool) → Prop := fun β x =>
    (Q.filter fun u => g (x (a u)) (β u) = true).card = j with hF
  have hβK : ∀ x y : ι → Bool, (∀ i ∈ (↑(Q.image b) : Set ι), x i = y i) → βf x = βf y := by
    intro x y h
    funext u
    simp only [hβf]
    split_ifs with hu
    · exact h (b u) (mem_coe.2 (mem_image_of_mem b hu))
    · rfl
  have hFdep : ∀ β, Dep (F β) (↑(Q.image b) : Set ι)ᶜ := by
    intro β x y h
    simp only [hF]
    have : (Q.filter fun u => g (x (a u)) (β u) = true) =
        Q.filter fun u => g (y (a u)) (β u) = true := by
      refine filter_congr fun u hu => ?_
      rw [h (a u) (fun hi => by
        obtain ⟨u', hu', he⟩ := mem_image.1 (mem_coe.1 hi)
        exact hco.ne u hu u' hu' he.symm)]
    rw [this]
  have h1 := pr_condition (p := (1 / 2 : ℝ)) hp hp1 (K := (↑(Q.image b) : Set ι)) βf hβK Good F
    hFdep (ε := 1 / w) (by positivity) (fun β hβ => s230_ac_cond hco g hg hw β hβ j)
  -- the tail
  have hA1 : ∀ u ∈ Q, pr (1 / 2) (fun x : ι → Bool => True ∧ x (b u) = β0) =
      1 / 2 * pr (1 / 2) (fun _ : ι → Bool => True) := by
    intro u _
    rw [pr_true, pr_congr (fun x => by rw [true_and]), s230_pr_eq]; norm_num
  have hA2 : ∀ u ∈ Q, ∀ u' ∈ Q, u ≠ u' →
      pr (1 / 2) (fun x : ι → Bool => True ∧ x (b u) = β0 ∧ x (b u') = β0) =
        (1 / 2) ^ 2 * pr (1 / 2) (fun _ : ι → Bool => True) := by
    intro u hu u' hu' hne
    rw [pr_true, pr_congr (fun x => by rw [true_and]),
      pr_and (s230_dep_eq (b u) β0) (s230_dep_eq (b u') β0) (by
        rw [Set.disjoint_singleton]
        exact fun h => hne (hco.injb (mem_coe.2 hu) (mem_coe.2 hu') h)),
      s230_pr_eq, s230_pr_eq]
    norm_num
  have hcheb := Modal.S207.s207_cheb Q (fun _ : ι → Bool => True)
    (fun u x => x (b u) = β0) (t := 1 / 2) (by norm_num) hA1 hA2
    (s := (Q.card : ℝ) / 4) (by positivity)
  have hQr : (0 : ℝ) < Q.card := by exact_mod_cast hQ0
  have htail : pr (1 / 2) (fun x => ¬ Good (βf x)) ≤ 8 / Q.card := by
    refine (pr_mono hp hp1 fun x hx => ?_).trans (hcheb.trans (le_of_eq ?_))
    · refine ⟨trivial, ?_⟩
      have e : (Q.filter fun u => βf x u = β0) = Q.filter fun u => x (b u) = β0 := by
        refine filter_congr fun u hu => ?_
        simp only [hβf, hu, ite_true]
      simp only [hGood, e, not_le] at hx
      have h4 : 4 * (Q.filter fun u => x (b u) = β0).card + 4 < Q.card := by omega
      have h4r : 4 * ((Q.filter fun u => x (b u) = β0).card : ℝ) + 4 < Q.card := by
        exact_mod_cast h4
      have key : ∀ c : ℝ, 4 * c + 4 < Q.card → (Q.card : ℝ) / 4 ≤ |c - Q.card * (1 / 2)| := by
        intro c hc
        rw [abs_of_nonpos (by linarith)]
        linarith
      refine key _ ?_
      convert h4r
    · rw [pr_true]; field_simp; ring
  -- together
  have hsplit : ∀ x, s230_pcnt Q a b g x = j →
      (Good (βf x) ∧ F (βf x) x) ∨ ¬ Good (βf x) := by
    intro x hx
    by_cases hG : Good (βf x)
    · refine Or.inl ⟨hG, ?_⟩
      simp only [hF]
      rw [← hx]
      unfold s230_pcnt
      congr 1
      refine filter_congr fun u hu => ?_
      simp only [hβf, hu, ite_true]
    · exact Or.inr hG
  calc pr (1 / 2) (fun x => s230_pcnt Q a b g x = j)
      ≤ pr (1 / 2) (fun x => (Good (βf x) ∧ F (βf x) x) ∨ ¬ Good (βf x)) :=
        pr_mono hp hp1 hsplit
    _ ≤ pr (1 / 2) (fun x => Good (βf x) ∧ F (βf x) x) + pr (1 / 2) (fun x => ¬ Good (βf x)) :=
        pr_or_le hp hp1 _ _
    _ ≤ 1 / w + 8 / Q.card := add_le_add h1 htail

end ac

end Modal.S230
