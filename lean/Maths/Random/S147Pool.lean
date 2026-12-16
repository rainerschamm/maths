import Maths.Random.S073Rows

/-!
# S147, part 1: the pool and the failure event

Monograph chapter 8, `thm:cut-off-reached-by-anchor` (statement file
`147-cut-off-cluster-reached-by-the-anchor.md`), at `p = 1/2`.

For a configuration `ω = (S, D, v)` of Theorem 73 (`Maths/Random/S073Rows.lean`; `R = S ∪ D`,
the book's `T⁺`) the **pool** is
`B_ω = {a ∉ R : S sends no arrow to a, and a → v is present iff β}` (`s147B`), `β` the arrow
`b → y` of the frame. The **failure event** `s147Fail` replaces `s073Fail`:

* (F1) some point sends no arrow into `D \ {v}` (the book's (h4));
* (F2), (F3) some point sends no arrow to a point `a ∉ R` that receives an arrow from `S`
  and misses (F2) or sees (F3) `v` (the clusters of `a` and of the central point; this
  replaces the book's `E_*^{10}`);
* (F4) some point outside `S` sends no arrow into the pool (the book's (g2), (g3)).

It reads only arrows that `Q_ω` does not read (`s147_dep_Fail`), so it is independent of `Q_ω`,
and (`s147_pr_Fail_le`), with `N = n - |R|`, `q = 2^{-(k+1)}`, any `0 < z ≤ 1` and any `m`,
`Pr(Fail) ≤ n 2^{-(|D|-1)} + 2 n (7/8)^N + z^{-m} (1 - q + q z)^N + n 2^{-m}`.
The term `z^{-m} (1 - q(1-z))^N` bounds `Pr(|B_ω| < m)` (a lower-tail Chernoff bound,
`s147_tail`), and `n 2^{-m}` the probability that `|B_ω| ≥ m` and some point misses the pool
(`s147_miss`).
-/

namespace Modal.Random

open Finset

/-! ## A generic pool of independent units -/

section Generic

variable {n : ℕ}

/-- Splitting a product over `O` by a subset. -/
lemma s147_prod_split (O B' : Finset (Fin n)) (hB' : B' ⊆ O) (f g : Fin n → ℝ) :
    ∏ a ∈ O, (if a ∈ B' then f a else g a) = (∏ a ∈ B', f a) * ∏ a ∈ O \ B', g a := by
  classical
  rw [prod_ite, filter_mem_eq_inter, inter_eq_right.2 hB', filter_notMem_eq_sdiff]

/-- `∑_{B' ⊆ O} ∏_{a ∈ O} [a ∈ B' ? f a : g a] = ∏_{a ∈ O} (f a + g a)`. -/
lemma s147_sum_prod (O : Finset (Fin n)) (f g : Fin n → ℝ) :
    ∑ B' ∈ O.powerset, ∏ a ∈ O, (if a ∈ B' then f a else g a) = ∏ a ∈ O, (f a + g a) := by
  classical
  rw [prod_add]
  refine sum_congr rfl fun B' hB' => s147_prod_split O B' (mem_powerset.1 hB') f g

variable (O : Finset (Fin n)) (E : Fin n → (Fin n × Fin n → Bool) → Prop)
  (K : Fin n → Set (Fin n × Fin n))

open Classical in
/-- The pool: the units of `O` whose event holds. -/
noncomputable def s147pool (x : Fin n × Fin n → Bool) : Finset (Fin n) := O.filter fun a => E a x

variable {O E K}

open Classical in
lemma s147_pr_eqset (hE : ∀ a ∈ O, DependsOn (E a) (K a))
    (hK : ∀ a ∈ O, ∀ a' ∈ O, a ≠ a' → Disjoint (K a) (K a')) {q : ℝ}
    (hq : ∀ a ∈ O, pr (1 / 2 : ℝ) (E a) = q) (B' : Finset (Fin n)) :
    pr (1 / 2 : ℝ) (fun x => ∀ a ∈ O, (E a x ↔ a ∈ B')) =
      ∏ a ∈ O, (if a ∈ B' then q else 1 - q) := by
  rw [pr_forall_finset O (fun a x => E a x ↔ a ∈ B') K (fun a ha x y h => by
    beta_reduce; rw [hE a ha x y h]) hK]
  refine prod_congr rfl fun a ha => ?_
  by_cases h : a ∈ B'
  · simp only [h, iff_true, ↓reduceIte]; exact hq a ha
  · simp only [h, iff_false, ↓reduceIte]
    have := pr_add_not (p := (1 / 2 : ℝ)) (E a)
    rw [hq a ha] at this
    linarith

open Classical in
/-- **The lower tail of the pool size**: `Pr(|B| < m) ≤ z^{-m} (1 - q + q z)^{|O|}`. -/
theorem s147_tail (hE : ∀ a ∈ O, DependsOn (E a) (K a))
    (hK : ∀ a ∈ O, ∀ a' ∈ O, a ≠ a' → Disjoint (K a) (K a')) {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (hq : ∀ a ∈ O, pr (1 / 2 : ℝ) (E a) = q) {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1)
    (m : ℕ) :
    pr (1 / 2 : ℝ) (fun x => (s147pool O E x).card < m) ≤
      (z ^ m)⁻¹ * (1 - q + q * z) ^ O.card := by
  have hsub : ∀ x, (s147pool O E x).card < m → ∃ B' ∈ O.powerset,
      (∀ a ∈ O, (E a x ↔ a ∈ B')) ∧ B'.card < m := fun x h =>
    ⟨s147pool O E x, mem_powerset.2 (filter_subset _ _), fun a ha => by
      simp [s147pool, ha], h⟩
  refine (pr_mono (by norm_num) (by norm_num) hsub).trans
    ((pr_exists_le (by norm_num) (by norm_num) _ _).trans ?_)
  have hterm : ∀ B' ∈ O.powerset, pr (1 / 2 : ℝ) (fun x => (∀ a ∈ O, (E a x ↔ a ∈ B')) ∧
      B'.card < m) ≤ (z ^ m)⁻¹ * ∏ a ∈ O, (if a ∈ B' then q * z else 1 - q) := by
    intro B' hB'
    have hB'O := mem_powerset.1 hB'
    have hzm : 0 < z ^ m := pow_pos hz0 m
    have hprod : ∏ a ∈ O, (if a ∈ B' then q * z else 1 - q) =
        z ^ B'.card * ∏ a ∈ O, (if a ∈ B' then q else 1 - q) := by
      rw [s147_prod_split O B' hB'O, s147_prod_split O B' hB'O, prod_mul_distrib]
      simp only [prod_const]
      ring
    by_cases hc : B'.card < m
    · simp only [hc, and_true]
      rw [s147_pr_eqset hE hK (fun a ha => hq a ha), hprod]
      have hnn : 0 ≤ ∏ a ∈ O, (if a ∈ B' then q else 1 - q) :=
        prod_nonneg fun a _ => by split_ifs <;> linarith
      have hzz : z ^ m ≤ z ^ B'.card := pow_le_pow_of_le_one hz0.le hz1 hc.le
      rw [← mul_assoc]
      refine le_mul_of_one_le_left hnn ?_
      rw [inv_mul_eq_div, le_div_iff₀ hzm, one_mul]
      exact hzz
    · have : pr (1 / 2 : ℝ) (fun x => (∀ a ∈ O, (E a x ↔ a ∈ B')) ∧ B'.card < m) = 0 :=
        (pr_congr fun x => iff_false_intro fun h => hc h.2).trans pr_false
      rw [this]
      have : 0 ≤ ∏ a ∈ O, (if a ∈ B' then q * z else 1 - q) :=
        prod_nonneg fun a _ => by split_ifs <;> nlinarith
      positivity
  refine (sum_le_sum hterm).trans (le_of_eq ?_)
  rw [← mul_sum, s147_sum_prod]
  congr 1
  rw [prod_const]
  ring_nf

open Classical in
/-- **A point misses a large pool**: if the coordinates `c a` are distinct and outside every
`K a'`, `Pr(|B| ≥ m ∧ x(c a) = false for all a ∈ B) ≤ 2^{-m}`. -/
theorem s147_miss (hE : ∀ a ∈ O, DependsOn (E a) (K a))
    (hK : ∀ a ∈ O, ∀ a' ∈ O, a ≠ a' → Disjoint (K a) (K a')) {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (hq : ∀ a ∈ O, pr (1 / 2 : ℝ) (E a) = q) (c : Fin n → Fin n × Fin n)
    (hc : Set.InjOn c O) (hcK : ∀ a ∈ O, ∀ a' ∈ O, c a ∉ K a') (m : ℕ) :
    pr (1 / 2 : ℝ) (fun x => m ≤ (s147pool O E x).card ∧
      ∀ a ∈ s147pool O E x, x (c a) = false) ≤ (1 / 2 : ℝ) ^ m := by
  have hsub : ∀ x, (m ≤ (s147pool O E x).card ∧ ∀ a ∈ s147pool O E x, x (c a) = false) →
      ∃ B' ∈ O.powerset, (∀ a ∈ O, (E a x ↔ a ∈ B')) ∧ m ≤ B'.card ∧
        ∀ a ∈ B', x (c a) = false := fun x h =>
    ⟨s147pool O E x, mem_powerset.2 (filter_subset _ _), fun a ha => by
      simp [s147pool, ha], h.1, h.2⟩
  refine (pr_mono (by norm_num) (by norm_num) hsub).trans
    ((pr_exists_le (by norm_num) (by norm_num) _ _).trans ?_)
  have hterm : ∀ B' ∈ O.powerset, pr (1 / 2 : ℝ) (fun x => (∀ a ∈ O, (E a x ↔ a ∈ B')) ∧
      m ≤ B'.card ∧ ∀ a ∈ B', x (c a) = false) ≤
      (1 / 2 : ℝ) ^ m * ∏ a ∈ O, (if a ∈ B' then q else 1 - q) := by
    intro B' hB'
    have hB'O := mem_powerset.1 hB'
    have hnn : 0 ≤ ∏ a ∈ O, (if a ∈ B' then q else 1 - q) :=
      prod_nonneg fun a _ => by split_ifs <;> linarith
    by_cases hm : m ≤ B'.card
    · simp only [hm, true_and]
      have hdep1 : DependsOn (fun x => ∀ a ∈ O, (E a x ↔ a ∈ B')) (⋃ a ∈ O, K a) :=
        DependsOn.forall_finset O _ K fun a ha x y h => by rw [hE a ha x y h]
      have hdep2 : DependsOn (fun x : Fin n × Fin n → Bool => ∀ a ∈ B', x (c a) = false)
          (B'.image c : Set (Fin n × Fin n)) := fun x y h =>
        forall₂_congr fun a ha => by rw [h (c a) (by simp; exact ⟨a, ha, rfl⟩)]
      have hdisj : Disjoint (⋃ a ∈ O, K a) (B'.image c : Set (Fin n × Fin n)) := by
        refine Set.disjoint_left.2 fun i hi hi' => ?_
        simp only [Set.mem_iUnion] at hi
        obtain ⟨a', ha', hi⟩ := hi
        simp only [coe_image, Set.mem_image, mem_coe] at hi'
        obtain ⟨a, ha, rfl⟩ := hi'
        exact hcK a (hB'O ha) a' ha' hi
      rw [pr_and hdep1 hdep2 hdisj, s147_pr_eqset hE hK (fun a ha => hq a ha)]
      have e : pr (1 / 2 : ℝ) (fun x : Fin n × Fin n → Bool => ∀ a ∈ B', x (c a) = false) =
          (1 / 2 : ℝ) ^ B'.card := by
        have := pr_allFalse (p := (1 / 2 : ℝ)) (B'.image c)
        rw [card_image_of_injOn (hc.mono (by simpa using hB'O))] at this
        rw [show (1 / 2 : ℝ) ^ B'.card = (1 - 1 / 2) ^ B'.card by norm_num, ← this]
        refine pr_congr fun x => ⟨fun h i hi => ?_, fun h a ha => h _ (mem_image_of_mem c ha)⟩
        obtain ⟨a, ha, rfl⟩ := mem_image.1 hi
        exact h a ha
      have hp : (1 / 2 : ℝ) ^ B'.card ≤ (1 / 2) ^ m :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
      rw [e, mul_comm]
      exact mul_le_mul_of_nonneg_right hp hnn
    · have : pr (1 / 2 : ℝ) (fun x => (∀ a ∈ O, (E a x ↔ a ∈ B')) ∧ m ≤ B'.card ∧
          ∀ a ∈ B', x (c a) = false) = 0 :=
        (pr_congr fun x => iff_false_intro fun h => hm h.2.1).trans pr_false
      rw [this]; positivity
  refine (sum_le_sum hterm).trans (le_of_eq ?_)
  rw [← mul_sum, s147_sum_prod]
  simp

end Generic

/-! ## The pool and the failure event of a configuration -/

section Fail

variable {n : ℕ}

/-- The unit event of `a`: no arrow from `S` to `a`, and `a → v` has the value `β`. -/
def s147E (β : Bool) (S : Finset (Fin n)) (v a : Fin n) (x : Fin n × Fin n → Bool) : Prop :=
  (∀ s ∈ S, x (s, a) = false) ∧ x (a, v) = β

/-- Its coordinates. -/
def s147K (S : Finset (Fin n)) (v a : Fin n) : Set (Fin n × Fin n) :=
  {i | (i.1 ∈ S ∧ i.2 = a) ∨ i = (a, v)}

/-- The pool `B_ω`. -/
noncomputable def s147B (β : Bool) (S D : Finset (Fin n)) (v : Fin n)
    (x : Fin n × Fin n → Bool) : Finset (Fin n) :=
  s147pool (S ∪ D)ᶜ (s147E β S v) x

/-- The failure event. -/
def s147Fail (β : Bool) (S D : Finset (Fin n)) (v : Fin n) (x : Fin n × Fin n → Bool) : Prop :=
  (∃ w, ∀ a ∈ D.erase v, x (w, a) = false) ∨
    (∃ w, ∀ a ∈ (S ∪ D)ᶜ, ¬ (x (w, a) = true ∧ x (a, v) = false ∧ ∃ s ∈ S, x (s, a) = true)) ∨
    (∃ w, ∀ a ∈ (S ∪ D)ᶜ, ¬ (x (w, a) = true ∧ x (a, v) = true ∧ ∃ s ∈ S, x (s, a) = true)) ∨
    (∃ w, w ∉ S ∧ ∀ a ∈ s147B β S D v x, x (w, a) = false)

variable {β : Bool} {S D : Finset (Fin n)} {v : Fin n}

lemma s147_mem_B {x : Fin n × Fin n → Bool} {a : Fin n} :
    a ∈ s147B β S D v x ↔ a ∉ S ∪ D ∧ (∀ s ∈ S, x (s, a) = false) ∧ x (a, v) = β := by
  simp [s147B, s147pool, s147E]

lemma s147_dep_E (a : Fin n) : DependsOn (s147E β S v a) (s147K S v a) := fun x y h => by
  unfold s147E
  refine and_congr (forall₂_congr fun s hs => by rw [h (s, a) (Or.inl ⟨hs, rfl⟩)]) ?_
  rw [h (a, v) (Or.inr rfl)]

lemma s147_K_disj :
    ∀ a ∈ (S ∪ D)ᶜ, ∀ a' ∈ (S ∪ D)ᶜ, a ≠ a' → Disjoint (s147K S v a) (s147K S v a') := by
  intro a ha a' ha' hne
  rw [mem_compl, mem_union, not_or] at ha ha'
  refine Set.disjoint_left.2 fun i hi hi' => ?_
  simp only [s147K, Set.mem_ofPred_eq] at hi hi'
  rcases hi with ⟨h1, h2⟩ | h1 <;> rcases hi' with ⟨h1', h2'⟩ | h1'
  · exact hne (h2.symm.trans h2')
  · rw [h1'] at h2 h1; exact ha'.1 h1
  · rw [h1] at h2' h1'; exact ha.1 h1'
  · exact hne (congrArg Prod.fst (h1.symm.trans h1'))

lemma s147_pr_E {k : ℕ} (hS : S.card = k) {a : Fin n} (hav : a ≠ v) :
    pr (1 / 2 : ℝ) (s147E β S v a) = (1 / 2 : ℝ) ^ (k + 1) := by
  classical
  have hdep1 : DependsOn (fun x : Fin n × Fin n → Bool => ∀ s ∈ S, x (s, a) = false)
      {i | i.1 ∈ S ∧ i.2 = a} := fun x y h =>
    forall₂_congr fun s hs => by rw [h (s, a) ⟨hs, rfl⟩]
  have hdep2 : DependsOn (fun x : Fin n × Fin n → Bool => x (a, v) = β) {(a, v)} :=
    fun x y h => by beta_reduce; rw [h (a, v) rfl]
  have hdisj : Disjoint {i : Fin n × Fin n | i.1 ∈ S ∧ i.2 = a} {(a, v)} := by
    rw [Set.disjoint_singleton_right]
    rintro ⟨h1, h2⟩
    exact hav h2.symm
  unfold s147E
  rw [pr_and hdep1 hdep2 hdisj]
  have e1 : pr (1 / 2 : ℝ) (fun x : Fin n × Fin n → Bool => ∀ s ∈ S, x (s, a) = false) =
      (1 / 2 : ℝ) ^ k := by
    have hinj : Function.Injective (fun s : Fin n => (s, a)) := fun s s' h => by
      simpa using congrArg Prod.fst h
    have := pr_allFalse (p := (1 / 2 : ℝ)) (S.image fun s => (s, a))
    rw [card_image_of_injective S hinj, hS] at this
    rw [show (1 / 2 : ℝ) ^ k = (1 - 1 / 2) ^ k by norm_num, ← this]
    refine pr_congr fun x => ⟨fun h i hi => ?_, fun h s hs => h _ (mem_image_of_mem _ hs)⟩
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hi
    exact h s hs
  have e2 : pr (1 / 2 : ℝ) (fun x : Fin n × Fin n → Bool => x (a, v) = β) = 1 / 2 := by
    have := s073_pr_pat (n := n) a {v} (fun _ => β)
    simp only [mem_singleton, forall_eq, card_singleton, pow_one] at this
    exact this
  rw [e1, e2, pow_succ]

/-- The failure event reads only arrows outside those of `Q_ω`. -/
lemma s147_dep_Fail (hD : Disjoint D S) (hv : v ∈ D) :
    DependsOn (s147Fail β S D v) (s073K S D v)ᶜ := fun x y h => by
  have hvS := s073_v_notMem hD hv
  have hK1 : ∀ w a, a ∉ S → a ≠ v → (w, a) ∈ (s073K S D v)ᶜ := fun w a h1 h2 => by
    simp only [s073K, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, not_and]
    exact ⟨h1, fun h => absurd h h2⟩
  have hK2 : ∀ a, a ∉ S ∪ D → (a, v) ∈ (s073K S D v)ᶜ := fun a ha => by
    simp only [s073K, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, not_and]
    exact ⟨hvS, fun _ => ha⟩
  have hR : ∀ a, a ∈ (S ∪ D)ᶜ → a ∉ S ∧ a ≠ v := fun a ha => by
    rw [mem_compl, mem_union, not_or] at ha
    exact ⟨ha.1, fun h => ha.2 (h ▸ hv)⟩
  have hB : s147B β S D v x = s147B β S D v y := by
    ext a
    rw [s147_mem_B, s147_mem_B]
    refine and_congr_right fun ha => ?_
    have ha' := hR a (mem_compl.2 ha)
    refine and_congr (forall₂_congr fun s hs => by rw [h _ (hK1 s a ha'.1 ha'.2)]) ?_
    rw [h _ (hK2 a ha)]
  have hS' : ∀ a, a ∈ (S ∪ D)ᶜ → ((∃ s ∈ S, x (s, a) = true) ↔ ∃ s ∈ S, y (s, a) = true) :=
    fun a ha => exists_congr fun s => and_congr_right fun hs => by
      rw [h _ (hK1 s a (hR a ha).1 (hR a ha).2)]
  unfold s147Fail
  rw [hB]
  refine or_congr (exists_congr fun w => forall₂_congr fun a ha => ?_)
    (or_congr (exists_congr fun w => forall₂_congr fun a ha => ?_)
      (or_congr (exists_congr fun w => forall₂_congr fun a ha => ?_)
        (exists_congr fun w => and_congr_right fun _ => forall₂_congr fun a ha => ?_)))
  · have ha' := mem_erase.1 ha
    rw [h _ (hK1 w a (fun h' => disjoint_left.1 hD ha'.2 h') ha'.1)]
  · rw [h _ (hK1 w a (hR a ha).1 (hR a ha).2), h _ (hK2 a (mem_compl.1 ha)), hS' a ha]
  · rw [h _ (hK1 w a (hR a ha).1 (hR a ha).2), h _ (hK2 a (mem_compl.1 ha)), hS' a ha]
  · have ha' := (s147_mem_B.1 ha).1
    rw [h _ (hK1 w a (hR a (mem_compl.2 ha')).1 (hR a (mem_compl.2 ha')).2)]

/-- (F2), (F3) for one point: `(7/8)^N`. -/
lemma s147_pr_F2 (hv : v ∈ D) {s0 : Fin n} (hs0 : s0 ∈ S) (w : Fin n)
    (γ : Bool) :
    pr (1 / 2 : ℝ) (fun x => ∀ a ∈ (S ∪ D)ᶜ,
      ¬ (x (w, a) = true ∧ x (a, v) = γ ∧ ∃ s ∈ S, x (s, a) = true)) ≤
      (7 / 8 : ℝ) ^ ((S ∪ D)ᶜ.card) := by
  classical
  have hR : ∀ a, a ∈ (S ∪ D)ᶜ → a ∉ S ∧ a ≠ v := fun a ha => by
    rw [mem_compl, mem_union, not_or] at ha
    exact ⟨ha.1, fun h => ha.2 (h ▸ hv)⟩
  set K' : Fin n → Set (Fin n × Fin n) := fun a => {i | (i.2 = a ∧ (i.1 = w ∨ i.1 ∈ S)) ∨
    i = (a, v)} with hK'
  have hdep : ∀ a ∈ (S ∪ D)ᶜ, DependsOn (fun x : Fin n × Fin n → Bool =>
      ¬ (x (w, a) = true ∧ x (a, v) = γ ∧ ∃ s ∈ S, x (s, a) = true)) (K' a) :=
    fun a _ x y h => by
      beta_reduce
      rw [h (w, a) (Or.inl ⟨rfl, Or.inl rfl⟩), h (a, v) (Or.inr rfl)]
      exact not_congr (and_congr_right fun _ => and_congr_right fun _ => exists_congr fun s =>
        and_congr_right fun hs => by rw [h (s, a) (Or.inl ⟨rfl, Or.inr hs⟩)])
  have hdisj : ∀ a ∈ (S ∪ D)ᶜ, ∀ a' ∈ (S ∪ D)ᶜ, a ≠ a' → Disjoint (K' a) (K' a') := by
    intro a ha a' ha' hne
    have h1 := hR a ha
    have h2 := hR a' ha'
    refine Set.disjoint_left.2 fun i hi hi' => ?_
    simp only [hK', Set.mem_ofPred_eq] at hi hi'
    rcases hi with ⟨hi2, -⟩ | rfl <;> rcases hi' with ⟨hi2', -⟩ | he
    · exact hne (hi2.symm.trans hi2')
    · rw [he] at hi2; exact h1.2 hi2.symm
    · exact h2.2 hi2'.symm
    · exact hne (congrArg Prod.fst he)
  rw [pr_forall_finset _ _ K' hdep hdisj, ← prod_const]
  refine Finset.prod_le_prod₀ (fun a _ => pr_nonneg (by norm_num) (by norm_num) _) (fun a ha => ?_)
  have hav := (hR a ha).2
  have haS := (hR a ha).1
  set K3 : Finset (Fin n × Fin n) := {(w, a), (s0, a), (a, v)} with hK3
  set c3 : Fin n × Fin n → Bool := fun i => if i = (a, v) then γ else true with hc3
  have hsub : ∀ x : Fin n × Fin n → Bool, (∀ i ∈ K3, x i = c3 i) →
      (x (w, a) = true ∧ x (a, v) = γ ∧ ∃ s ∈ S, x (s, a) = true) := by
    intro x hx
    have e1 : (w, a) ≠ (a, v) := fun e => hav (congrArg Prod.snd e)
    have e2 : (s0, a) ≠ (a, v) := fun e => hav (congrArg Prod.snd e)
    refine ⟨?_, ?_, s0, hs0, ?_⟩
    · have := hx (w, a) (by simp [hK3]); simpa [hc3, e1] using this
    · have := hx (a, v) (by simp [hK3]); simpa [hc3] using this
    · have := hx (s0, a) (by simp [hK3]); simpa [hc3, e2] using this
  have hG : (1 / 8 : ℝ) ≤ pr (1 / 2 : ℝ) (fun x =>
      x (w, a) = true ∧ x (a, v) = γ ∧ ∃ s ∈ S, x (s, a) = true) := by
    refine le_trans ?_ (pr_mono (by norm_num) (by norm_num) hsub)
    rw [pr_allEq, prod_congr rfl fun i _ => s073_af_half (c3 i), prod_const]
    have hc : K3.card ≤ 3 := by
      rw [hK3]
      refine (card_insert_le _ _).trans ?_
      have := card_insert_le (s0, a) ({(a, v)} : Finset (Fin n × Fin n))
      simp only [card_singleton] at this
      omega
    calc (1 / 8 : ℝ) = (1 / 2) ^ 3 := by norm_num
      _ ≤ (1 / 2) ^ K3.card := pow_le_pow_of_le_one (by norm_num) (by norm_num) hc
  have := pr_add_not (p := (1 / 2 : ℝ)) (fun x : Fin n × Fin n → Bool =>
      x (w, a) = true ∧ x (a, v) = γ ∧ ∃ s ∈ S, x (s, a) = true)
  linarith

/-- **The probability of the failure event.** -/
theorem s147_pr_Fail_le {k : ℕ} (hS : S.card = k) (hv : v ∈ D)
    (hSne : S.Nonempty) {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) (m : ℕ) :
    pr (1 / 2 : ℝ) (s147Fail β S D v) ≤
      n * (1 / 2 : ℝ) ^ (D.card - 1) + 2 * (n * (7 / 8 : ℝ) ^ ((S ∪ D)ᶜ.card)) +
        ((z ^ m)⁻¹ * (1 - (1 / 2 : ℝ) ^ (k + 1) + (1 / 2 : ℝ) ^ (k + 1) * z) ^ ((S ∪ D)ᶜ.card) +
          n * (1 / 2 : ℝ) ^ m) := by
  classical
  obtain ⟨s0, hs0⟩ := hSne
  have hR : ∀ a, a ∈ (S ∪ D)ᶜ → a ∉ S ∧ a ≠ v := fun a ha => by
    rw [mem_compl, mem_union, not_or] at ha
    exact ⟨ha.1, fun h => ha.2 (h ▸ hv)⟩
  set O := (S ∪ D)ᶜ with hO
  set q : ℝ := (1 / 2 : ℝ) ^ (k + 1) with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hE : ∀ a ∈ O, DependsOn (s147E β S v a) (s147K S v a) := fun a _ => s147_dep_E a
  have hK := s147_K_disj (S := S) (D := D) (v := v)
  have hqE : ∀ a ∈ O, pr (1 / 2 : ℝ) (s147E β S v a) = q := fun a ha =>
    s147_pr_E hS (hR a ha).2
  -- the four parts
  have hF1 : pr (1 / 2 : ℝ) (fun (x : Fin n × Fin n → Bool) =>
      ∃ w, ∀ a ∈ D.erase v, x (w, a) = false) ≤
      n * (1 / 2 : ℝ) ^ (D.card - 1) := by
    have h := pr_exists_le (ι := Fin n × Fin n) (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      (univ : Finset (Fin n)) (fun w x => ∀ a ∈ D.erase v, x (w, a) = false)
    simp only [mem_univ, true_and] at h
    refine h.trans (le_of_eq ?_)
    rw [sum_congr rfl fun w _ => s073_pr_pat w (D.erase v) (fun _ => false), sum_const,
      card_univ, Fintype.card_fin, card_erase_of_mem hv, nsmul_eq_mul]
  have hF2 : ∀ γ : Bool, pr (1 / 2 : ℝ) (fun (x : Fin n × Fin n → Bool) => ∃ w, ∀ a ∈ O,
      ¬ (x (w, a) = true ∧ x (a, v) = γ ∧ ∃ s ∈ S, x (s, a) = true)) ≤
      n * (7 / 8 : ℝ) ^ O.card := by
    intro γ
    have h := pr_exists_le (ι := Fin n × Fin n) (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      (univ : Finset (Fin n)) (fun w x => ∀ a ∈ O,
        ¬ (x (w, a) = true ∧ x (a, v) = γ ∧ ∃ s ∈ S, x (s, a) = true))
    simp only [mem_univ, true_and] at h
    refine h.trans ((sum_le_sum fun w _ => s147_pr_F2 hv hs0 w γ).trans (le_of_eq ?_))
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hF4 : pr (1 / 2 : ℝ) (fun (x : Fin n × Fin n → Bool) =>
      ∃ w, w ∉ S ∧ ∀ a ∈ s147B β S D v x, x (w, a) = false) ≤
      (z ^ m)⁻¹ * (1 - q + q * z) ^ O.card + n * (1 / 2 : ℝ) ^ m := by
    have hsub : ∀ x : Fin n × Fin n → Bool,
        (∃ w, w ∉ S ∧ ∀ a ∈ s147B β S D v x, x (w, a) = false) →
        (s147pool O (s147E β S v) x).card < m ∨ ∃ w ∈ (univ : Finset (Fin n)), w ∉ S ∧
          (m ≤ (s147pool O (s147E β S v) x).card ∧
            ∀ a ∈ s147pool O (s147E β S v) x, x (w, a) = false) := by
      intro x ⟨w, hwS, hw⟩
      by_cases hm : (s147pool O (s147E β S v) x).card < m
      · exact Or.inl hm
      · exact Or.inr ⟨w, mem_univ _, hwS, Nat.le_of_not_lt hm, hw⟩
    refine (pr_mono (by norm_num) (by norm_num) hsub).trans
      ((pr_or_le (by norm_num) (by norm_num) _ _).trans (add_le_add ?_ ?_))
    · exact s147_tail hE hK hq0 hq1 hqE hz0 hz1 m
    · refine (pr_exists_le (by norm_num) (by norm_num) _ _).trans ?_
      have hw : ∀ w ∈ (univ : Finset (Fin n)), pr (1 / 2 : ℝ) (fun (x : Fin n × Fin n → Bool) =>
          w ∉ S ∧
          (m ≤ (s147pool O (s147E β S v) x).card ∧
            ∀ a ∈ s147pool O (s147E β S v) x, x (w, a) = false)) ≤ (1 / 2 : ℝ) ^ m := by
        intro w _
        by_cases hwS : w ∈ S
        · have : pr (1 / 2 : ℝ) (fun (x : Fin n × Fin n → Bool) => w ∉ S ∧
              (m ≤ (s147pool O (s147E β S v) x).card ∧
                ∀ a ∈ s147pool O (s147E β S v) x, x (w, a) = false)) = 0 :=
            (pr_congr fun x => iff_false_intro fun h => h.1 hwS).trans pr_false
          rw [this]; positivity
        · refine (pr_mono (by norm_num) (by norm_num) fun x h => h.2).trans ?_
          refine s147_miss hE hK hq0 hq1 hqE (fun a => (w, a)) (fun a _ a' _ h => by
            simpa using h) (fun a ha a' ha' hi => ?_) m
          simp only [s147K, Set.mem_ofPred_eq, Prod.ext_iff] at hi
          rcases hi with ⟨h1, -⟩ | ⟨-, h2⟩
          · exact hwS h1
          · exact (hR a ha).2 h2
      refine (sum_le_sum hw).trans (le_of_eq ?_)
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold s147Fail
  have o1 := pr_or_le (ι := Fin n × Fin n) (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    (fun (x : Fin n × Fin n → Bool) => ∃ w, ∀ a ∈ D.erase v, x (w, a) = false)
    (fun (x : Fin n × Fin n → Bool) =>
        (∃ w, ∀ a ∈ O, ¬ (x (w, a) = true ∧ x (a, v) = false ∧ ∃ s ∈ S, x (s, a) = true)) ∨
      (∃ w, ∀ a ∈ O, ¬ (x (w, a) = true ∧ x (a, v) = true ∧ ∃ s ∈ S, x (s, a) = true)) ∨
      (∃ w, w ∉ S ∧ ∀ a ∈ s147B β S D v x, x (w, a) = false))
  have o2 := pr_or_le (ι := Fin n × Fin n) (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    (fun (x : Fin n × Fin n → Bool) =>
        ∃ w, ∀ a ∈ O, ¬ (x (w, a) = true ∧ x (a, v) = false ∧ ∃ s ∈ S, x (s, a) = true))
    (fun (x : Fin n × Fin n → Bool) =>
        (∃ w, ∀ a ∈ O, ¬ (x (w, a) = true ∧ x (a, v) = true ∧ ∃ s ∈ S, x (s, a) = true)) ∨
      (∃ w, w ∉ S ∧ ∀ a ∈ s147B β S D v x, x (w, a) = false))
  have o3 := pr_or_le (ι := Fin n × Fin n) (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    (fun (x : Fin n × Fin n → Bool) =>
        ∃ w, ∀ a ∈ O, ¬ (x (w, a) = true ∧ x (a, v) = true ∧ ∃ s ∈ S, x (s, a) = true))
    (fun (x : Fin n × Fin n → Bool) => ∃ w, w ∉ S ∧ ∀ a ∈ s147B β S D v x, x (w, a) = false)
  have h2f := hF2 false
  have h2t := hF2 true
  linarith

/-- **The failure event is independent of `Q_ω`.** -/
theorem s147_pr_Q_fail {b ℓ : Bool} (hD : Disjoint D S) (hv : v ∈ D) :
    pr (1 / 2 : ℝ) (fun x => s073Q b ℓ S D v x ∧ s147Fail β S D v x) =
      pr (1 / 2 : ℝ) (s073Q b ℓ S D v) * pr (1 / 2 : ℝ) (s147Fail β S D v) :=
  pr_and s073_dep_Q (s147_dep_Fail hD hv) disjoint_compl_right

end Fail

end Modal.Random
