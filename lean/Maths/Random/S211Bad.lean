import Maths.Random.S211Event

/-!
# S211: the conditions `G` given `D` (the last part of the book's proof)

`pr_bad_le`: for a triple `(S, x₀, r)` (`x₀, r ∉ S`, `x₀ ≠ r`), `|S| = k`, `N = n - k - 1`,
`π = 2^{-k-1}/β`, `μ = (n - k - 2) π` (the mean of `|U' \ {r}|` given `D`), a natural `m < μ` and a
natural `M ≥ 2μ - m`:

  `P(D ∧ ¬G) ≤ P(D) (μ/(μ-m)² + n 2^{-m} + n 2^{-(N-M)} + k 2^{-N} + (1/(2β))^N + π)`.

The six terms: `|U' \ {r}|` deviates from `μ` by at least `μ - m` (Chebyshev restricted to `D`,
`s207_cheb`, with the exact factorial moments `P(D ∧ X ⊆ U') = P(D) π^{|X|}`, `pr_Dev_inU2`);
(g1) fails at a point outside `S ∪ {x₀}` while `|U'| > m`; (g2) fails at a point outside
`S ∪ {x₀}` while `|U' \ {r}| ≤ M` (both: "fair coins given `U'`", the conditioning lemma
`s055_pr_condition_mul` on the arrows that touch `S` or leave `x₀`); (g2) fails at a point of `S`
(it has no arrow out of `S ∪ {r}`); (g2) fails at `x₀` (no arrow from `x₀` out of `S ∪ {r}`);
(g3) fails. The book's Chernoff bounds for `|U'|` are replaced by Chebyshev, and its bound for
`|T'| ≥ n/2` by the upper deviation of `|U'|`.
-/

namespace Modal.S211

open Modal.Random Modal.S236 Modal.S209 Modal.S207 Finset

variable {n : ℕ} {S : Finset (Fin n)} {x0 r : Fin n}

lemma dep_cond0 (v : Fin n) :
    Modal.Random.DependsOn (S207.cond S x0 v) ↑({(x0, v)} ∪ {v} ×ˢ S : Finset _) := by
  intro x y h
  have h1 : x (x0, v) = y (x0, v) := h _ (by simp)
  have h2 : ∀ s ∈ S, x (v, s) = y (v, s) := fun s hs => h _ (by simp [hs])
  simp only [S207.cond, h1]
  exact not_congr (and_congr_right fun _ => forall₂_congr fun s hs => by rw [h2 s hs])

/-- `π = 2^{-k-1}/β`. -/
noncomputable def piB (k : ℕ) : ℝ := (1 / 2) ^ (k + 1) / beta k

/-! ## The factorial moments of `|U' \ {r}|` -/

lemma pr_Dev_eq (hx0 : x0 ∉ S) (hr : r ∉ S) :
    pr (1 / 2) (Dev S x0 r) = pr (1 / 2) (Core S x0 r) * beta S.card ^ (insert r S)ᶜ.card := by
  rw [pr_Dev hx0 hr, pr_Core hx0 hr]

lemma pr_Dev_inU2 (hx0 : x0 ∉ S) (hr : r ∉ S) (X : Finset (Fin n)) (hX : X ⊆ (insert r S)ᶜ) :
    pr (1 / 2) (fun x => Dev S x0 r x ∧ ∀ v ∈ X, inU2 S x0 v x) =
      pr (1 / 2) (Dev S x0 r) * piB S.card ^ X.card := by
  classical
  have hcong : ∀ x, (Dev S x0 r x ∧ ∀ v ∈ X, inU2 S x0 v x) ↔
      (Core S x0 r x ∧ ∀ v ∈ (insert r S)ᶜ,
        (fun v x => if v ∈ X then inU2 S x0 v x else S207.cond S x0 v x) v x) := by
    intro x
    simp only [Dev, Core]
    constructor
    · rintro ⟨⟨hA, hR, hX', hB⟩, hU⟩
      refine ⟨⟨hA, hR, hX'⟩, fun v hv => ?_⟩
      split_ifs with h
      · exact hU v h
      · exact hB v hv
    · rintro ⟨⟨hA, hR, hX'⟩, h⟩
      refine ⟨⟨hA, hR, hX', fun v hv => ?_⟩, fun v hv => ?_⟩
      · have := h v hv
        split_ifs at this with h'
        · exact cond_of_notArrow this.2
        · exact this
      · have := h v (hX hv)
        simp only [hv, ↓reduceIte] at this
        exact this
  rw [pr_congr hcong, pr_prod hx0 hr _ (fun v _ => by
    by_cases h : v ∈ X
    · simp only [h, ↓reduceIte]; exact dep_inU2 v
    · simp only [h, ↓reduceIte]; exact dep_cond' v), pr_Dev_eq hx0 hr]
  rw [← Finset.prod_filter_mul_prod_filter_not (insert r S)ᶜ (fun v => v ∈ X)]
  have h1 : (insert r S)ᶜ.filter (fun v => v ∈ X) = X := by
    ext v; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hX h, h⟩⟩
  have h2 : ((insert r S)ᶜ.filter (fun v => v ∉ X)).card = (insert r S)ᶜ.card - X.card := by
    rw [Finset.filter_not, Finset.card_sdiff, h1, Finset.inter_eq_left.2 hX]
  have e1 : ∏ v ∈ (insert r S)ᶜ.filter (fun v => v ∈ X),
      pr (1 / 2) (fun x => if v ∈ X then inU2 S x0 v x else S207.cond S x0 v x) =
        ((1 / 2) ^ (S.card + 1)) ^ X.card := by
    rw [Finset.prod_congr rfl (g := fun _ => ((1 / 2 : ℝ) ^ (S.card + 1))), Finset.prod_const, h1]
    intro v hv
    simp only [(mem_filter.1 hv).2, ↓reduceIte]
    exact pr_inU2 hx0
  have e2 : ∏ v ∈ (insert r S)ᶜ.filter (fun v => v ∉ X),
      pr (1 / 2) (fun x => if v ∈ X then inU2 S x0 v x else S207.cond S x0 v x) =
        beta S.card ^ ((insert r S)ᶜ.card - X.card) := by
    rw [Finset.prod_congr rfl (g := fun _ => beta S.card), Finset.prod_const, h2]
    intro v hv
    simp only [(mem_filter.1 hv).2, ↓reduceIte]
    exact pr_cond' (fun h => mem_compl.1 (mem_filter.1 hv).1 (mem_insert_of_mem h))
  rw [e1, e2]
  have hXc : X.card ≤ (insert r S)ᶜ.card := card_le_card hX
  have hb := (beta_pos S.card).ne'
  obtain ⟨N', hN'⟩ : ∃ N', (insert r S)ᶜ.card = N' + X.card := ⟨_, (Nat.sub_add_cancel hXc).symm⟩
  rw [hN', Nat.add_sub_cancel, piB, mul_assoc]
  congr 1
  generalize (1 / 2 : ℝ) ^ (S.card + 1) = a
  rw [pow_add, div_pow]
  field_simp

lemma pr_Dev_inU2_one (hx0 : x0 ∉ S) (hr : r ∉ S) {v : Fin n} (hv : v ∈ (insert r S)ᶜ) :
    pr (1 / 2) (fun x => Dev S x0 r x ∧ inU2 S x0 v x) = piB S.card * pr (1 / 2) (Dev S x0 r) := by
  have h := pr_Dev_inU2 hx0 hr {v} (by simpa using hv)
  rw [pr_congr (B := fun x => Dev S x0 r x ∧ ∀ u ∈ ({v} : Finset _), inU2 S x0 u x)
    (fun x => by simp), h, card_singleton, pow_one, mul_comm]

lemma pr_Dev_inU2_two (hx0 : x0 ∉ S) (hr : r ∉ S) {v v' : Fin n} (hv : v ∈ (insert r S)ᶜ)
    (hv' : v' ∈ (insert r S)ᶜ) (h : v ≠ v') :
    pr (1 / 2) (fun x => Dev S x0 r x ∧ inU2 S x0 v x ∧ inU2 S x0 v' x) =
      piB S.card ^ 2 * pr (1 / 2) (Dev S x0 r) := by
  have hsub : ({v, v'} : Finset (Fin n)) ⊆ (insert r S)ᶜ := by
    intro u hu; simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption
  have h2 := pr_Dev_inU2 hx0 hr {v, v'} hsub
  rw [pr_congr (B := fun x => Dev S x0 r x ∧ ∀ u ∈ ({v, v'} : Finset _), inU2 S x0 u x)
    (fun x => by simp), h2, card_pair h, mul_comm]

/-! ## The conditioning -/

/-- The arrows that touch `S` or leave `x₀`. -/
def Kx (S : Finset (Fin n)) (x0 : Fin n) : Set (Fin n × Fin n) :=
  {i | i.1 ∈ S ∨ i.2 ∈ S ∨ i.1 = x0}

lemma dep_Dev : Modal.Random.DependsOn (Dev S x0 r) (Kx S x0) := by
  intro x y h
  simp only [Dev, Ain, Rr, S207.cond]
  refine and_congr (forall₂_congr fun u hu => forall₂_congr fun v _ => by
    rw [h (u, v) (Or.inl hu)]) (and_congr (forall₂_congr fun s hs => by
      rw [h (r, s) (Or.inr (Or.inl hs)), h (s, r) (Or.inl hs)])
    (and_congr (by rw [h (x0, r) (Or.inr (Or.inr rfl))]) (forall₂_congr fun v _ =>
      not_congr (and_congr (by rw [h (x0, v) (Or.inr (Or.inr rfl))])
        (forall₂_congr fun s hs => by rw [h (v, s) (Or.inr (Or.inl hs))])))))

lemma U2_dep {x y : St n} (h : ∀ i ∈ Kx S x0, x i = y i) : U2 S x0 r x = U2 S x0 r y := by
  ext v
  simp only [mem_U2, inU2, inU]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr (forall₂_congr fun s hs => by rw [h (s, v) (Or.inl hs)]) ?_
  rw [h (x0, v) (Or.inr (Or.inr rfl))]

lemma U2_sub (x : St n) : U2 S x0 r x ⊆ (insert x0 (insert r S))ᶜ := by
  intro v hv
  have := mem_U2.1 hv
  simp only [mem_compl, mem_insert, not_or]
  exact ⟨this.1, this.2.1, this.2.2.1⟩

lemma dep_noArrow' (Q : Finset (Fin n)) (hQ : ∀ u ∈ Q, u ∉ S) :
    Modal.Random.DependsOn (fun x : St n => ∃ v ∈ (insert x0 S)ᶜ, ∀ u ∈ Q, x (v, u) = false)
      (Kx S x0)ᶜ := by
  intro x y h
  show (∃ v ∈ (insert x0 S)ᶜ, ∀ u ∈ Q, x (v, u) = false) ↔
    (∃ v ∈ (insert x0 S)ᶜ, ∀ u ∈ Q, y (v, u) = false)
  refine exists_congr fun v => and_congr_right fun hv => forall₂_congr fun u hu => ?_
  have hv' : v ∉ S ∧ v ≠ x0 := by
    simp only [mem_compl, mem_insert, not_or] at hv; exact ⟨hv.2, hv.1⟩
  have : (v, u) ∈ (Kx S x0)ᶜ := by
    simp only [Kx, Set.mem_compl_iff, Set.mem_setOf_eq, not_or]
    exact ⟨hv'.1, hQ u hu, hv'.2⟩
  rw [h _ this]

/-- (g1) fails outside `S ∪ {x₀}` while `|U2| ≥ m`. -/
lemma pr_F3 (m : ℕ) (hr : r ∉ S) :
    pr (1 / 2) (fun x => Dev S x0 r x ∧ m ≤ (U2 S x0 r x).card ∧
      ∃ v ∈ (insert x0 S)ᶜ, ∀ u ∈ insert r (U2 S x0 r x), x (v, u) = false) ≤
      pr (1 / 2) (Dev S x0 r) * (n * (1 / 2) ^ m) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have key := s055_pr_condition_mul hp hp1 (K := Kx S x0) (Dev S x0 r) dep_Dev (U2 S x0 r)
    (fun x y h => U2_dep h) (fun Q => m ≤ Q.card ∧ Q ⊆ (insert x0 (insert r S))ᶜ)
    (fun Q x => ∃ v ∈ (insert x0 S)ᶜ, ∀ u ∈ insert r Q, x (v, u) = false)
    (fun Q hQ => dep_noArrow' _ fun u hu => by
      rcases mem_insert.1 hu with rfl | hu
      · exact hr
      · have := hQ.2 hu; simp only [mem_compl, mem_insert, not_or] at this; exact this.2.2)
    (ε := n * (1 / 2) ^ m) (by positivity)
    (fun Q hQ => (pr_noArrow_le (S := insert x0 S) (insert r Q)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (hQ.1.trans (card_le_card (subset_insert _ _)))) (by positivity)))
  refine le_trans (pr_mono hp hp1 fun x hx => ?_) key
  exact ⟨hx.1, ⟨hx.2.1, U2_sub x⟩, hx.2.2⟩

/-- (g2) fails outside `S ∪ {x₀}` while `|U2| ≤ M`. -/
lemma pr_F4 (M : ℕ) (hr : r ∉ S) :
    pr (1 / 2) (fun x => Dev S x0 r x ∧ (U2 S x0 r x).card ≤ M ∧
      ∃ v ∈ (insert x0 S)ᶜ, ∀ t ∈ (S ∪ insert r (U2 S x0 r x))ᶜ, x (v, t) = false) ≤
      pr (1 / 2) (Dev S x0 r) * (n * (1 / 2) ^ ((insert r S)ᶜ.card - M)) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have key := s055_pr_condition_mul hp hp1 (K := Kx S x0) (Dev S x0 r) dep_Dev (U2 S x0 r)
    (fun x y h => U2_dep h) (fun Q => Q.card ≤ M ∧ Q ⊆ (insert x0 (insert r S))ᶜ)
    (fun Q x => ∃ v ∈ (insert x0 S)ᶜ, ∀ t ∈ (S ∪ insert r Q)ᶜ, x (v, t) = false)
    (fun Q _ => dep_noArrow' _ fun u hu h => by
      simp only [mem_compl, mem_union, not_or] at hu; exact hu.1 h)
    (ε := n * (1 / 2) ^ ((insert r S)ᶜ.card - M)) (by positivity)
    (fun Q hQ => (pr_noArrow_le (S := insert x0 S) _).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_)
        (by positivity)))
  · refine le_trans (pr_mono hp hp1 fun x hx => ?_) key
    exact ⟨hx.1, ⟨hx.2.1, U2_sub x⟩, hx.2.2⟩
  · -- `|(S ∪ {r} ∪ Q)ᶜ| ≥ |(S ∪ {r})ᶜ| - M`
    have hsub : (insert r S)ᶜ \ Q ⊆ (S ∪ insert r Q)ᶜ := by
      intro v hv
      simp only [mem_sdiff, mem_compl, mem_insert, not_or, mem_union] at hv ⊢
      exact ⟨hv.1.2, hv.1.1, hv.2⟩
    have h1 := card_le_card hsub
    have h2 : ((insert r S)ᶜ \ Q).card ≥ (insert r S)ᶜ.card - Q.card := le_card_sdiff _ _
    omega

lemma pr_prod_le (hx0 : x0 ∉ S) (hr : r ∉ S) (e : Fin n → St n → Prop)
    (he : ∀ v ∈ (insert r S)ᶜ, Modal.Random.DependsOn (e v) ↑(Kv S x0 v))
    (hD : ∀ x, (∀ v ∈ (insert r S)ᶜ, e v x) → ∀ v ∈ (insert r S)ᶜ, S207.cond S x0 v x) :
    pr (1 / 2) (fun x => Dev S x0 r x ∧ ∀ v ∈ (insert r S)ᶜ, e v x) =
      pr (1 / 2) (Core S x0 r) * ∏ v ∈ (insert r S)ᶜ, pr (1 / 2) (e v) := by
  rw [← pr_prod hx0 hr e he]
  refine pr_congr fun x => ?_
  simp only [Dev, Core]
  constructor
  · rintro ⟨⟨h1, h2, h3, -⟩, h5⟩; exact ⟨⟨h1, h2, h3⟩, h5⟩
  · rintro ⟨⟨h1, h2, h3⟩, h5⟩; exact ⟨⟨h1, h2, h3, hD x h5⟩, h5⟩

/-- (g2) fails at a point of `S`. -/
lemma pr_F5 (hx0 : x0 ∉ S) (hr : r ∉ S) :
    pr (1 / 2) (fun x => Dev S x0 r x ∧ ∃ s0 ∈ S, ∀ v ∈ (insert r S)ᶜ, x (s0, v) = false) ≤
      pr (1 / 2) (Dev S x0 r) * (S.card * (1 / 2) ^ (insert r S)ᶜ.card) := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hb := beta_pos S.card
  calc pr (1 / 2) (fun x => Dev S x0 r x ∧ ∃ s0 ∈ S, ∀ v ∈ (insert r S)ᶜ, x (s0, v) = false)
      ≤ ∑ s0 ∈ S, pr (1 / 2) (fun x => Dev S x0 r x ∧
          ∀ v ∈ (insert r S)ᶜ, S207.cond S x0 v x ∧ x (s0, v) = false) := by
        refine (pr_mono hp hp1 (B := fun x => ∃ s0 ∈ S, Dev S x0 r x ∧
          ∀ v ∈ (insert r S)ᶜ, S207.cond S x0 v x ∧ x (s0, v) = false) ?_).trans
          (pr_exists_le hp hp1 _ _)
        rintro x ⟨hD, s0, hs0, h⟩
        exact ⟨s0, hs0, hD, fun v hv => ⟨hD.2.2.2 v hv, h v hv⟩⟩
    _ = ∑ _s0 ∈ S, pr (1 / 2) (Dev S x0 r) * (1 / 2) ^ (insert r S)ᶜ.card := by
        refine Finset.sum_congr rfl fun s0 hs0 => ?_
        have hdep : ∀ v ∈ (insert r S)ᶜ, Modal.Random.DependsOn
            (fun x : St n => S207.cond S x0 v x ∧ x (s0, v) = false) ↑(Kv S x0 v) := by
          intro v _
          refine ((dep_cond' v).and (fun x y h => ?_)).mono (Set.union_subset le_rfl le_rfl)
          show x (s0, v) = false ↔ y (s0, v) = false
          rw [h (s0, v) (by simp [Kv, hs0])]
        rw [pr_prod_le hx0 hr _ hdep (fun x h v hv => (h v hv).1), pr_Dev_eq hx0 hr, mul_assoc,
          ← mul_pow, ← Finset.prod_const]
        congr 1
        refine Finset.prod_congr rfl fun v hv => ?_
        have hvS : v ∉ S := fun h => mem_compl.1 hv (mem_insert_of_mem h)
        have hdisj : Disjoint (↑({(x0, v)} ∪ {v} ×ˢ S : Finset _) : Set (Fin n × Fin n))
            ↑({(s0, v)} : Finset (Fin n × Fin n)) := by
          rw [Finset.disjoint_coe, Finset.disjoint_left]
          rintro ⟨a, b⟩ h1 h2
          simp only [mem_singleton, Prod.mk.injEq] at h2
          obtain ⟨rfl, rfl⟩ := h2
          simp only [mem_union, mem_singleton, mem_product, Prod.mk.injEq] at h1
          rcases h1 with h | h <;> simp_all
        rw [pr_congr (B := fun x => S207.cond S x0 v x ∧ ∀ i ∈ ({(s0, v)} : Finset _),
          x i = false) (fun x => by simp), pr_and (dep_cond0 v) (Modal.S217.dep_allEq _ _) hdisj,
          pr_cond' hvS, pr_allFalse, card_singleton]
        norm_num
    _ = pr (1 / 2) (Dev S x0 r) * (S.card * (1 / 2) ^ (insert r S)ᶜ.card) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- (g2) fails at `x₀`. -/
lemma pr_F6 (hx0 : x0 ∉ S) (hr : r ∉ S) :
    pr (1 / 2) (fun x => Dev S x0 r x ∧ ∀ v ∈ (insert r S)ᶜ, x (x0, v) = false) ≤
      pr (1 / 2) (Dev S x0 r) * (1 / (2 * beta S.card)) ^ (insert r S)ᶜ.card := by
  have hb := beta_pos S.card
  have hdep : ∀ v ∈ (insert r S)ᶜ, Modal.Random.DependsOn
      (fun x : St n => x (x0, v) = false) ↑(Kv S x0 v) := by
    intro v _ x y h
    show x (x0, v) = false ↔ y (x0, v) = false
    rw [h (x0, v) (by simp [Kv])]
  rw [pr_prod_le hx0 hr _ hdep (fun x h v hv => cond_of_notArrow (h v hv)), pr_Dev_eq hx0 hr,
    Finset.prod_congr rfl (g := fun _ => (1 / 2 : ℝ)) (fun v _ => by
      rw [pr_congr (B := fun x => ∀ i ∈ ({(x0, v)} : Finset _), x i = false) (fun x => by simp),
        pr_allFalse, card_singleton]; norm_num), Finset.prod_const, mul_assoc, ← mul_pow]
  apply le_of_eq
  congr 2
  field_simp

/-- (g3) fails. -/
lemma pr_F7 (hx0 : x0 ∉ S) (hr : r ∉ S) (hxr : x0 ≠ r) :
    pr (1 / 2) (fun x => Dev S x0 r x ∧ ∀ s ∈ S, x (x0, s) = false) ≤
      pr (1 / 2) (Dev S x0 r) * piB S.card := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hb := beta_pos S.card
  have hx0c : x0 ∈ (insert r S)ᶜ := by simp [hx0, hxr]
  set e : Fin n → St n → Prop := fun v x => if v = x0 then
    (x (x0, x0) = false ∧ ∀ s ∈ S, x (x0, s) = false) else S207.cond S x0 v x
  have hdep : ∀ v ∈ (insert r S)ᶜ, Modal.Random.DependsOn (e v) ↑(Kv S x0 v) := by
    intro v _
    by_cases h : v = x0
    · subst h
      intro x y hxy
      simp only [e, ↓reduceIte]
      rw [hxy (v, v) (by simp [Kv])]
      exact and_congr_right fun _ => forall₂_congr fun s hs => by
        rw [hxy (v, s) (by simp [Kv, hs])]
    · simp only [e, h, ↓reduceIte]; exact dep_cond' v
  calc pr (1 / 2) (fun x => Dev S x0 r x ∧ ∀ s ∈ S, x (x0, s) = false)
      ≤ pr (1 / 2) (fun x => Dev S x0 r x ∧ ∀ v ∈ (insert r S)ᶜ, e v x) := by
        refine pr_mono hp hp1 fun x ⟨hD, hS⟩ => ⟨hD, fun v hv => ?_⟩
        by_cases h : v = x0
        · subst h
          simp only [e, ↓reduceIte]
          refine ⟨?_, hS⟩
          have := hD.2.2.2 v hx0c
          by_contra hc
          exact this ⟨by simpa using hc, hS⟩
        · simp only [e, h, ↓reduceIte]; exact hD.2.2.2 v hv
    _ = pr (1 / 2) (Core S x0 r) * ∏ v ∈ (insert r S)ᶜ, pr (1 / 2) (e v) :=
        pr_prod_le hx0 hr e hdep (fun x h v hv => by
          have := h v hv
          by_cases hv0 : v = x0
          · subst hv0; simp only [e, ↓reduceIte] at this; exact cond_of_notArrow this.1
          · simp only [e, hv0, ↓reduceIte] at this; exact this)
    _ = pr (1 / 2) (Dev S x0 r) * piB S.card := by
        rw [← Finset.mul_prod_erase _ _ hx0c]
        have h1 : pr (1 / 2) (e x0) = (1 / 2) ^ (S.card + 1) := by
          simp only [e, ↓reduceIte]
          rw [pr_congr (B := fun x => ∀ i ∈ insert (x0, x0) ({x0} ×ˢ S), x i = false)
            (fun x => by simp), pr_allFalse, card_insert_of_notMem (by simp [hx0]),
            card_product, card_singleton, one_mul]
          norm_num
        have h2 : ∏ v ∈ (insert r S)ᶜ.erase x0, pr (1 / 2) (e v) =
            beta S.card ^ ((insert r S)ᶜ.card - 1) := by
          rw [Finset.prod_congr rfl (g := fun _ => beta S.card), Finset.prod_const,
            card_erase_of_mem hx0c]
          intro v hv
          have hv0 := (mem_erase.1 hv).1
          simp only [e, hv0, ↓reduceIte]
          exact pr_cond' (fun h => mem_compl.1 (mem_erase.1 hv).2 (mem_insert_of_mem h))
        rw [h1, h2, pr_Dev_eq hx0 hr, piB]
        have hN : 1 ≤ (insert r S)ᶜ.card := card_pos.2 ⟨x0, hx0c⟩
        obtain ⟨N', hN'⟩ : ∃ N', (insert r S)ᶜ.card = N' + 1 := ⟨_, (Nat.sub_add_cancel hN).symm⟩
        rw [hN', Nat.add_sub_cancel, pow_succ]
        field_simp
        ring

/-! ## Assembly -/

open Classical in
/-- **The conditions `G` given `D`.** -/
theorem pr_bad_le (hx0 : x0 ∉ S) (hr : r ∉ S) (hxr : x0 ≠ r) (m M : ℕ)
    (hm : (m : ℝ) < (insert x0 (insert r S))ᶜ.card * piB S.card)
    (hM : 2 * ((insert x0 (insert r S))ᶜ.card * piB S.card) - m ≤ M) :
    pr (1 / 2) (fun x => Dev S x0 r x ∧ ¬ Gev S x0 r x) ≤ pr (1 / 2) (Dev S x0 r) *
      (((insert x0 (insert r S))ᶜ.card * piB S.card) /
          ((insert x0 (insert r S))ᶜ.card * piB S.card - m) ^ 2 + n * (1 / 2) ^ m +
        n * (1 / 2) ^ ((insert r S)ᶜ.card - M) + S.card * (1 / 2) ^ (insert r S)ᶜ.card +
        (1 / (2 * beta S.card)) ^ (insert r S)ᶜ.card + piB S.card) := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set R := (insert x0 (insert r S))ᶜ with hRdef
  set μ := (R.card : ℝ) * piB S.card with hμ
  have hpi0 : 0 ≤ piB S.card := div_nonneg (by positivity) (beta_pos _).le
  have hs : 0 < μ - m := by linarith
  have hRsub : R ⊆ (insert r S)ᶜ := by
    intro v hv; simp only [hRdef, mem_compl, mem_insert, not_or] at hv ⊢; exact ⟨hv.2.1, hv.2.2⟩
  have hC := s207_cheb R (Dev S x0 r) (fun v x => inU2 S x0 v x) hpi0
    (fun v hv => pr_Dev_inU2_one hx0 hr (hRsub hv))
    (fun v hv v' hv' h => pr_Dev_inU2_two hx0 hr (hRsub hv) (hRsub hv') h) hs
  have hUcard : ∀ x, (U2 S x0 r x).card = (R.filter fun v => inU2 S x0 v x).card := by
    intro x; simp only [U2, hRdef]
  have hrU : ∀ x, r ∈ Up S x0 r x := fun x => mem_Up.2 (Or.inl rfl)
  have hsplit : ∀ x, (Dev S x0 r x ∧ ¬ Gev S x0 r x) →
      (((Dev S x0 r x ∧ μ - m ≤ |((R.filter fun v => inU2 S x0 v x).card : ℝ) -
          R.card * piB S.card|) ∨
        (Dev S x0 r x ∧ m ≤ (U2 S x0 r x).card ∧
          ∃ v ∈ (insert x0 S)ᶜ, ∀ u ∈ insert r (U2 S x0 r x), x (v, u) = false)) ∨
       ((Dev S x0 r x ∧ (U2 S x0 r x).card ≤ M ∧
          ∃ v ∈ (insert x0 S)ᶜ, ∀ t ∈ (S ∪ insert r (U2 S x0 r x))ᶜ, x (v, t) = false) ∨
        (Dev S x0 r x ∧ ∃ s0 ∈ S, ∀ v ∈ (insert r S)ᶜ, x (s0, v) = false))) ∨
      ((Dev S x0 r x ∧ ∀ v ∈ (insert r S)ᶜ, x (x0, v) = false) ∨
        (Dev S x0 r x ∧ ∀ s ∈ S, x (x0, s) = false)) := by
    rintro x ⟨hD, hG⟩
    by_cases hdev : μ - m ≤ |((R.filter fun v => inU2 S x0 v x).card : ℝ) - R.card * piB S.card|
    · exact Or.inl (Or.inl (Or.inl ⟨hD, hdev⟩))
    push Not at hdev
    rw [← hUcard, ← hμ] at hdev
    have habs := abs_lt.1 hdev
    have hlo : m ≤ (U2 S x0 r x).card := by
      have : (m : ℝ) < (U2 S x0 r x).card := by linarith [habs.1]
      exact_mod_cast this.le
    have hhi : (U2 S x0 r x).card ≤ M := by
      have : ((U2 S x0 r x).card : ℝ) < M := by linarith [habs.2]
      exact_mod_cast this.le
    simp only [Gev, not_and_or, not_forall, not_exists, exists_prop] at hG
    rcases hG with hG | hG | hG
    · -- (g1)
      obtain ⟨v, hv, hno⟩ := hG
      by_cases hvx : v = x0
      · subst hvx
        exact absurd hD.2.2.1 (by
          rcases hno r with h | h
          · exact absurd (hrU x) h
          · simpa using h)
      refine Or.inl (Or.inl (Or.inr ⟨hD, hlo, v, by simp [hvx, mem_compl.1 hv], fun u hu => ?_⟩))
      rcases hno u with h | h
      · exact absurd hu h
      · simpa using h
    · -- (g2)
      obtain ⟨v, hno⟩ := hG
      have hT : ∀ t ∈ Tp S x0 r x, x (v, t) = false := fun t ht => by
        rcases hno t with h | h
        · exact absurd ht h
        · simpa using h
      by_cases hvS : v ∈ S
      · refine Or.inl (Or.inr (Or.inr ⟨hD, v, hvS, fun v' hv' => ?_⟩))
        by_contra hx
        have hx' : x (v, v') = true := by simpa using hx
        exact absurd (hT v' (succS_T hx0 hr hxr hD.1 hD.2.1 hvS hx')) (by simp [hx'])
      by_cases hvx : v = x0
      · subst hvx
        refine Or.inr (Or.inl ⟨hD, fun v' hv' => ?_⟩)
        by_contra hx
        have hx' : x (v, v') = true := by simpa using hx
        have hv'S : v' ∉ S := fun h => mem_compl.1 hv' (mem_insert_of_mem h)
        have hv'r : v' ≠ r := fun h => mem_compl.1 hv' (h ▸ mem_insert_self _ _)
        have hv'T : v' ∈ Tp S v r x := mem_Tp.2 ⟨hv'S, fun h => by
          rcases mem_Up.1 h with h | h
          · exact hv'r h
          · rw [h.2.2.2.2] at hx'; exact Bool.noConfusion hx'⟩
        exact absurd (hT v' hv'T) (by simp [hx'])
      refine Or.inl (Or.inr (Or.inl ⟨hD, hhi, v, by simp [hvx, hvS], fun t ht => hT t ?_⟩))
      simpa [Tp, Up] using ht
    · -- (g3)
      obtain ⟨-, hno⟩ : True ∧ ∀ s ∈ S, x (x0, s) = false := ⟨trivial, fun s hs => by
        rcases hG s with h | h
        · exact absurd hs h
        · simpa using h⟩
      exact Or.inr (Or.inr ⟨hD, hno⟩)
  refine (pr_mono hp hp1 hsplit).trans ?_
  refine (pr_or_le hp hp1 _ _).trans ?_
  have h12 := (pr_or_le hp hp1 _ _).trans (add_le_add hC (pr_F3 (x0 := x0) m hr))
  have h34 := (pr_or_le hp hp1 _ _).trans (add_le_add (pr_F4 (x0 := x0) M hr) (pr_F5 hx0 hr))
  have h1234 := (pr_or_le hp hp1 _ _).trans (add_le_add h12 h34)
  have h56 := (pr_or_le hp hp1 _ _).trans (add_le_add (pr_F6 hx0 hr) (pr_F7 hx0 hr hxr))
  have : pr (1 / 2) (Dev S x0 r) * (R.card * piB S.card / (μ - m) ^ 2) =
      pr (1 / 2) (Dev S x0 r) * (μ / (μ - m) ^ 2) := by rw [hμ]
  rw [this] at h1234
  nlinarith [h1234, h56]

end Modal.S211
