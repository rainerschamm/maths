import Maths.Random.S088Prob

/-!
# S90: probabilities of configurations with pinned clusters

Generic lemmas for the proof of Theorem 90 (the criterion with leaves), extending those of
`Maths/Random/S088Prob.lean`. As there, a configuration is a family `P_t` (`t ∈ S`) of pairwise
disjoint sets of points of the random frame `𝒢_n`, `U = ⋃_{t ∈ S} P_t`, `q = 1 - p`.

* `s090_prob_core`: (N1), the forcing (3) and (N4) together: no arrow from `P_c` to `P_u` for
  `(c, u) ∈ D`, every outside point sends arrows into all `P_t` (`t ∈ R`), and every point of
  `P_t` sends an arrow into `P_u` for `(t, u) ∈ Pins`; probability
  `q^{∑_D k_c k_u} ∏_{t ∈ R} (1 - q^{k_t})^{n - |U|} ∏_{(t,u) ∈ Pins} (1 - q^{k_u})^{k_t}`.
* `s090_good_core`: the same with the forcing factor bounded by `2 ∏_{t ∈ R} e^{-n q^{k_t}}`
  (as `s088_good_forcing`).
* `s090_hang`: clusters `h ∈ H` that hang on clusters `β h ∉ H` are summed out
  (a generalisation of `s088_pendants`).
-/

namespace Modal.Random

open Finset
open scoped Nat

variable {p : ℝ}

section config

variable {ι : Type*} [DecidableEq ι] {n : ℕ}

/-- **(N1), (3) and (N4).** No arrow from `P_c` to `P_u` for `(c, u) ∈ D`, every outside point
sends arrows into all `P_t`, `t ∈ R`, and every point of `P_t` sends an arrow into `P_u` for
`(t, u) ∈ Pins`. -/
theorem s090_prob_core (S R : Finset ι)
    (D Pins : Finset (ι × ι)) (P : ι → Finset (Fin n)) (hdisj : s088Disj S P) (hR : R ⊆ S)
    (hD : D ⊆ S ×ˢ S) (hPins : Pins ⊆ S ×ˢ S) (hDP : Disjoint D Pins) :
    prob p (fun E : Config n =>
      (∀ cu ∈ D, ∀ a ∈ P cu.1, ∀ b ∈ P cu.2, E a b = false) ∧
      (∀ z, z ∉ S.biUnion P → ∀ t ∈ R, ∃ v ∈ P t, E z v = true) ∧
      (∀ tu ∈ Pins, ∀ a ∈ P tu.1, ∃ b ∈ P tu.2, E a b = true)) =
    (1 - p) ^ (∑ cu ∈ D, (P cu.1).card * (P cu.2).card) *
      (∏ t ∈ R, (1 - (1 - p) ^ (P t).card) ^ (n - (S.biUnion P).card)) *
      ∏ tu ∈ Pins, (1 - (1 - p) ^ (P tu.2).card) ^ (P tu.1).card := by
  classical
  set U := S.biUnion P with hU
  set DS : Finset (Fin n × Fin n) := D.biUnion fun cu => P cu.1 ×ˢ P cu.2 with hDS
  set J : Finset ((ι × ι) × Fin n) :=
    (Pins ×ˢ (univ : Finset (Fin n))).filter fun j => j.2 ∈ P j.1.1 with hJ
  let blk : (ι × ι) × Fin n → Finset (Fin n × Fin n) := fun j => {j.2} ×ˢ P j.1.2
  let Good : Fin n → (Fin n × Fin n → Bool) → Prop := fun z x =>
    ∀ t ∈ R, s088Blk true ({z} ×ˢ P t) x
  let A : (Fin n × Fin n → Bool) → Prop := fun x => ∀ c ∈ DS, x c = false
  let B : (Fin n × Fin n → Bool) → Prop := fun x => ∀ j ∈ J, s088Blk true (blk j) x
  have hconv : ∀ x : Fin n × Fin n → Bool,
      ((∀ cu ∈ D, ∀ a ∈ P cu.1, ∀ b ∈ P cu.2, x (a, b) = false) ∧
        (∀ z, z ∉ U → ∀ t ∈ R, ∃ v ∈ P t, x (z, v) = true) ∧
        (∀ tu ∈ Pins, ∀ a ∈ P tu.1, ∃ b ∈ P tu.2, x (a, b) = true)) ↔
      ((A x ∧ B x) ∧ ∀ z ∈ s088Out U, Good z x) := by
    intro x
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rintro ⟨a, b⟩ hc
        obtain ⟨cu, hcu, hab⟩ := Finset.mem_biUnion.1 hc
        obtain ⟨ha, hb⟩ := Finset.mem_product.1 hab
        exact h1 cu hcu a ha b hb
      · rintro ⟨tu, a⟩ hj
        simp only [hJ, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hj
        exact (s088_blk_out_true a (P tu.2) x).2 (h3 tu hj.1 a hj.2)
      · intro z hz t ht
        exact (s088_blk_out_true z (P t) x).2 (h2 z (Finset.mem_filter.1 hz).2 t ht)
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨?_, ?_, ?_⟩
      · intro cu hcu a ha b hb
        exact h1 (a, b) (Finset.mem_biUnion.2 ⟨cu, hcu, Finset.mem_product.2 ⟨ha, hb⟩⟩)
      · intro z hz t ht
        exact (s088_blk_out_true z (P t) x).1
          (h3 z (Finset.mem_filter.2 ⟨Finset.mem_univ _, hz⟩) t ht)
      · intro tu htu a ha
        refine (s088_blk_out_true a (P tu.2) x).1 (h2 (tu, a) ?_)
        simp only [hJ, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
        exact ⟨htu, ha⟩
  have hDSsub : DS ⊆ U ×ˢ U := by
    intro c hc
    obtain ⟨cu, hcu, hc⟩ := Finset.mem_biUnion.1 hc
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 (hD hcu)
    obtain ⟨hc1, hc2⟩ := Finset.mem_product.1 hc
    exact Finset.mem_product.2 ⟨s088_mem_U h1 hc1, s088_mem_U h2 hc2⟩
  have hJmem : ∀ j ∈ J, j.1 ∈ Pins ∧ j.2 ∈ P j.1.1 := by
    intro j hj
    simp only [hJ, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hj
    exact hj
  have hblksub : ∀ j ∈ J, blk j ⊆ U ×ˢ U := by
    intro j hj c hc
    obtain ⟨hj1, hj2⟩ := hJmem j hj
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 (hPins hj1)
    obtain ⟨hc1, hc2⟩ := Finset.mem_product.1 hc
    rw [Finset.mem_singleton] at hc1
    exact Finset.mem_product.2 ⟨s088_mem_U h1 (hc1 ▸ hj2), s088_mem_U h2 hc2⟩
  have hdepA : DependsOn A ↑DS := s088_dep_all DS false
  have hdepB : DependsOn B (⋃ j ∈ J, ↑(blk j)) :=
    DependsOn.forall_finset J (fun j => s088Blk true (blk j)) (fun j => ↑(blk j))
      (fun j _ => s088_dep_blk _ _)
  have hdepAB : DependsOn (fun x => A x ∧ B x) ↑(U ×ˢ U) :=
    (hdepA.and hdepB).mono (Set.union_subset (Finset.coe_subset.2 hDSsub)
      (Set.iUnion₂_subset fun j hj => Finset.coe_subset.2 (hblksub j hj)))
  have hdisjAB : Disjoint (↑DS : Set (Fin n × Fin n)) (⋃ j ∈ J, ↑(blk j)) := by
    refine Set.disjoint_iUnion₂_right.2 fun j hj => Finset.disjoint_coe.2 ?_
    obtain ⟨hj1, hj2⟩ := hJmem j hj
    obtain ⟨ht, hu⟩ := Finset.mem_product.1 (hPins hj1)
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ hc hc'
    obtain ⟨cu, hcu, hab⟩ := Finset.mem_biUnion.1 hc
    obtain ⟨ha, hb⟩ := Finset.mem_product.1 hab
    obtain ⟨ha', hb'⟩ := Finset.mem_product.1 hc'
    rw [Finset.mem_singleton] at ha'
    obtain ⟨hc1, hc2⟩ := Finset.mem_product.1 (hD hcu)
    have e1 : cu.1 = j.1.1 := by
      by_contra hne
      exact Finset.disjoint_left.1 (hdisj _ hc1 _ ht hne) ha (ha' ▸ hj2)
    have e2 : cu.2 = j.1.2 := by
      by_contra hne
      exact Finset.disjoint_left.1 (hdisj _ hc2 _ hu hne) hb hb'
    have : cu = j.1 := Prod.ext e1 e2
    exact Finset.disjoint_left.1 hDP hcu (this ▸ hj1)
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
  have hprB : pr p B = ∏ tu ∈ Pins, (1 - (1 - p) ^ (P tu.2).card) ^ (P tu.1).card := by
    rw [s088_pr_blocks J blk (fun _ => true)]
    · simp only [↓reduceIte, blk, Finset.card_product, Finset.card_singleton, one_mul]
      rw [hJ, Finset.prod_filter, Finset.prod_product]
      refine Finset.prod_congr rfl fun tu _ => ?_
      simp only
      rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
    · intro j hj j' hj' hne
      obtain ⟨hj1, hj2⟩ := hJmem j hj
      obtain ⟨hj1', hj2'⟩ := hJmem j' hj'
      obtain ⟨ht, hu⟩ := Finset.mem_product.1 (hPins hj1)
      obtain ⟨ht', hu'⟩ := Finset.mem_product.1 (hPins hj1')
      by_cases ha : j.2 = j'.2
      · have e1 : j.1.1 = j'.1.1 := by
          by_contra h
          exact Finset.disjoint_left.1 (hdisj _ ht _ ht' h) hj2 (ha ▸ hj2')
        have e2 : j.1.2 ≠ j'.1.2 := fun h => hne (Prod.ext (Prod.ext e1 h) ha)
        exact Finset.disjoint_product.2 (Or.inr (hdisj _ hu _ hu' e2))
      · exact Finset.disjoint_product.2 (Or.inl (Finset.disjoint_singleton.2 ha))
  rw [prob_eq_pr, pr_congr hconv, s088_pr_outside U _ hdepAB Good (fun z _ => hdepG z),
    pr_and hdepA hdepB hdisjAB, pr_allFalse, hcardDS, hprB,
    Finset.prod_congr rfl fun z _ => hprG z, Finset.prod_const, s088_card_out, Finset.prod_pow]
  ring

/-- `(1 - w)^N ≤ e^{-w N}` for `w ≤ 1`. -/
lemma s090_pow_le_exp {w : ℝ} (hw1 : w ≤ 1) (N : ℕ) : (1 - w) ^ N ≤ Real.exp (-(w * N)) := by
  rw [show -(w * N) = N * (-w) by ring, Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (by linarith) (by have := Real.add_one_le_exp (-w); linarith) N

/-- **The bound with the factor 2** for `s090_prob_core`. -/
lemma s090_good_core (hp0 : 0 < p) (hp1 : p < 1)
    {N K1 : ℕ} {τ : ℝ} (hτ : (n : ℝ) * (1 - p) ^ K1 ≤ τ) (hn : 1 ≤ n) (S R : Finset ι)
    (D Pins : Finset (ι × ι)) (P : ι → Finset (Fin n)) (hdisj : s088Disj S P) (hR : R ⊆ S)
    (hD : D ⊆ S ×ˢ S) (hPins : Pins ⊆ S ×ˢ S) (hDP : Disjoint D Pins)
    (hU : (S.biUnion P).card ≤ N) (hfac : (R.card : ℝ) * N * (τ / n) ≤ Real.log 2)
    (hgood : ∀ t ∈ R, K1 ≤ (P t).card) :
    prob p (fun E : Config n =>
      (∀ cu ∈ D, ∀ a ∈ P cu.1, ∀ b ∈ P cu.2, E a b = false) ∧
      (∀ z, z ∉ S.biUnion P → ∀ t ∈ R, ∃ v ∈ P t, E z v = true) ∧
      (∀ tu ∈ Pins, ∀ a ∈ P tu.1, ∃ b ∈ P tu.2, E a b = true)) ≤
    2 * ((1 - p) ^ (∑ cu ∈ D, (P cu.1).card * (P cu.2).card) *
      (∏ t ∈ R, Real.exp (-(n * (1 - p) ^ (P t).card))) *
      ∏ tu ∈ Pins, (1 - (1 - p) ^ (P tu.2).card) ^ (P tu.1).card) := by
  classical
  rw [s090_prob_core S R D Pins P hdisj hR hD hPins hDP]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  set M := n - (S.biUnion P).card
  have hτ0 : 0 ≤ τ := le_trans (by positivity) hτ
  have hUn : (S.biUnion P).card ≤ n := by
    simpa using Finset.card_le_univ (S.biUnion P)
  have hnM : ((n : ℝ) - M) ≤ N := by
    have : ((M : ℕ) : ℝ) = n - (S.biUnion P).card := by rw [Nat.cast_sub hUn]
    rw [this]
    have : ((S.biUnion P).card : ℝ) ≤ N := by exact_mod_cast hU
    linarith
  have hx : ∀ t ∈ R, (1 - p) ^ (P t).card ≤ τ / n := by
    intro t ht
    rw [le_div_iff₀ hnpos]
    have : (1 - p) ^ (P t).card ≤ (1 - p) ^ K1 :=
      pow_le_pow_of_le_one (by linarith) (by linarith) (hgood t ht)
    nlinarith
  have hx01 : ∀ m : ℕ, 0 ≤ (1 - p) ^ m ∧ (1 - p) ^ m ≤ 1 := fun m =>
    ⟨pow_nonneg (by linarith) m, pow_le_one₀ (by linarith) (by linarith)⟩
  have h1 : ∏ t ∈ R, (1 - (1 - p) ^ (P t).card) ^ M ≤
      ∏ t ∈ R, Real.exp (-((1 - p) ^ (P t).card * M)) :=
    Finset.prod_le_prod₀ (fun t _ => pow_nonneg (by linarith [(hx01 (P t).card).2]) _)
      fun t _ => s090_pow_le_exp (hx01 (P t).card).2 M
  have h2 : ∏ t ∈ R, Real.exp (-((1 - p) ^ (P t).card * M)) ≤
      2 * ∏ t ∈ R, Real.exp (-(n * (1 - p) ^ (P t).card)) := by
    rw [← Real.exp_sum, ← Real.exp_sum]
    have hsum : ∑ t ∈ R, -((1 - p) ^ (P t).card * M) ≤
        Real.log 2 + ∑ t ∈ R, -(n * (1 - p) ^ (P t).card) := by
      rw [← sub_le_iff_le_add, ← Finset.sum_sub_distrib]
      calc ∑ t ∈ R, (-((1 - p) ^ (P t).card * M) - -(n * (1 - p) ^ (P t).card))
          = ∑ t ∈ R, (1 - p) ^ (P t).card * ((n : ℝ) - M) :=
            Finset.sum_congr rfl fun t _ => by ring
        _ ≤ ∑ _t ∈ R, (τ / n) * N :=
            Finset.sum_le_sum fun t ht => mul_le_mul (hx t ht) hnM (by
              have : (M : ℝ) ≤ n := by exact_mod_cast Nat.sub_le _ _
              linarith) (div_nonneg hτ0 hnpos.le)
        _ = R.card * N * (τ / n) := by simp; ring
        _ ≤ Real.log 2 := hfac
    calc Real.exp (∑ t ∈ R, -((1 - p) ^ (P t).card * M))
        ≤ Real.exp (Real.log 2 + ∑ t ∈ R, -(n * (1 - p) ^ (P t).card)) := Real.exp_le_exp.2 hsum
      _ = 2 * Real.exp (∑ t ∈ R, -(n * (1 - p) ^ (P t).card)) := by
          rw [Real.exp_add, Real.exp_log two_pos]
  have hpins : 0 ≤ ∏ tu ∈ Pins, (1 - (1 - p) ^ (P tu.2).card) ^ (P tu.1).card :=
    Finset.prod_nonneg fun tu _ => pow_nonneg (by linarith [(hx01 (P tu.2).card).2]) _
  have hq : 0 ≤ (1 - p) ^ (∑ cu ∈ D, (P cu.1).card * (P cu.2).card) := (hx01 _).1
  calc _ ≤ (1 - p) ^ (∑ cu ∈ D, (P cu.1).card * (P cu.2).card) *
        (2 * ∏ t ∈ R, Real.exp (-(n * (1 - p) ^ (P t).card))) *
        ∏ tu ∈ Pins, (1 - (1 - p) ^ (P tu.2).card) ^ (P tu.1).card :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h1.trans h2) hq) hpins
    _ = _ := by ring

end config

section sums

/-- **Summing out hanging clusters.** Each cluster `h ∈ H` hangs on a cluster `β h ∉ H`; if
`∑_{x ∈ B_h} f_h(x, y) ≤ g_h(y)` and `G` does not depend on the coordinates in `H`, the
coordinates in `H` can be summed out. -/
theorem s090_hang {ι : Type*} [Fintype ι] [DecidableEq ι] (Bx : ι → Finset ℕ) (H : Finset ι)
    (β : ι → ι) (hβ : ∀ h ∈ H, β h ∉ H) (f : ι → ℕ → ℕ → ℝ) (g : ι → ℕ → ℝ)
    (hf0 : ∀ h x y, 0 ≤ f h x y) (hg0 : ∀ h y, 0 ≤ g h y)
    (hfg : ∀ h ∈ H, ∀ y, ∑ x ∈ Bx h, f h x y ≤ g h y)
    (G : (ι → ℕ) → ℝ) (hG0 : ∀ k, 0 ≤ G k)
    (hGH : ∀ k k' : ι → ℕ, (∀ v, v ∉ H → k v = k' v) → G k = G k') :
    ∑ k ∈ Fintype.piFinset Bx, G k * ∏ h ∈ H, f h (k h) (k (β h)) ≤
      ∑ k ∈ Fintype.piFinset (fun v => if v ∈ H then {0} else Bx v),
        G k * ∏ h ∈ H, g h (k (β h)) := by
  induction H using Finset.induction_on generalizing Bx G with
  | empty => simp
  | insert w H hwH ih =>
    have hβw : β w ≠ w := fun h =>
      hβ w (Finset.mem_insert_self w H) (by rw [h]; exact Finset.mem_insert_self w H)
    have hβw' : β w ∉ H := fun h =>
      hβ w (Finset.mem_insert_self w H) (Finset.mem_insert_of_mem h)
    have hβH : ∀ h ∈ H, β h ≠ w := fun h hh e =>
      hβ h (Finset.mem_insert_of_mem hh) (e ▸ Finset.mem_insert_self w H)
    set Bx' := Function.update Bx w {0} with hBx'
    rw [s088_sum_split Bx w 0]
    have hterm : ∀ x, ∀ k : ι → ℕ, G (Function.update k w x) *
        ∏ h ∈ insert w H, f h (Function.update k w x h) (Function.update k w x (β h)) =
        (G k * ∏ h ∈ H, f h (k h) (k (β h))) * f w x (k (β w)) := by
      intro x k
      have hG : G (Function.update k w x) = G k :=
        hGH _ _ fun v hv => by
          rw [Function.update_of_ne (fun h => hv (by rw [h]; exact Finset.mem_insert_self w H))]
      rw [hG, Finset.prod_insert hwH, Function.update_self, Function.update_of_ne hβw]
      have : ∀ h ∈ H, f h (Function.update k w x h) (Function.update k w x (β h)) =
          f h (k h) (k (β h)) := by
        intro h hh
        have hh1 : h ≠ w := fun e => hwH (e ▸ hh)
        rw [Function.update_of_ne hh1, Function.update_of_ne (hβH h hh)]
      rw [Finset.prod_congr rfl this]
      ring
    simp only [hterm]
    rw [Finset.sum_comm]
    calc ∑ k ∈ Fintype.piFinset Bx', ∑ x ∈ Bx w,
          (G k * ∏ h ∈ H, f h (k h) (k (β h))) * f w x (k (β w))
        = ∑ k ∈ Fintype.piFinset Bx', (G k * ∏ h ∈ H, f h (k h) (k (β h))) *
            ∑ x ∈ Bx w, f w x (k (β w)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
      _ ≤ ∑ k ∈ Fintype.piFinset Bx', (G k * g w (k (β w))) *
            ∏ h ∈ H, f h (k h) (k (β h)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have h0 : 0 ≤ G k * ∏ h ∈ H, f h (k h) (k (β h)) :=
            mul_nonneg (hG0 k) (Finset.prod_nonneg fun h _ => hf0 _ _ _)
          have := hfg w (Finset.mem_insert_self w H) (k (β w))
          calc (G k * ∏ h ∈ H, f h (k h) (k (β h))) * ∑ x ∈ Bx w, f w x (k (β w))
              ≤ (G k * ∏ h ∈ H, f h (k h) (k (β h))) * g w (k (β w)) :=
                mul_le_mul_of_nonneg_left this h0
            _ = _ := by ring
      _ ≤ ∑ k ∈ Fintype.piFinset (fun v => if v ∈ H then {0} else Bx' v),
            (G k * g w (k (β w))) * ∏ h ∈ H, g h (k (β h)) := by
          refine ih Bx' (fun h hh e => hβ h (Finset.mem_insert_of_mem hh)
              (Finset.mem_insert_of_mem e)) (fun h hh y => ?_) _
            (fun k => mul_nonneg (hG0 k) (hg0 _ _)) (fun k k' hk => ?_)
          · have hh1 : h ≠ w := fun e => hwH (e ▸ hh)
            rw [hBx', Function.update_of_ne hh1]
            exact hfg h (Finset.mem_insert_of_mem hh) y
          · rw [hGH k k' fun v hv => hk v fun h => hv (Finset.mem_insert_of_mem h), hk _ hβw']
      _ = ∑ k ∈ Fintype.piFinset (fun v => if v ∈ insert w H then {0} else Bx v),
            G k * ∏ h ∈ insert w H, g h (k (β h)) := by
          have hbox : (fun v => if v ∈ H then {0} else Bx' v) =
              (fun v => if v ∈ insert w H then ({0} : Finset ℕ) else Bx v) := by
            funext v
            by_cases hv : v = w
            · subst hv; simp [hBx', hwH]
            · simp [hBx', Finset.mem_insert, hv]
          rw [hbox]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.prod_insert hwH]
          ring

end sums

end Modal.Random
