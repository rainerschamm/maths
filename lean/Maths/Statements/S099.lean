import Maths.Statements.S171.Absent
import Maths.Modal.Congruence
import Maths.Random.S099Sum

/-!
# S99 (monograph Theorem 4.32, `thm:no-sink`): frames without a sink are absent

Source: `thesis/statements/099-frames-without-a-sink.md` and the monograph, chapter 4, section
"Frames without a sink" (Definition `def:sink`, Theorem `thm:no-sink`).

**Statement.** Let `ℱ` be a finite frame with a central point `x` and at least one non-central
point. A *sink* is a non-central point `s` such that every non-central point, `s` included, has an
arrow to `s` (`IsSink`). If `ℱ` has no sink, then `ℱ` is absent for every `0 < p < 1` (`S099`),
and so `χ_ℱ ∈ ML^as` (`S099_chi`).

**Proof (verified here; it differs from the book's in the tools, not in the case split).**
Let `m` be the number of non-central points. No sink means that every non-central `y` is missed
by some non-central `α(y)` (possibly `y` itself, through a missing loop), so at least `m` arrows
among the non-central points are absent.

* *Exactly `m` absent arrows* (the book's case A with `k = 1`, and the critical cycles and
  `K_9`): every non-central `b` is missed only by `α(b)`. A cycle `z_1, …, z_ℓ` of `α`
  (`ℓ ≥ 1`) gives an onto p-morphism `ℱ ↠ Z_ℓ` (the cycle to the `y_i`, the rest to the central
  point; `s099_mapsOnto_Zk`), and `Z_ℓ` is absent by S173 (`Maths/Statements/S171/Absent.lean`).
  This replaces the book's appeal to S3 (`ℓ = 1`: `Z_1 = K_2`), S7 (`ℓ = 2`: `Z_2 = K_9`) and
  S27 (`ℓ ≥ 3`) *inside this proof* (S27 itself is more general: frame 311 satisfies its
  hypotheses but has a sink); it also covers the book's case A when exactly `m` arrows are absent.
* *At least `m + 1` absent arrows*: the sparse-frame argument (S17), proved here in full.
  - Lemma 18 in a simpler form that uses "no sink" instead of "no host" (`s099EA`,
    `s099_prob_EA`, `s099_EA_or`): outside an event `E_A` every cluster of a non-central point
    has at least `k₀` points. If a cluster `P_y` had fewer, a point `w` outside `P_y` and a set of
    representatives `r`, with no arrow from `w` into `P_y` and arrows from every representative
    to `w`, would lie in the cluster of a sink. The book's conditions (b) and (c) are not needed.
  - Lemma 19 (`s099EB`, `s099_prob_EB`, `s099_EB_of`): `k₀`-subsets of the clusters with no arrow
    between the subsets of `a` and `b` whenever `a ↛ b`; probability `≤ n^{m k₀} q^{f k₀²}`.
  - With `λ = (2m+1)/(2m+2)` and `k₀ = ⌈λ log n / log(1/q)⌉`, both bounds tend to `0`
    (`Maths/Random/S099Sum.lean`: `s099_tendsto_A`, `s099_tendsto_B`).
  This covers the book's case A when more than `m` arrows are absent (the book uses S3 there).

**Not verified:** rates (only the limit `Pr(𝒢_n ↠ ℱ) → 0`); the corollary on axiom frames
(`cor:no-sink-axiom-frames`); S17, S27, S7 in the book's generality (only what S99 needs).
-/

namespace Modal

open Modal.Random Finset Filter Topology

section critical

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The critical case: if `α` picks, for every non-central `b`, the only non-central point that
misses it, then `ℱ ↠ Z_ℓ` for the length `ℓ` of a cycle of `α`. -/
theorem s099_mapsOnto_Zk {RF : S → S → Prop} {x : S} (hx : IsCentral RF x)
    (α : S → S) (hαx : ∀ y, y ≠ x → α y ≠ x)
    (hα : ∀ a b, a ≠ x → b ≠ x → (¬ RF a b ↔ a = α b)) (y0 : S) (hy0 : y0 ≠ x) :
    ∃ ℓ, 1 ≤ ℓ ∧ MapsOnto RF (Zk ℓ) := by
  classical
  have hit : ∀ k y, y ≠ x → α^[k] y ≠ x := by
    intro k
    induction k with
    | zero => intro y hy; simpa using hy
    | succ k ih => intro y hy; rw [Function.iterate_succ_apply']; exact hαx _ (ih y hy)
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite fun k : ℕ => α^[k] y0
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm heq.symm (by omega)
  set z := α^[i] y0 with hz
  have hzx : z ≠ x := hit i y0 hy0
  have hper : Function.IsPeriodicPt α (j - i) z := by
    show α^[j - i] (α^[i] y0) = α^[i] y0
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]
    exact heq.symm
  set ℓ := Function.minimalPeriod α z with hℓ
  have hℓpos : 0 < ℓ := hper.minimalPeriod_pos (by omega)
  refine ⟨ℓ, hℓpos, ?_⟩
  let e : Fin ℓ → S := fun i => α^[ℓ - 1 - i.val] z
  have he_inj : Function.Injective e := by
    intro a b hab
    have := Function.iterate_injOn_Iio_minimalPeriod (f := α) (x := z)
      (show ℓ - 1 - a.val ∈ Set.Iio ℓ from by simp only [Set.mem_Iio]; omega)
      (show ℓ - 1 - b.val ∈ Set.Iio ℓ from by simp only [Set.mem_Iio]; omega) hab
    apply Fin.ext
    have := a.isLt; have := b.isLt
    omega
  have he_x : ∀ i, e i ≠ x := fun i => hit _ z hzx
  have he_succ : ∀ i, α (e (succIdx hℓpos i)) = e i := by
    intro i
    simp only [e, succIdx]
    rw [← Function.iterate_succ_apply' α]
    have hi := i.isLt
    rcases Nat.lt_or_ge (i.val + 1) ℓ with h | h
    · rw [Nat.mod_eq_of_lt h]; congr 1; omega
    · rw [show i.val + 1 = ℓ by omega, Nat.mod_self, show ℓ - 1 - i.val = 0 by omega,
        show (ℓ - 1 - 0).succ = ℓ by omega, Function.iterate_zero_apply]
      exact Function.iterate_minimalPeriod
  have hsucc_surj : Function.Surjective (succIdx hℓpos) :=
    (Finite.injective_iff_surjective).1 (succIdx_injective hℓpos)
  let g : S → Option (Fin ℓ) := fun w => if h : ∃ i, e i = w then some (Classical.choose h)
    else none
  have hg_e : ∀ i, g (e i) = some i := by
    intro i
    have h : ∃ i', e i' = e i := ⟨i, rfl⟩
    simp only [g, h, ↓reduceDIte]
    exact congrArg some (he_inj (Classical.choose_spec h))
  have hg_some : ∀ w i, g w = some i → w = e i := by
    intro w i hw
    simp only [g] at hw
    split_ifs at hw with h
    · cases hw; exact (Classical.choose_spec h).symm
  have hg_x : g x = none := by
    have h : ¬ ∃ i, e i = x := fun ⟨i, hi⟩ => he_x i hi
    simp only [g, h, ↓reduceDIte]
  refine ⟨g, fun t => ?_, ⟨fun u v huv => ?_, fun u t ht => ?_⟩⟩
  · cases t with
    | none => exact ⟨x, hg_x⟩
    | some i => exact ⟨e i, hg_e i⟩
  · cases hgu : g u with
    | none => trivial
    | some i =>
      cases hgv : g v with
      | none => trivial
      | some j =>
        simp only [Zk]
        intro hji
        have hu := hg_some u i hgu
        have hv := hg_some v j hgv
        have hj : j = succIdx hℓpos i := Fin.ext hji
        have : u = α v := by rw [hu, hv, hj, he_succ]
        exact ((hα u v (hu ▸ he_x i) (hv ▸ he_x j)).2 this) huv
  · cases t with
    | none => exact ⟨x, (hx.2 u).2, hg_x⟩
    | some j =>
      refine ⟨e j, ?_, hg_e j⟩
      by_cases hux : u = x
      · rw [hux]; exact (hx.2 _).1
      by_contra hno
      have hu : u = α (e j) := (hα u (e j) hux (he_x j)).1 hno
      obtain ⟨i, rfl⟩ := hsucc_surj j
      rw [he_succ, ] at hu
      rw [hu, hg_e] at ht
      simp [Zk, succIdx] at ht

end critical

section events

variable {p : ℝ}

lemma s099_mul_le_one {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 := by
  nlinarith

/-- An event that prescribes all coordinates of `K` depends only on `K`. -/
lemma s099_dep_all {ι' : Type*} (K : Finset ι') (b : Bool) :
    Modal.Random.DependsOn (fun x : ι' → Bool => ∀ c ∈ K, x c = b) ↑K := fun x y h =>
  forall₂_congr fun c hc => by rw [h c (Finset.mem_coe.2 hc)]

/-- The event `E_A` (Lemma 18, in the form needed here): for some `k < k₀`, some `k` points
`a` and some representatives `r` (one per non-central point), no other point `w` has no arrow
into the `a`'s and arrows from all the `r`'s. -/
def s099EA (ι : Type*) (k0 : ℕ) {n : ℕ} (E : Config n) : Prop :=
  ∃ k < k0, ∃ a : Fin k → Fin n, ∃ r : ι → Fin n, ∀ w, w ∉ Set.range a → w ∉ Set.range r →
    ¬ ((∀ i, E w (a i) = false) ∧ ∀ j, E (r j) w = true)

/-- The bound for one choice of `a` and `r`. -/
lemma s099_prob_EA_term (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {ι : Type*} [Fintype ι] {k0 k n : ℕ}
    (hk : k ≤ k0) (a : Fin k → Fin n) (r : ι → Fin n) :
    prob p (fun E : Config n => ∀ w, w ∉ Set.range a → w ∉ Set.range r →
      ¬ ((∀ i, E w (a i) = false) ∧ ∀ j, E (r j) w = true)) ≤
      (1 - (1 - p) ^ k0 * p ^ Fintype.card ι) ^ (n - k0 - Fintype.card ι) := by
  classical
  set A : Finset (Fin n) := univ.image a
  set R : Finset (Fin n) := univ.image r
  set W' : Finset (Fin n) := univ.filter fun w => w ∉ A ∧ w ∉ R
  let Good : Fin n → (Fin n × Fin n → Bool) → Prop := fun w x =>
    (∀ c ∈ ({w} : Finset (Fin n)) ×ˢ A, x c = false) ∧ ∀ c ∈ R ×ˢ ({w} : Finset (Fin n)),
      x c = true
  have hconv : ∀ x : Fin n × Fin n → Bool,
      (∀ w, w ∉ Set.range a → w ∉ Set.range r →
        ¬ ((∀ i, x (w, a i) = false) ∧ ∀ j, x (r j, w) = true)) ↔
      ∀ w ∈ W', ¬ Good w x := by
    intro x
    simp only [W', Good, A, R, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_product, Finset.mem_singleton, Set.mem_range, and_imp, Prod.forall]
    refine forall_congr' fun w => ?_
    constructor
    · intro h hA hR ⟨h1, h2⟩
      exact h hA hR ⟨fun i => h1 w (a i) rfl ⟨i, rfl⟩, fun j => h2 (r j) w ⟨j, rfl⟩ rfl⟩
    · intro h hA hR ⟨h1, h2⟩
      refine h hA hR ⟨?_, ?_⟩
      · rintro u v rfl ⟨i, rfl⟩; exact h1 i
      · rintro u v ⟨j, rfl⟩ rfl; exact h2 j
  have hdepG : ∀ w, Modal.Random.DependsOn (Good w)
      (↑(({w} : Finset (Fin n)) ×ˢ A) ∪ ↑(R ×ˢ ({w} : Finset (Fin n)))) := fun w =>
    (s099_dep_all _ false).and (s099_dep_all _ true)
  have hdisjG : ∀ w ∈ W', Disjoint (↑(({w} : Finset (Fin n)) ×ˢ A) : Set (Fin n × Fin n))
      ↑(R ×ˢ ({w} : Finset (Fin n))) := by
    intro w hw
    simp only [W', Finset.mem_filter, Finset.mem_univ, true_and] at hw
    rw [Finset.disjoint_coe, Finset.disjoint_left]
    rintro ⟨u, v⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_singleton] at h1 h2
    exact hw.2 (h1.1 ▸ h2.1)
  have hprG : ∀ w ∈ W', pr p (Good w) = (1 - p) ^ A.card * p ^ R.card := by
    intro w hw
    rw [pr_and (s099_dep_all _ false) (s099_dep_all _ true) (hdisjG w hw), pr_allFalse,
      pr_allTrue]
    simp
  set c := (1 - p) ^ k0 * p ^ Fintype.card ι
  have hq0 : 0 ≤ 1 - p := by linarith
  have hq1 : 1 - p ≤ 1 := by linarith
  have hcA : c ≤ (1 - p) ^ A.card * p ^ R.card := by
    have hA : A.card ≤ k0 := (Finset.card_image_le.trans (by simp)).trans hk
    have hR : R.card ≤ Fintype.card ι := Finset.card_image_le.trans (by simp)
    exact mul_le_mul (pow_le_pow_of_le_one hq0 hq1 hA) (pow_le_pow_of_le_one hp0 hp1 hR)
      (pow_nonneg hp0 _) (pow_nonneg hq0 _)
  have hc1 : c ≤ 1 := s099_mul_le_one (pow_le_one₀ hq0 hq1) (pow_nonneg hp0 _) (pow_le_one₀ hp0 hp1)
  have hcard : n - k0 - Fintype.card ι ≤ W'.card := by
    have h1 : W' = univ \ (A ∪ R) := by
      ext w; simp [W', not_or]
    have h2 : (univ \ (A ∪ R)).card = n - (A ∪ R).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have h3 : (A ∪ R).card ≤ A.card + R.card := Finset.card_union_le _ _
    have hA : A.card ≤ k0 := (Finset.card_image_le.trans (by simp)).trans hk
    have hR : R.card ≤ Fintype.card ι := Finset.card_image_le.trans (by simp)
    rw [h1, h2]; omega
  rw [prob_eq_pr]
  rw [pr_congr hconv]
  rw [pr_forall_finset W' (fun w x => ¬ Good w x) _ (fun w _ => (hdepG w).not)]
  · calc ∏ w ∈ W', pr p (fun x => ¬ Good w x)
        = ∏ w ∈ W', (1 - (1 - p) ^ A.card * p ^ R.card) :=
          Finset.prod_congr rfl fun w hw => by
            have := pr_add_not (p := p) (Good w); rw [← hprG w hw]; linarith
      _ ≤ ∏ _w ∈ W', (1 - c) := Finset.prod_le_prod₀
            (fun w _ => by
              have : (1 - p) ^ A.card * p ^ R.card ≤ 1 :=
                s099_mul_le_one (pow_le_one₀ hq0 hq1) (pow_nonneg hp0 _) (pow_le_one₀ hp0 hp1)
              linarith)
            (fun w _ => by linarith)
      _ = (1 - c) ^ W'.card := Finset.prod_const _
      _ ≤ (1 - c) ^ (n - k0 - Fintype.card ι) :=
          pow_le_pow_of_le_one (by linarith) (by
            have : 0 ≤ c := mul_nonneg (pow_nonneg hq0 _) (pow_nonneg hp0 _)
            linarith) hcard
  · intro w hw w' hw' hne
    simp only [W', Finset.mem_filter, Finset.mem_univ, true_and] at hw hw'
    rw [Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
    · rw [Finset.disjoint_coe, Finset.disjoint_left]
      rintro ⟨u, v⟩ h1 h2
      simp only [Finset.mem_product, Finset.mem_singleton] at h1 h2
      first
        | exact hne (h1.1.symm.trans h2.1)
        | exact hne (h1.2.symm.trans h2.2)
        | exact hw.2 (h1.1 ▸ h2.1)
        | exact hw'.2 (h2.1 ▸ h1.1)

/-- `Pr(E_A) ≤ k₀ n^{k₀} n^m (1 - q^{k₀} p^m)^{n - k₀ - m}`. -/
lemma s099_prob_EA (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ι : Type*) [Fintype ι] (k0 : ℕ) {n : ℕ}
    (hn : 1 ≤ n) :
    prob p (fun E : Config n => s099EA ι k0 E) ≤
      k0 * ((n : ℝ) ^ k0 * (n : ℝ) ^ Fintype.card ι) *
        (1 - (1 - p) ^ k0 * p ^ Fintype.card ι) ^ (n - k0 - Fintype.card ι) := by
  classical
  set B := (1 - (1 - p) ^ k0 * p ^ Fintype.card ι) ^ (n - k0 - Fintype.card ι)
  have hB0 : 0 ≤ B := by
    have hq0 : 0 ≤ 1 - p := by linarith
    have : (1 - p) ^ k0 * p ^ Fintype.card ι ≤ 1 :=
      s099_mul_le_one (pow_le_one₀ hq0 (by linarith)) (pow_nonneg hp0 _) (pow_le_one₀ hp0 hp1)
    exact pow_nonneg (by linarith) _
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  calc prob p (fun E : Config n => s099EA ι k0 E)
      ≤ prob p (fun E : Config n => ∃ k ∈ range k0, (fun k E => ∃ a ∈ (univ : Finset
          (Fin k → Fin n)), ∃ r ∈ (univ : Finset (ι → Fin n)), ∀ w, w ∉ Set.range a →
            w ∉ Set.range r → ¬ ((∀ i, E w (a i) = false) ∧ ∀ j, E (r j) w = true)) k E) :=
        prob_mono hp0 hp1 fun E ⟨k, hk, a, r, h⟩ =>
          ⟨k, Finset.mem_range.2 hk, a, Finset.mem_univ _, r, Finset.mem_univ _, h⟩
    _ ≤ ∑ k ∈ range k0, prob p (fun E : Config n => ∃ a ∈ (univ : Finset (Fin k → Fin n)),
          ∃ r ∈ (univ : Finset (ι → Fin n)), ∀ w, w ∉ Set.range a →
            w ∉ Set.range r → ¬ ((∀ i, E w (a i) = false) ∧ ∀ j, E (r j) w = true)) :=
        prob_exists_le hp0 hp1 _ _
    _ ≤ ∑ _k ∈ range k0, (n : ℝ) ^ k0 * (n : ℝ) ^ Fintype.card ι * B := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' : k ≤ k0 := (Finset.mem_range.1 hk).le
        calc _ ≤ ∑ a ∈ (univ : Finset (Fin k → Fin n)), prob p (fun E : Config n =>
                ∃ r ∈ (univ : Finset (ι → Fin n)), ∀ w, w ∉ Set.range a →
                  w ∉ Set.range r → ¬ ((∀ i, E w (a i) = false) ∧ ∀ j, E (r j) w = true)) :=
              prob_exists_le hp0 hp1 _ _
          _ ≤ ∑ _a ∈ (univ : Finset (Fin k → Fin n)), ∑ _r ∈ (univ : Finset (ι → Fin n)), B :=
              Finset.sum_le_sum fun a _ => (prob_exists_le hp0 hp1 _ _).trans
                (Finset.sum_le_sum fun r _ => s099_prob_EA_term hp0 hp1 hk' a r)
          _ = (n : ℝ) ^ k * (n : ℝ) ^ Fintype.card ι * B := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
                nsmul_eq_mul]
              push_cast; ring
          _ ≤ (n : ℝ) ^ k0 * (n : ℝ) ^ Fintype.card ι * B := by
              gcongr
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- The event `E_B` (Lemma 19): disjoint sets of `k₀` points, one per non-central point, with
no arrow between the sets of `a` and `b` whenever `(a, b) ∈ Ab`. -/
def s099EB {ι : Type*} (Ab : Finset (ι × ι)) (k0 : ℕ) {n : ℕ} (E : Config n) : Prop :=
  ∃ s : ι → Fin k0 → Fin n, Function.Injective (fun c : ι × Fin k0 => s c.1 c.2) ∧
    ∀ ab ∈ Ab, ∀ i j, E (s ab.1 i) (s ab.2 j) = false

/-- `Pr(E_B) ≤ n^{m k₀} q^{|Ab| k₀²}`. -/
lemma s099_prob_EB (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ab : Finset (ι × ι)) (k0 n : ℕ) :
    prob p (fun E : Config n => s099EB Ab k0 E) ≤
      (n : ℝ) ^ (k0 * Fintype.card ι) * (1 - p) ^ (Ab.card * (k0 * k0)) := by
  classical
  set T : Finset (ι → Fin k0 → Fin n) :=
    univ.filter fun s => Function.Injective (fun c : ι × Fin k0 => s c.1 c.2)
  calc prob p (fun E : Config n => s099EB Ab k0 E)
      ≤ prob p (fun E : Config n => ∃ s ∈ T, (fun s E =>
          ∀ ab ∈ Ab, ∀ i j, E (s ab.1 i) (s ab.2 j) = false) s E) :=
        prob_mono hp0 hp1 fun E ⟨s, hs, h⟩ =>
          ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ _, hs⟩, h⟩
    _ ≤ ∑ s ∈ T, prob p (fun E : Config n => ∀ ab ∈ Ab, ∀ i j, E (s ab.1 i) (s ab.2 j) = false) :=
        prob_exists_le hp0 hp1 _ _
    _ ≤ ∑ _s ∈ (univ : Finset (ι → Fin k0 → Fin n)), (1 - p) ^ (Ab.card * (k0 * k0)) := by
        refine (Finset.sum_le_sum fun s hs => le_of_eq ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => pow_nonneg (by linarith) _)
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hs
        let φ : (ι × ι) × Fin k0 × Fin k0 → Fin n × Fin n := fun t =>
          (s t.1.1 t.2.1, s t.1.2 t.2.2)
        set K := (Ab ×ˢ (univ : Finset (Fin k0 × Fin k0))).image φ
        have hφ : Set.InjOn φ ↑(Ab ×ˢ (univ : Finset (Fin k0 × Fin k0))) := by
          rintro ⟨⟨a, b⟩, i, j⟩ _ ⟨⟨a', b'⟩, i', j'⟩ _ h
          simp only [φ, Prod.mk.injEq] at h
          have h1 := hs (a₁ := (a, i)) (a₂ := (a', i')) h.1
          have h2 := hs (a₁ := (b, j)) (a₂ := (b', j')) h.2
          simp only [Prod.mk.injEq] at h1 h2
          rw [h1.1, h1.2, h2.1, h2.2]
        have hK : K.card = Ab.card * (k0 * k0) := by
          rw [Finset.card_image_of_injOn hφ, Finset.card_product, Finset.card_univ,
            Fintype.card_prod, Fintype.card_fin]
        rw [prob_eq_pr, ← hK, ← pr_allFalse K]
        refine pr_congr fun x => ?_
        simp only [K, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true,
          forall_exists_index, and_imp, Prod.forall, φ]
        constructor
        · rintro h u v a b i j hab heq
          simp only [Prod.mk.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          exact h a b hab i j
        · intro h a b hab i j
          exact h _ _ a b i j hab rfl
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast; ring

end events

section main

variable {S : Type*} [Fintype S]

/-- A **sink** of a frame with central point `x`: a non-central point `s` that every non-central
point, `s` itself included, sees. -/
def IsSink (RF : S → S → Prop) (x s : S) : Prop := s ≠ x ∧ ∀ y, y ≠ x → RF y s

open Classical in
/-- Lemma 18 in the form used here: in an `ℱ`-partition of a frame outside `E_A`, every cluster
of a non-central point has at least `k₀` points, when `ℱ` has no sink. (A point `w` outside a
small cluster `P_y` with no arrow into it but arrows from one point of every non-central cluster
lies in the cluster of a sink.) -/
lemma s099_EA_or {RF : S → S → Prop} {x : S} (hx : IsCentral RF x)
    (hsink : ∀ s, ¬ IsSink RF x s) {n : ℕ} {E : Config n} {f : Fin n → S}
    (hs : Function.Surjective f) (hf : IsPMorphism (rel E) RF f) (k0 : ℕ) :
    s099EA {y // y ≠ x} k0 E ∨
      ∀ y : {y // y ≠ x}, k0 ≤ (univ.filter fun u => f u = y.val).card := by
  classical
  by_cases hsmall : ∃ y : {y // y ≠ x}, (univ.filter fun u => f u = y.val).card < k0
  · left
    obtain ⟨y, hy⟩ := hsmall
    set P := univ.filter fun u => f u = y.val
    let a : Fin P.card → Fin n := fun i => (P.equivFin.symm i).val
    have hPa : ∀ v, f v = y.val → v ∈ Set.range a := by
      intro v hv
      have hvP : v ∈ P := Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩
      exact ⟨P.equivFin ⟨v, hvP⟩, by simp [a]⟩
    let r : {y // y ≠ x} → Fin n := fun z => Classical.choose (hs z.val)
    have hr : ∀ z, f (r z) = z.val := fun z => Classical.choose_spec (hs z.val)
    refine ⟨P.card, hy, a, r, fun w hwa _ ⟨h1, h2⟩ => ?_⟩
    have hfwy : f w ≠ y.val := fun h => hwa (hPa w h)
    have hfwx : f w ≠ x := by
      intro h
      have : RF (f w) y.val := by rw [h]; exact (hx.2 _).1
      obtain ⟨v, hv, hfv⟩ := hf.back w _ this
      obtain ⟨i, rfl⟩ := hPa v hfv
      have : E w (a i) = true := hv
      rw [h1 i] at this
      exact Bool.false_ne_true this
    refine hsink (f w) ⟨hfwx, fun z hz => ?_⟩
    have := hf.forth (r ⟨z, hz⟩) w (h2 ⟨z, hz⟩)
    rwa [hr] at this
  · right
    push Not at hsmall
    exact hsmall

open Classical in
/-- Lemma 19's configuration: if every cluster of a non-central point has at least `k₀` points,
then `E_B` holds for the absent arrows among the non-central points. -/
lemma s099_EB_of {RF : S → S → Prop} {x : S} {n : ℕ} {E : Config n} {f : Fin n → S}
    (hf : IsPMorphism (rel E) RF f) (k0 : ℕ)
    (hbig : ∀ y : {y // y ≠ x}, k0 ≤ (univ.filter fun u => f u = y.val).card) :
    s099EB ((univ : Finset ({y // y ≠ x} × {y // y ≠ x})).filter fun ab =>
      ¬ RF ab.1.val ab.2.val) k0 E := by
  classical
  let P : {y // y ≠ x} → Finset (Fin n) := fun y => univ.filter fun u => f u = y.val
  let s : {y // y ≠ x} → Fin k0 → Fin n := fun y i =>
    ((P y).equivFin.symm (Fin.castLE (hbig y) i)).val
  have hs : ∀ y i, f (s y i) = y.val := fun y i =>
    (Finset.mem_filter.1 ((P y).equivFin.symm (Fin.castLE (hbig y) i)).property).2
  refine ⟨s, ?_, ?_⟩
  · rintro ⟨y, i⟩ ⟨y', i'⟩ h
    simp only at h
    have hyy : y = y' := Subtype.ext (by rw [← hs y i, ← hs y' i', h])
    subst hyy
    have h2 := (P y).equivFin.symm.injective (Subtype.ext h)
    have h3 : i = i' := Fin.castLE_injective _ h2
    rw [h3]
  · intro ab hab i j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab
    by_contra h
    have h' : rel E (s ab.1 i) (s ab.2 j) := by simpa [rel] using h
    have := hf.forth _ _ h'
    rw [hs, hs] at this
    exact hab this

/-- **S99** (monograph Theorem 4.32, `thm:no-sink`): a finite frame with a central point and at
least one non-central point that has no sink is absent, for every `0 < p < 1`. -/
theorem S099 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {RF : S → S → Prop} {x : S}
    (hx : IsCentral RF x) (hne : ∃ y, y ≠ x) (hsink : ∀ s, ¬ IsSink RF x s) :
    Absent p RF := by
  classical
  set Y := {y // y ≠ x}
  set m := Fintype.card Y
  set Ab : Finset (Y × Y) := univ.filter fun ab => ¬ RF ab.1.val ab.2.val
  -- every non-central point is missed by some non-central point
  have hmiss : ∀ y : Y, ∃ a : Y, ¬ RF a.val y.val := by
    intro y
    by_contra h
    push Not at h
    exact hsink y.val ⟨y.property, fun z hz => h ⟨z, hz⟩⟩
  choose α' hα' using hmiss
  by_cases hcard : Ab.card ≤ m
  · -- the critical case: exactly one missing arrow into every non-central point
    have hsub : (univ : Finset Y).image (fun y => (α' y, y)) ⊆ Ab := by
      intro ab hab
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hab
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hα' y⟩
    have himg : (univ : Finset Y).image (fun y => (α' y, y)) = Ab := by
      refine Finset.eq_of_subset_of_card_le hsub ?_
      rw [Finset.card_image_of_injective _ (fun y y' h => (Prod.mk.inj h).2), Finset.card_univ]
      exact hcard
    let α : S → S := fun s => if h : s ≠ x then (α' ⟨s, h⟩).val else x
    have hαx : ∀ y, y ≠ x → α y ≠ x := by
      intro y hy
      simp only [α, hy, ne_eq, not_false_eq_true, ↓reduceDIte]
      exact (α' ⟨y, hy⟩).property
    have hα : ∀ a b, a ≠ x → b ≠ x → (¬ RF a b ↔ a = α b) := by
      intro a b ha hb
      simp only [α, hb, ne_eq, not_false_eq_true, ↓reduceDIte]
      constructor
      · intro h
        have : ((⟨a, ha⟩ : Y), (⟨b, hb⟩ : Y)) ∈ Ab :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
        rw [← himg] at this
        obtain ⟨y, -, hy⟩ := Finset.mem_image.1 this
        simp only [Prod.mk.injEq] at hy
        obtain ⟨h1, rfl⟩ := hy
        rw [h1]
      · rintro rfl
        exact hα' _
    obtain ⟨y0, hy0⟩ := hne
    obtain ⟨ℓ, hℓ, hZ⟩ := s099_mapsOnto_Zk hx α hαx hα y0 hy0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (S173 hp0 hp1 hℓ)
      (fun n => prob_nonneg hp0.le hp1.le _)
      (fun n => prob_mono hp0.le hp1.le fun E h => MapsOnto.trans h hZ)
  · -- the sparse case: at least `m + 1` missing arrows
    push Not at hcard
    set lam : ℝ := (2 * m + 1) / (2 * m + 2)
    set c := -Real.log (1 - p)
    have hc0 : 0 < c := by
      have : Real.log (1 - p) < 0 := Real.log_neg (by linarith) (by linarith)
      linarith
    have hlam0 : 0 < lam := by positivity
    have hlam1 : lam < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    have hlam : (m : ℝ) + 1 / 2 ≤ (m + 1) * lam := by
      simp only [lam]
      rw [show (2 * (m : ℝ) + 2) = 2 * (m + 1) by ring, mul_div_assoc', mul_comm,
        mul_div_mul_right _ _ (by positivity : ((m : ℝ) + 1) ≠ 0)]
      linarith
    let k0 : ℕ → ℕ := fun n => ⌈lam * Real.log (n : ℝ) / c⌉₊
    have hk0lo : ∀ n : ℕ, lam * Real.log (n : ℝ) / c ≤ k0 n := fun n => Nat.le_ceil _
    have hk0hi : ∀ n : ℕ, (k0 n : ℝ) ≤ lam * Real.log (n : ℝ) / c + 1 := by
      intro n
      have hnn : 0 ≤ lam * Real.log (n : ℝ) / c :=
        div_nonneg (mul_nonneg hlam0.le (Real.log_natCast_nonneg n)) hc0.le
      exact (Nat.ceil_lt_add_one hnn).le
    have hA := s099_tendsto_A hp0 hp1 m hlam0.le hlam1 k0 hk0hi
    have hB := s099_tendsto_B hp0 hp1 m hlam0 hlam k0 hk0lo
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hA.add hB) (Eventually.of_forall fun n => prob_nonneg hp0.le hp1.le _) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    calc prob p (fun E : Config n => MapsOnto (rel E) RF)
        ≤ prob p (fun E : Config n => s099EA Y (k0 n) E ∨ s099EB Ab (k0 n) E) :=
          prob_mono hp0.le hp1.le fun E ⟨f, hs, hf⟩ =>
            (s099_EA_or hx hsink hs hf (k0 n)).imp id fun h => s099_EB_of hf (k0 n) h
      _ ≤ prob p (fun E : Config n => s099EA Y (k0 n) E) +
          prob p (fun E : Config n => s099EB Ab (k0 n) E) := prob_or_le hp0.le hp1.le _ _
      _ ≤ _ := by
          refine add_le_add (s099_prob_EA hp0.le hp1.le Y (k0 n) hn)
            ((s099_prob_EB hp0.le hp1.le Ab (k0 n) n).trans ?_)
          rw [Nat.mul_comm (k0 n) m]
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (Nat.cast_nonneg _) _)
          exact pow_le_pow_of_le_one (by linarith) (by linarith)
            (Nat.mul_le_mul_right _ hcard)

/-- **S99**, with `(2.2)`: `χ_ℱ ∈ ML^as`. -/
theorem S099_chi {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {RF : S → S → Prop} {x : S}
    (hx : IsCentral RF x) (hne : ∃ y, y ≠ x) (hsink : ∀ s, ¬ IsSink RF x s) :
    chi RF ∈ MLas p S :=
  (chi_mem_MLas_iff_absent hp0 hp1.le RF).2 (S099 hp0 hp1 hx hne hsink)

end main

end Modal
