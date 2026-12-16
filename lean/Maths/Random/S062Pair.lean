import Maths.Random.S062Gen

/-!
# S062, part 2: determined configurations, the probabilities of pairs

For a configuration `ω` with forbidden arrows `A ω ⊆ U(ω) × U(ω)`, and a good event `G_ω`
implying that the forbidden arrows are absent and every point outside `U(ω)` meets its
requirements `E_v` (an arrow into, or from, given clusters):

* `s062_pr_pair_le` (the book's Step 1 of Lemma 48/63): `Pr(G_ω ∧ G_ω') ≤ q^{|A ∪ A'|}
  ∏_{v ∉ U ∪ U'} (e₀² + ∑_{r,s} q^{|H_r(v) ∪ H'_s(v)|})`;
* `s062_pr_close_le`: `Pr(G_ω ∧ S' independent) ≤ q^{|A ∪ S'×S'|} e₀^{#(U ∪ S')ᶜ}`, and
  `s062_card_close`: `|A ∪ S'×S'| ≥ |A| + ∑_{u ∈ S' \ S} (i or 2i)` (the book's cost arrows);
* `s062_sum_uniq`: by uniqueness, `∑_{ω' with first set S'} Pr(A ∧ G_ω') ≤ Pr(A ∧ D)`.
-/

namespace Modal.Random

open Finset Modal.S045

variable {n m R : ℕ} {p : ℝ}

/-- The arrows of requirement `r` of the point `v`. -/
def s062H (rq : Fin R → Fin m × Bool) (ω : Fin m → Finset (Fin n)) (v : Fin n) (r : Fin R) :
    Finset (Fin n × Fin n) :=
  if (rq r).2 then {v} ×ˢ ω (rq r).1 else ω (rq r).1 ×ˢ {v}

/-- The requirements of a point outside the configuration. -/
def s062E (rq : Fin R → Fin m × Bool) (ω : Fin m → Finset (Fin n)) (v : Fin n)
    (x : Fin n × Fin n → Bool) : Prop :=
  ∀ r, ∃ i ∈ s062H rq ω v r, x i = true

/-- The probability of the requirements of an outside point. -/
noncomputable def s062e0 (q : ℝ) (s : Fin m → ℕ) (rq : Fin R → Fin m × Bool) : ℝ :=
  ∏ r, (1 - q ^ s (rq r).1)

lemma s062_card_H {s : Fin m → ℕ} {ω : Fin m → Finset (Fin n)} (hω : ω ∈ s062Cfg n s)
    (rq : Fin R → Fin m × Bool) (v : Fin n) (r : Fin R) :
    (s062H rq ω v r).card = s (rq r).1 := by
  unfold s062H
  split_ifs <;> simp [(s062_mem_cfg.1 hω).1]

lemma s062_H_sub (rq : Fin R → Fin m × Bool) (ω : Fin m → Finset (Fin n)) (v : Fin n) (r : Fin R)
    {V : Finset (Fin n)} (hV : s062U ω ⊆ V) :
    s062H rq ω v r ⊆ {v} ×ˢ V ∪ V ×ˢ {v} := by
  intro i hi
  unfold s062H at hi
  have h := s062_sub_U ω (rq r).1
  split_ifs at hi <;> simp only [mem_product, mem_singleton] at hi <;>
    simp only [mem_union, mem_product, mem_singleton]
  · exact Or.inl ⟨hi.1, hV (h hi.2)⟩
  · exact Or.inr ⟨hV (h hi.1), hi.2⟩

lemma s062_H_disj {s : Fin m → ℕ} {ω : Fin m → Finset (Fin n)} (hω : ω ∈ s062Cfg n s)
    {rq : Fin R → Fin m × Bool} (hrq : Function.Injective rq) {v : Fin n} (hv : v ∉ s062U ω)
    {r r' : Fin R} (h : r ≠ r') : Disjoint (s062H rq ω v r) (s062H rq ω v r') := by
  have hd := (s062_mem_cfg.1 hω).2
  have hne : rq r ≠ rq r' := fun e => h (hrq e)
  have hvU : ∀ a, v ∉ ω a := fun a hva => hv (s062_mem_U.2 ⟨a, hva⟩)
  rw [Finset.disjoint_left]
  rintro ⟨a, b⟩ h1 h2
  unfold s062H at h1 h2
  rcases hr : rq r with ⟨a1, b1⟩
  rcases hr' : rq r' with ⟨a2, b2⟩
  rw [hr] at h1 hne
  rw [hr'] at h2 hne
  simp only at h1 h2
  by_cases hab : a1 = a2
  · subst hab
    have hb : b1 ≠ b2 := fun e => hne (by rw [e])
    cases b1 <;> cases b2 <;> simp_all [mem_product]
  · have := hd a1 a2 hab
    cases b1 <;> cases b2 <;> simp only [Bool.false_eq_true, ite_false, ite_true, mem_product,
      mem_singleton] at h1 h2
    · exact Finset.disjoint_left.1 this h1.1 h2.1
    · exact hvU a1 (h2.1 ▸ h1.1)
    · exact hvU a2 (h1.1 ▸ h2.1)
    · exact Finset.disjoint_left.1 this h1.2 h2.2

/-- `Pr(E_v) = e₀` for a point outside. -/
lemma s062_pr_E {s : Fin m → ℕ} {ω : Fin m → Finset (Fin n)} (hω : ω ∈ s062Cfg n s)
    {rq : Fin R → Fin m × Bool} (hrq : Function.Injective rq) {v : Fin n} (hv : v ∉ s062U ω) :
    pr p (s062E rq ω v) = s062e0 (1 - p) s rq := by
  have h := pr_req (p := p) (∅ : Finset (Fin n × Fin n)) (univ : Finset (Fin R)) (s062H rq ω v)
    (fun _ _ => disjoint_empty_left _) fun r _ r' _ hrr => s062_H_disj hω hrq hv hrr
  simp only [notMem_empty, IsEmpty.forall_iff, implies_true, true_and, card_empty, pow_zero,
    one_mul, mem_univ, forall_const] at h
  rw [show s062E rq ω v = fun x => ∀ r, ∃ i ∈ s062H rq ω v r, x i = true from rfl, h, s062e0]
  exact Finset.prod_congr rfl fun r _ => by rw [s062_card_H hω]

lemma s062e0_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (s : Fin m → ℕ)
    (rq : Fin R → Fin m × Bool) : 0 ≤ s062e0 q s rq :=
  Finset.prod_nonneg fun r _ => by have := pow_le_one₀ hq0 hq1 (n := s (rq r).1); linarith

lemma s062e0_le_one {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (s : Fin m → ℕ)
    (rq : Fin R → Fin m × Bool) : s062e0 q s rq ≤ 1 :=
  Finset.prod_le_one₀ (fun r _ => by have := pow_le_one₀ hq0 hq1 (n := s (rq r).1); linarith)
    fun r _ => by have := pow_nonneg hq0 (s (rq r).1); linarith

/-- **One outside point, two configurations**: `Pr(E_v ∧ E'_v) ≤ e₀² + ∑ q^{|H ∪ H'|}`. -/
theorem s062_pr_EE_le (hp : 0 ≤ p) (hp1 : p ≤ 1) {s : Fin m → ℕ}
    {ω ω' : Fin m → Finset (Fin n)} (hω : ω ∈ s062Cfg n s) (hω' : ω' ∈ s062Cfg n s)
    {rq : Fin R → Fin m × Bool} (hrq : Function.Injective rq) {v : Fin n} (hv : v ∉ s062U ω)
    (hv' : v ∉ s062U ω') :
    pr p (fun x => s062E rq ω v x ∧ s062E rq ω' v x) ≤
      s062e0 (1 - p) s rq ^ 2 +
        ∑ rs : Fin R × Fin R, (1 - p) ^ (s062H rq ω v rs.1 ∪ s062H rq ω' v rs.2).card := by
  have e1 := s062_pr_E (p := p) hω hrq hv
  have e2 := s062_pr_E (p := p) hω' hrq hv'
  have h3 := pr_and_add_or (p := p) (s062E rq ω v) (s062E rq ω' v)
  have h4 := pr_add_not (p := p) (fun x => s062E rq ω v x ∨ s062E rq ω' v x)
  have h5 : pr p (fun x => ¬ (s062E rq ω v x ∨ s062E rq ω' v x)) ≤
      ∑ rs : Fin R × Fin R, (1 - p) ^ (s062H rq ω v rs.1 ∪ s062H rq ω' v rs.2).card := by
    calc pr p (fun x => ¬ (s062E rq ω v x ∨ s062E rq ω' v x))
        ≤ pr p (fun x => ∃ rs ∈ (univ : Finset (Fin R × Fin R)),
            ∀ i ∈ s062H rq ω v rs.1 ∪ s062H rq ω' v rs.2, x i = false) := by
          refine pr_mono hp hp1 fun x hx => ?_
          simp only [s062E, not_or, not_forall, not_exists, not_and] at hx
          obtain ⟨⟨r, hr⟩, ⟨r', hr'⟩⟩ := hx
          refine ⟨(r, r'), mem_univ _, fun i hi => ?_⟩
          rcases mem_union.1 hi with hi | hi
          · simpa using hr i hi
          · simpa using hr' i hi
      _ ≤ ∑ rs ∈ (univ : Finset (Fin R × Fin R)),
            pr p (fun x => ∀ i ∈ s062H rq ω v rs.1 ∪ s062H rq ω' v rs.2, x i = false) :=
          pr_exists_le hp hp1 _ _
      _ = _ := Finset.sum_congr rfl fun rs _ => pr_allFalse _
  have h6 : 2 * s062e0 (1 - p) s rq - 1 ≤ s062e0 (1 - p) s rq ^ 2 := by
    nlinarith [sq_nonneg (s062e0 (1 - p) s rq - 1)]
  linarith

/-- The arrows at `v` (from `v` into `V`, or from `V` to `v`). -/
def s062KK (V : Finset (Fin n)) (v : Fin n) : Finset (Fin n × Fin n) := {v} ×ˢ V ∪ V ×ˢ {v}

lemma s062_KK_disj {V : Finset (Fin n)} {v w : Fin n} (hv : v ∉ V) (hw : w ∉ V) (h : v ≠ w) :
    Disjoint (s062KK V v) (s062KK V w) := by
  rw [Finset.disjoint_left]
  rintro ⟨a, b⟩ h1 h2
  simp only [s062KK, mem_union, mem_product, mem_singleton] at h1 h2
  rcases h1 with ⟨e1, h1⟩ | ⟨h1, e1⟩ <;> rcases h2 with ⟨e2, h2⟩ | ⟨h2, e2⟩
  · exact h (e1.symm.trans e2)
  · exact hw (e2 ▸ h1)
  · exact hv (e1 ▸ h2)
  · exact h (e1.symm.trans e2)

lemma s062_KK_disj_A {V : Finset (Fin n)} {K : Finset (Fin n × Fin n)} (hK : K ⊆ V ×ˢ V)
    {v : Fin n} (hv : v ∉ V) : Disjoint K (s062KK V v) := by
  rw [Finset.disjoint_left]
  rintro ⟨a, b⟩ h1 h2
  have := hK h1
  simp only [s062KK, mem_union, mem_product, mem_singleton] at h2 this
  rcases h2 with ⟨rfl, -⟩ | ⟨-, rfl⟩
  · exact hv this.1
  · exact hv this.2

lemma s062_dep_E (rq : Fin R → Fin m × Bool) (ω : Fin m → Finset (Fin n)) (v : Fin n)
    {V : Finset (Fin n)} (hV : s062U ω ⊆ V) :
    DependsOn (s062E rq ω v) ↑(s062KK V v) := by
  have := DependsOn.forall_finset (univ : Finset (Fin R))
    (fun r x => ∃ i ∈ s062H rq ω v r, x i = true) (fun r => ↑(s062H rq ω v r))
    fun r _ => dep_someTrue _
  refine fun x y hxy => ?_
  have h := (this.mono (by
    intro i hi
    simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_univ, exists_true_left] at hi
    obtain ⟨r, hr⟩ := hi
    exact Finset.mem_coe.2 (s062_H_sub rq ω v r hV hr))) x y hxy
  simpa [s062E] using h

/-- **Step 1 for two configurations**: keep the forbidden arrows of both and the requirements
of the points outside both. -/
theorem s062_pr_pair_le (hp : 0 ≤ p) (hp1 : p ≤ 1) {s : Fin m → ℕ}
    {ω ω' : Fin m → Finset (Fin n)} (hω : ω ∈ s062Cfg n s) (hω' : ω' ∈ s062Cfg n s)
    {rq : Fin R → Fin m × Bool} (hrq : Function.Injective rq)
    {A : (Fin m → Finset (Fin n)) → Finset (Fin n × Fin n)}
    (hAU : A ω ⊆ s062U ω ×ˢ s062U ω) (hAU' : A ω' ⊆ s062U ω' ×ˢ s062U ω')
    {G G' : (Fin n × Fin n → Bool) → Prop}
    (hGA : ∀ x, G x → ∀ i ∈ A ω, x i = false) (hGE : ∀ x, G x → ∀ v ∉ s062U ω, s062E rq ω v x)
    (hGA' : ∀ x, G' x → ∀ i ∈ A ω', x i = false)
    (hGE' : ∀ x, G' x → ∀ v ∉ s062U ω', s062E rq ω' v x) :
    pr p (fun x => G x ∧ G' x) ≤
      (1 - p) ^ (A ω ∪ A ω').card *
        ∏ v ∈ univ \ (s062U ω ∪ s062U ω'),
          (s062e0 (1 - p) s rq ^ 2 +
            ∑ rs : Fin R × Fin R, (1 - p) ^ (s062H rq ω v rs.1 ∪ s062H rq ω' v rs.2).card) := by
  classical
  set V := s062U ω ∪ s062U ω'
  set Vc := univ \ V
  have hVc : ∀ v ∈ Vc, v ∉ V := fun v hv => (mem_sdiff.1 hv).2
  have hmono : pr p (fun x => G x ∧ G' x) ≤
      pr p (fun x => (∀ i ∈ A ω ∪ A ω', x i = false) ∧
        ∀ v ∈ Vc, s062E rq ω v x ∧ s062E rq ω' v x) := by
    refine pr_mono hp hp1 fun x ⟨hg, hg'⟩ => ⟨fun i hi => ?_, fun v hv => ⟨hGE x hg v ?_,
      hGE' x hg' v ?_⟩⟩
    · rcases mem_union.1 hi with hi | hi
      · exact hGA x hg i hi
      · exact hGA' x hg' i hi
    · exact fun h => hVc v hv (mem_union_left _ h)
    · exact fun h => hVc v hv (mem_union_right _ h)
  refine hmono.trans ?_
  have hdep1 : ∀ v ∈ Vc, DependsOn (fun x => s062E rq ω v x ∧ s062E rq ω' v x) ↑(s062KK V v) :=
    fun v _ => ((s062_dep_E (V := V) rq ω v subset_union_left).and
      (s062_dep_E (V := V) rq ω' v subset_union_right)).mono (by simp)
  have hdep := DependsOn.forall_finset Vc (fun v x => s062E rq ω v x ∧ s062E rq ω' v x)
    (fun v => ↑(s062KK V v)) hdep1
  have hAV : A ω ∪ A ω' ⊆ V ×ˢ V := by
    intro i hi
    rcases mem_union.1 hi with hi | hi
    · have := hAU hi; simp only [mem_product] at this ⊢
      exact ⟨mem_union_left _ this.1, mem_union_left _ this.2⟩
    · have := hAU' hi; simp only [mem_product] at this ⊢
      exact ⟨mem_union_right _ this.1, mem_union_right _ this.2⟩
  rw [pr_and (dep_allFalse _) hdep, pr_allFalse, pr_forall_finset Vc
    (fun v x => s062E rq ω v x ∧ s062E rq ω' v x) (fun v => ↑(s062KK V v)) hdep1
    (fun v hv w hw h => Finset.disjoint_coe.2 (s062_KK_disj (hVc v hv) (hVc w hw) h))]
  · refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun v _ => pr_nonneg hp hp1 _)
      fun v hv => s062_pr_EE_le hp hp1 hω hω' hrq (fun h => hVc v hv (mem_union_left _ h))
        (fun h => hVc v hv (mem_union_right _ h))) (pow_nonneg (by linarith) _)
  · exact Set.disjoint_iUnion₂_right.2 fun v hv =>
      Finset.disjoint_coe.2 (s062_KK_disj_A hAV (hVc v hv))

/-- **One configuration and an independent set** `S'`. -/
theorem s062_pr_close_le (hp : 0 ≤ p) (hp1 : p ≤ 1) {s : Fin m → ℕ}
    {ω : Fin m → Finset (Fin n)} (hω : ω ∈ s062Cfg n s)
    {rq : Fin R → Fin m × Bool} (hrq : Function.Injective rq)
    {A : Finset (Fin n × Fin n)} (hAU : A ⊆ s062U ω ×ˢ s062U ω)
    {G : (Fin n × Fin n → Bool) → Prop}
    (hGA : ∀ x, G x → ∀ i ∈ A, x i = false) (hGE : ∀ x, G x → ∀ v ∉ s062U ω, s062E rq ω v x)
    (S' : Finset (Fin n)) :
    pr p (fun x => G x ∧ Ind S' x) ≤
      (1 - p) ^ (A ∪ S' ×ˢ S').card * s062e0 (1 - p) s rq ^ (univ \ (s062U ω ∪ S')).card := by
  classical
  set V := s062U ω ∪ S'
  set Vc := univ \ V
  have hVc : ∀ v ∈ Vc, v ∉ V := fun v hv => (mem_sdiff.1 hv).2
  have hmono : pr p (fun x => G x ∧ Ind S' x) ≤
      pr p (fun x => (∀ i ∈ A ∪ S' ×ˢ S', x i = false) ∧ ∀ v ∈ Vc, s062E rq ω v x) := by
    refine pr_mono hp hp1 fun x ⟨hg, hI⟩ => ⟨fun i hi => ?_, fun v hv => hGE x hg v ?_⟩
    · rcases mem_union.1 hi with hi | hi
      · exact hGA x hg i hi
      · exact hI i hi
    · exact fun h => hVc v hv (mem_union_left _ h)
  refine hmono.trans (le_of_eq ?_)
  have hdep1 : ∀ v ∈ Vc, DependsOn (s062E rq ω v) ↑(s062KK V v) :=
    fun v _ => s062_dep_E (V := V) rq ω v subset_union_left
  have hdep := DependsOn.forall_finset Vc (fun v x => s062E rq ω v x)
    (fun v => ↑(s062KK V v)) hdep1
  have hAV : A ∪ S' ×ˢ S' ⊆ V ×ˢ V := by
    intro i hi
    rcases mem_union.1 hi with hi | hi
    · have := hAU hi; simp only [mem_product] at this ⊢
      exact ⟨mem_union_left _ this.1, mem_union_left _ this.2⟩
    · simp only [mem_product] at hi ⊢
      exact ⟨mem_union_right _ hi.1, mem_union_right _ hi.2⟩
  rw [pr_and (dep_allFalse _) hdep, pr_allFalse, pr_forall_finset Vc
    (fun v x => s062E rq ω v x) (fun v => ↑(s062KK V v)) hdep1
    (fun v hv w hw h => Finset.disjoint_coe.2 (s062_KK_disj (hVc v hv) (hVc w hw) h))]
  · rw [Finset.prod_congr rfl fun v hv => s062_pr_E hω hrq
      (fun h => hVc v hv (mem_union_left _ h)), Finset.prod_const]
  · exact Set.disjoint_iUnion₂_right.2 fun v hv =>
      Finset.disjoint_coe.2 (s062_KK_disj_A hAV (hVc v hv))

/-- **The cost arrows**: `|A ∪ S'×S'| ≥ |A| + ∑_{u ∈ S' \ S} c(u)` with `c(u) = i` for `u ∈ U`
and `2i` otherwise (`i = |S ∩ S'|`), when an arrow between a point `u ∉ S` and a point of `S`
is never forbidden in both directions, and in neither direction when `u ∉ U`. -/
theorem s062_card_close {A : Finset (Fin n × Fin n)} {S U S' : Finset (Fin n)}
    (hcl : ∀ u, u ∉ S → ∀ w ∈ S, (u ∉ U → (u, w) ∉ A ∧ (w, u) ∉ A) ∧
      ((u, w) ∉ A ∨ (w, u) ∉ A)) :
    A.card + ∑ u ∈ S' \ S, (if u ∈ U then (S ∩ S').card else 2 * (S ∩ S').card) ≤
      (A ∪ S' ×ˢ S').card := by
  classical
  set I := S ∩ S'
  set D : Fin n → Finset (Fin n × Fin n) := fun u => ({u} ×ˢ I ∪ I ×ˢ {u}) \ A
  have hDsub : (S' \ S).biUnion D ⊆ (S' ×ˢ S') \ A := by
    intro i hi
    obtain ⟨u, hu, hi⟩ := mem_biUnion.1 hi
    simp only [D, mem_sdiff, mem_union, mem_product, mem_singleton, I, mem_inter] at hi hu ⊢
    refine ⟨?_, hi.2⟩
    rcases hi.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1]; exact ⟨hu.1, h2.2⟩
    · rw [h2]; exact ⟨h1.2, hu.1⟩
  have hDdisj : ∀ u ∈ S' \ S, ∀ u' ∈ S' \ S, u ≠ u' → Disjoint (D u) (D u') := by
    intro u hu u' hu' huu
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [D, mem_sdiff, mem_union, mem_product, mem_singleton, I, mem_inter] at h1 h2 hu hu'
    rcases h1.1 with ⟨e1, h1'⟩ | ⟨h1', e1⟩ <;> rcases h2.1 with ⟨e2, h2'⟩ | ⟨h2', e2⟩
    · exact huu (e1.symm.trans e2)
    · exact hu'.2 (e2 ▸ h1'.1)
    · exact hu.2 (e1 ▸ h2'.1)
    · exact huu (e1.symm.trans e2)
  have hDcard : ∀ u ∈ S' \ S, (if u ∈ U then I.card else 2 * I.card) ≤ (D u).card := by
    intro u hu
    have huS : u ∉ S := (mem_sdiff.1 hu).2
    have hI : ∀ w ∈ I, w ∈ S := fun w hw => (mem_inter.1 hw).1
    split_ifs with hU
    · -- an injection `I → D u`
      let f : Fin n → Fin n × Fin n := fun w => if (u, w) ∉ A then (u, w) else (w, u)
      have hf : ∀ w ∈ I, f w ∈ D u := by
        intro w hw
        by_cases h : (u, w) ∈ A
        · have hfw : f w = (w, u) := by simp [f, h]
          rw [hfw]
          simp only [D, mem_sdiff, mem_union, mem_product, mem_singleton]
          exact ⟨Or.inr ⟨hw, trivial⟩, (hcl u huS w (hI w hw)).2.resolve_left (not_not.2 h)⟩
        · have hfw : f w = (u, w) := by simp [f, h]
          rw [hfw]
          simp only [D, mem_sdiff, mem_union, mem_product, mem_singleton]
          exact ⟨Or.inl ⟨trivial, hw⟩, h⟩
      have hinj : Set.InjOn f ↑I := by
        intro w hw w' hw' h
        have hwS := hI w hw
        have hw'S := hI w' hw'
        by_cases h1 : (u, w) ∈ A <;> by_cases h2 : (u, w') ∈ A <;>
          simp only [f, h1, h2, not_true_eq_false, not_false_eq_true, ite_true, ite_false,
            Prod.mk.injEq] at h
        · exact h.1
        · exact absurd (h.1 ▸ hwS) huS
        · exact absurd (h.2 ▸ hwS) huS
        · exact h.2
      calc I.card = (I.image f).card := (card_image_of_injOn hinj).symm
        _ ≤ (D u).card := card_le_card fun i hi => by
            obtain ⟨w, hw, rfl⟩ := mem_image.1 hi; exact hf w hw
    · have h1 : ({u} ×ˢ I ∪ I ×ˢ {u}) \ A = {u} ×ˢ I ∪ I ×ˢ {u} := by
        refine sdiff_eq_self_of_disjoint (Finset.disjoint_left.2 fun i hi hA => ?_)
        simp only [mem_union, mem_product, mem_singleton] at hi
        rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact (hcl u huS i.2 (hI _ h2)).1 hU |>.1 (by rw [← h1]; exact hA)
        · exact (hcl u huS i.1 (hI _ h1)).1 hU |>.2 (by rw [← h2]; exact hA)
      have h2 : Disjoint ({u} ×ˢ I) (I ×ˢ {u}) := by
        rw [Finset.disjoint_left]
        rintro ⟨a, b⟩ ha hb
        simp only [mem_product, mem_singleton] at ha hb
        exact huS (ha.1 ▸ hI a hb.1)
      simp only [D]
      rw [h1, card_union_of_disjoint h2, card_product, card_product, card_singleton]
      omega
  calc A.card + ∑ u ∈ S' \ S, (if u ∈ U then I.card else 2 * I.card)
      ≤ A.card + ∑ u ∈ S' \ S, (D u).card := by gcongr with u hu; exact hDcard u hu
    _ = A.card + ((S' \ S).biUnion D).card := by rw [card_biUnion hDdisj]
    _ ≤ A.card + ((S' ×ˢ S') \ A).card := by gcongr
    _ = (A ∪ S' ×ˢ S').card := by
        rw [← card_union_of_disjoint disjoint_sdiff, union_sdiff_self_eq_union]

/-- **Uniqueness**: if at most one `B_j` holds, and each implies `D`,
`∑_j Pr(A ∧ B_j) ≤ Pr(A ∧ D)`. -/
theorem s062_sum_uniq {ι : Type*} (hp : 0 ≤ p) (hp1 : p ≤ 1) (J : Finset ι)
    (A D : (Fin n × Fin n → Bool) → Prop) (B : ι → (Fin n × Fin n → Bool) → Prop)
    (huniq : ∀ x, ∀ j ∈ J, ∀ j' ∈ J, B j x → B j' x → j = j') (hD : ∀ x, ∀ j ∈ J, B j x → D x) :
    ∑ j ∈ J, pr p (fun x => A x ∧ B j x) ≤ pr p (fun x => A x ∧ D x) := by
  classical
  simp_rw [← ex_ind]
  rw [← ex_sum]
  refine ex_mono hp hp1 fun x => ?_
  by_cases h : ∃ j ∈ J, A x ∧ B j x
  · obtain ⟨j, hj, hA, hB⟩ := h
    rw [Finset.sum_eq_single j]
    · simp [ind, hA, hB, hD x j hj hB]
    · intro j' hj' hne
      simp only [ind]
      split_ifs with h'
      · exact absurd (huniq x j' hj' j hj h'.2 hB) hne
      · rfl
    · intro h'; exact absurd hj h'
  · push Not at h
    rw [Finset.sum_eq_zero fun j hj => by
      have := h j hj
      simp only [ind]
      split_ifs with h'
      · exact absurd h'.2 (this h'.1)
      · rfl]
    exact ind_nonneg _ _

end Modal.Random
