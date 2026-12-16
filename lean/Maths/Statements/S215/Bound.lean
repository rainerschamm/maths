import Maths.Statements.S215.Structure
import Maths.Statements.S217.Bound
import Maths.Random.S215Sum

/-!
# S215(b): the first-moment bound

By S215(a), if `τ*` is realised at `r`, then with `D` the points of type `d₁`, `P` the successors of
`r` of colour `1` and `W₀` the set `W` of (a4), the event `Ev D P r W₀` holds (`realises_Ev`):

* the `I = s² + 2s + 1 + sm + 2m + m²` prescribed arrows inside `D ∪ P ∪ {r}` ((a1), (a2) and
  `P ⊆ succ(r)`);
* no point of `W₀` receives an arrow from `D ∪ P ∪ {r}`;
* every other point `v` outside `D ∪ P ∪ {r}` receives an arrow from `D ∪ P ∪ {r}` (it is not in
  `W`), and either `r ↛ v` (and then the arrow comes from `D ∪ P`), or `r → v`, `v` sees `D` (a3)
  and `v` sees `{r} ∪ P ∪ W₀` (a4). (The condition (a3) for the points of `P` is dropped.)

At `p = 1/2` its probability is at most `X^I (X^{s+m+1})^w c(w)^{n-s-1-m-w}` (`pr_Ev_le`); the
union bound over `(D, r, P, W₀)` is the sum `s215Tot n` of `Maths/Random/S215Sum.lean`
(`S215b_bound`), which tends to `0`. So `φ* ∈ ML^as` at `p = 1/2` (`S215b`).

This differs from the book's proof only in bookkeeping: the book conditions on the arrows out of
`D ∪ P ∪ {r}` and takes an expectation over the number `j` of successors of `r` and `w = |W|`; here
the union bound runs over the set `W₀ = W` itself, which gives the exact sum over `w`.
-/

namespace Modal.S215

open Modal.Random Finset Modal.S217

variable {n : ℕ}

/-- The points outside `D ∪ P ∪ {r}`. -/
def Vs (D P : Finset (Fin n)) (r : Fin n) : Finset (Fin n) := univ \ (D ∪ P ∪ {r})

/-- The prescribed arrows inside `D ∪ P ∪ {r}`, in eight groups. -/
def preX (D P : Finset (Fin n)) (r : Fin n) (x : Fin n × Fin n → Bool) : Prop :=
  (∀ i ∈ D ×ˢ D, x i = false) ∧ (∀ i ∈ ({r} : Finset _) ×ˢ D, x i = false) ∧
  (∀ i ∈ D ×ˢ ({r} : Finset _), x i = false) ∧ (∀ i ∈ ({(r, r)} : Finset _), x i = false) ∧
  (∀ i ∈ ({r} : Finset _) ×ˢ P, x i = true) ∧ (∀ i ∈ D ×ˢ P, x i = false) ∧
  (∀ i ∈ P ×ˢ P, x i = false) ∧ (∀ i ∈ P ×ˢ ({r} : Finset _), x i = false)

/-- `v` receives no arrow from `D ∪ P ∪ {r}`. -/
def wX (D P : Finset (Fin n)) (r v : Fin n) (x : Fin n × Fin n → Bool) : Prop :=
  ∀ i ∈ (D ∪ P ∪ {r}) ×ˢ ({v} : Finset _), x i = false

/-- The condition on a point `v ∉ W₀` outside `D ∪ P ∪ {r}`. -/
def gX (D P W₀ : Finset (Fin n)) (r v : Fin n) (x : Fin n × Fin n → Bool) : Prop :=
  ((∀ i ∈ ({(r, v)} : Finset _), x i = false) ∧
      (∃ i ∈ (D ∪ P) ×ˢ ({v} : Finset _), x i = true)) ∨
    ((∀ i ∈ ({(r, v)} : Finset _), x i = true) ∧ (∃ i ∈ ({v} : Finset _) ×ˢ D, x i = true) ∧
      (∃ i ∈ ({v} : Finset _) ×ˢ (({r} : Finset _) ∪ P ∪ W₀), x i = true))

/-- The event for `(D, r, P, W₀)`. -/
def Ev (D P W₀ : Finset (Fin n)) (r : Fin n) (x : Fin n × Fin n → Bool) : Prop :=
  preX D P r x ∧ (∀ v ∈ W₀, wX D P r v x) ∧ ∀ v ∈ Vs D P r \ W₀, gX D P W₀ r v x

/-- By S215(a): a realisation of `τ*` gives some `Ev D P W₀ r`. -/
theorem realises_Ev (E : Config n) (h : ∃ V : ℕ → Set (Fin n), ∃ w, Sat (rel E) V tauStar w) :
    ∃ D ∈ (univ : Finset (Finset (Fin n))).filter Finset.Nonempty, ∃ r ∈ Dᶜ,
      ∃ P ∈ ((univ \ (D ∪ {r})).powerset).filter Finset.Nonempty,
        ∃ W₀ ∈ (Vs D P r).powerset, Ev D P W₀ r (fun i => E i.1 i.2) := by
  classical
  obtain ⟨V, r, hr⟩ := h
  obtain ⟨hDne, hPne, hrD, hrP, hDP, ha1, ha1', hloop, ha2, ha2', ha2'', ha3, ha4⟩ :=
    S215a (R := rel E) hr
  set D : Finset (Fin n) := univ.filter fun u => Sat (rel E) V gD1 u with hDdef
  set P : Finset (Fin n) := univ.filter fun u => rel E r u ∧ col V u with hPdef
  set W₀ : Finset (Fin n) := univ.filter fun q =>
    q ∉ D ∧ q ∉ P ∧ q ≠ r ∧ (∀ u ∈ D, ¬ rel E u q) ∧ (∀ u ∈ P, ¬ rel E u q) ∧ ¬ rel E r q
    with hWdef
  have hmD : ∀ u, u ∈ D ↔ Sat (rel E) V gD1 u := fun u => by simp [D]
  have hmP : ∀ u, u ∈ P ↔ rel E r u ∧ col V u := fun u => by simp [P]
  have hf : ∀ {a b : Fin n}, ¬ rel E a b → E a b = false := fun h => by simpa [rel] using h
  have hmW : ∀ q, q ∈ W₀ ↔ q ∉ D ∧ q ∉ P ∧ q ≠ r ∧ (∀ u ∈ D, ¬ rel E u q) ∧
      (∀ u ∈ P, ¬ rel E u q) ∧ ¬ rel E r q := fun q => by simp [W₀]
  have hrD' : r ∉ D := fun h => hrD ((hmD r).1 h)
  have hrP' : r ∉ P := fun h => hrP ((hmP r).1 h)
  have hDP' : ∀ u ∈ D, u ∉ P := fun u hu hP => hDP u ((hmD u).1 hu) ((hmP u).1 hP)
  refine ⟨D, ?_, r, ?_, P, ?_, W₀, ?_, ?_, ?_, ?_⟩
  · obtain ⟨u, hu⟩ := hDne
    simpa using ⟨u, (hmD u).2 hu⟩
  · simpa using hrD'
  · simp only [mem_filter, mem_powerset]
    refine ⟨fun u hu => ?_, ?_⟩
    · simp only [mem_sdiff, mem_univ, mem_union, mem_singleton, true_and, not_or]
      exact ⟨fun h => hDP' u h hu, fun h => hrP' (h ▸ hu)⟩
    · obtain ⟨u, hu⟩ := hPne
      exact ⟨u, (hmP u).2 hu⟩
  · simp only [mem_powerset]
    intro q hq
    obtain ⟨h1, h2, h3, -⟩ := (hmW q).1 hq
    simp only [Vs, mem_sdiff, mem_univ, mem_union, mem_singleton, true_and, not_or]
    exact ⟨⟨h1, h2⟩, h3⟩
  -- the prescribed arrows
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨a, b⟩ hi
      obtain ⟨ha, hb⟩ := mem_product.1 hi
      exact hf (ha1 a ((hmD a).1 ha) b ((hmD b).1 hb))
    · rintro ⟨a, b⟩ hi
      obtain ⟨ha, hb⟩ := mem_product.1 hi
      obtain rfl : a = r := mem_singleton.1 ha
      exact hf (ha1' b ((hmD b).1 hb)).1
    · rintro ⟨a, b⟩ hi
      obtain ⟨ha, hb⟩ := mem_product.1 hi
      obtain rfl : b = r := mem_singleton.1 hb
      exact hf (ha1' a ((hmD a).1 ha)).2
    · intro i hi
      obtain rfl := mem_singleton.1 hi
      exact hf hloop
    · rintro ⟨a, b⟩ hi
      obtain ⟨ha, hb⟩ := mem_product.1 hi
      obtain rfl : a = r := mem_singleton.1 ha
      exact ((hmP b).1 hb).1
    · rintro ⟨a, b⟩ hi
      obtain ⟨ha, hb⟩ := mem_product.1 hi
      exact hf (ha2 a ((hmD a).1 ha) b ((hmP b).1 hb))
    · rintro ⟨a, b⟩ hi
      obtain ⟨ha, hb⟩ := mem_product.1 hi
      exact hf (ha2' a ((hmP a).1 ha) b ((hmP b).1 hb))
    · rintro ⟨a, b⟩ hi
      obtain ⟨ha, hb⟩ := mem_product.1 hi
      obtain rfl : b = r := mem_singleton.1 hb
      exact hf (ha2'' a ((hmP a).1 ha))
  -- the points of `W₀`
  · intro v hv
    obtain ⟨-, -, -, hD, hP, hr'⟩ := (hmW v).1 hv
    rintro ⟨a, b⟩ hi
    obtain ⟨ha, hb⟩ := mem_product.1 hi
    obtain rfl : b = v := mem_singleton.1 hb
    simp only [mem_union, mem_singleton] at ha
    rcases ha with (ha | ha) | rfl
    · exact hf (hD a ha)
    · exact hf (hP a ha)
    · exact hf hr'
  -- the other points
  · intro v hv
    simp only [Vs, mem_sdiff, mem_univ, mem_union, mem_singleton, true_and, not_or] at hv
    obtain ⟨⟨⟨hvD, hvP⟩, hvr⟩, hvW⟩ := hv
    by_cases hrv : E r v = true
    · right
      refine ⟨fun i hi => by rw [mem_singleton.1 hi]; exact hrv, ?_, ?_⟩
      · obtain ⟨u, hu, hvu⟩ := ha3 v hrv
        exact ⟨(v, u), mem_product.2 ⟨mem_singleton_self v, (hmD u).2 hu⟩, hvu⟩
      · have hvP' : v ∉ {u | rel E r u ∧ col V u} := fun h => hvP ((hmP v).2 h)
        rcases ha4 v hrv hvP' with h | ⟨q, hq, hvq⟩ | ⟨q, hq, hvq⟩
        · exact ⟨(v, r), mem_product.2 ⟨mem_singleton_self v, by simp⟩, h⟩
        · exact ⟨(v, q), mem_product.2 ⟨mem_singleton_self v, by simp [(hmP q).2 hq]⟩, hvq⟩
        · obtain ⟨hq1, hq2, hq3, hq4, hq5, hq6⟩ := hq
          have hqW : q ∈ W₀ := (hmW q).2 ⟨fun h => hq1 ((hmD q).1 h), fun h => hq2 ((hmP q).1 h),
            hq3, fun u hu => hq4 u ((hmD u).1 hu), fun u hu => hq5 u ((hmP u).1 hu), hq6⟩
          exact ⟨(v, q), mem_product.2 ⟨mem_singleton_self v, by simp [hqW]⟩, hvq⟩
    · left
      refine ⟨fun i hi => by rw [mem_singleton.1 hi]; simpa using hrv, ?_⟩
      by_contra hno
      push Not at hno
      apply hvW
      refine (hmW v).2 ⟨hvD, hvP, hvr, fun u hu h => ?_, fun u hu h => ?_, hrv⟩
      · have := hno (u, v) (mem_product.2 ⟨mem_union_left _ hu, mem_singleton_self v⟩)
        simp_all [rel]
      · have := hno (u, v) (mem_product.2 ⟨mem_union_right _ hu, mem_singleton_self v⟩)
        simp_all [rel]

/-! ## The probability of `Ev` at `p = 1/2` -/

section prob

lemma s215_pr_or_le {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : (ι → Bool) → Prop) :
    pr (1 / 2) (fun x => A x ∨ B x) ≤ pr (1 / 2) A + pr (1 / 2) B := by
  classical
  unfold pr
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have hw : 0 ≤ wt (1 / 2 : ℝ) x :=
    prod_nonneg fun i _ => af_nonneg (by norm_num) (by norm_num) _
  split_ifs <;> first | linarith | (exfalso; tauto)

lemma s215_pr_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (A : (ι → Bool) → Prop) :
    0 ≤ pr (1 / 2) A := by
  classical
  unfold pr
  refine sum_nonneg fun x _ => ?_
  have hw : 0 ≤ wt (1 / 2 : ℝ) x :=
    prod_nonneg fun i _ => af_nonneg (by norm_num) (by norm_num) _
  split_ifs <;> linarith

lemma s215_dep_or {ι : Type*} {A B : (ι → Bool) → Prop} {K K' : Set ι}
    (hA : Modal.Random.DependsOn A K) (hB : Modal.Random.DependsOn B K') :
    Modal.Random.DependsOn (fun x => A x ∨ B x) (K ∪ K') := fun x y hxy =>
  or_congr (hA x y fun i hi => hxy i (Or.inl hi)) (hB x y fun i hi => hxy i (Or.inr hi))

/-- Disjointness of sets of arrows. -/
macro "disj215" : tactic => `(tactic| (
  rw [Set.disjoint_left]
  rintro ⟨a, b⟩ h1 h2
  simp only [Set.mem_union, Finset.coe_union, Finset.coe_product, Finset.coe_singleton,
    Finset.coe_insert, Set.mem_prod, Set.mem_singleton_iff, Finset.mem_coe, Finset.mem_product,
    Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, Prod.mk.injEq,
    Set.mem_ofPred_eq] at h1 h2
  aesop))

variable {D P W₀ : Finset (Fin n)} {r : Fin n}

lemma s215_card_src (hrD : r ∉ D) (hrP : r ∉ P) (hDP : ∀ u ∈ D, u ∉ P) :
    (D ∪ P ∪ {r}).card = D.card + P.card + 1 := by
  rw [card_union_of_disjoint, card_union_of_disjoint, card_singleton]
  · exact disjoint_left.2 hDP
  · rw [disjoint_singleton_right, mem_union, not_or]; exact ⟨hrD, hrP⟩

/-- The prescribed arrows have the probability `X^I`. -/
lemma pr_preX (hrD : r ∉ D) (hrP : r ∉ P) (hDP : ∀ u ∈ D, u ∉ P) :
    pr (1 / 2) (preX D P r) = (1 / 2 : ℝ) ^ (D.card ^ 2 + 2 * D.card + 1 + D.card * P.card +
      2 * P.card + P.card ^ 2) := by
  unfold preX
  rw [pr_and (dep_allEq _ _) ((dep_allEq _ _).and ((dep_allEq _ _).and ((dep_allEq _ _).and
    ((dep_allEq _ _).and ((dep_allEq _ _).and ((dep_allEq _ _).and (dep_allEq _ _)))))))
    (by disj215)]
  rw [pr_and (dep_allEq _ _) ((dep_allEq _ _).and ((dep_allEq _ _).and ((dep_allEq _ _).and
    ((dep_allEq _ _).and ((dep_allEq _ _).and (dep_allEq _ _)))))) (by disj215)]
  rw [pr_and (dep_allEq _ _) ((dep_allEq _ _).and ((dep_allEq _ _).and ((dep_allEq _ _).and
    ((dep_allEq _ _).and (dep_allEq _ _))))) (by disj215)]
  rw [pr_and (dep_allEq _ _) ((dep_allEq _ _).and ((dep_allEq _ _).and ((dep_allEq _ _).and
    (dep_allEq _ _)))) (by disj215)]
  rw [pr_and (dep_allEq _ _) ((dep_allEq _ _).and ((dep_allEq _ _).and (dep_allEq _ _)))
    (by disj215)]
  rw [pr_and (dep_allEq _ _) ((dep_allEq _ _).and (dep_allEq _ _)) (by disj215)]
  rw [pr_and (dep_allEq _ _) (dep_allEq _ _) (by disj215)]
  rw [pr_allFalse, pr_allFalse, pr_allFalse, pr_allFalse, pr_allTrue, pr_allFalse, pr_allFalse,
    pr_allFalse]
  simp only [card_product, card_singleton]
  norm_num
  ring

/-- The arrows that concern a point `v` outside `D ∪ P ∪ {r}`. -/
def Lv (D P : Finset (Fin n)) (r v : Fin n) : Set (Fin n × Fin n) :=
  {i | (i.1 ∈ D ∪ P ∪ {r} ∧ i.2 = v) ∨ i.1 = v}

lemma Lv_disjoint {v v' : Fin n} (hv : v ∉ D ∪ P ∪ {r}) (hv' : v' ∉ D ∪ P ∪ {r}) (hvv : v ≠ v') :
    Disjoint (Lv D P r v) (Lv D P r v') := by
  rw [Set.disjoint_left]
  rintro ⟨a, b⟩ h1 h2
  simp only [Lv, Set.mem_ofPred_eq] at h1 h2
  rcases h1 with ⟨ha, rfl⟩ | rfl <;> rcases h2 with ⟨ha', rfl⟩ | rfl
  · exact hvv rfl
  · exact hv' ha
  · exact hv ha'
  · exact hvv rfl

lemma dep_wX (v : Fin n) : Modal.Random.DependsOn (wX D P r v) (Lv D P r v) :=
  (dep_allEq _ _).mono fun i hi => by
    simp only [coe_product, coe_singleton, Set.mem_prod, mem_coe, Set.mem_singleton_iff] at hi
    exact Or.inl hi

lemma dep_gX (v : Fin n) : Modal.Random.DependsOn (gX D P W₀ r v) (Lv D P r v) :=
  (s215_dep_or ((dep_allEq _ _).and (dep_someTrue _))
    ((dep_allEq _ _).and ((dep_someTrue _).and (dep_someTrue _)))).mono fun i hi => by
    simp only [Set.mem_union, coe_product, coe_singleton, Set.mem_prod, mem_coe,
      Set.mem_singleton_iff, mem_union, mem_singleton] at hi
    simp only [Lv, Set.mem_ofPred_eq, mem_union, mem_singleton]
    rcases i with ⟨a, b⟩
    simp only [Prod.mk.injEq] at hi ⊢
    tauto

lemma pr_wX (hrD : r ∉ D) (hrP : r ∉ P) (hDP : ∀ u ∈ D, u ∉ P) (v : Fin n) :
    pr (1 / 2) (wX D P r v) = ((1 / 2 : ℝ) ^ (D.card + P.card + 1)) := by
  unfold wX
  rw [pr_allFalse, card_product, card_singleton, mul_one, s215_card_src hrD hrP hDP]
  norm_num

lemma pr_gX_le (hrD : r ∉ D) (hrP : r ∉ P) (hDP : ∀ u ∈ D, u ∉ P) (hW : W₀ ⊆ Vs D P r)
    {v : Fin n} (hv : v ∈ Vs D P r) :
    pr (1 / 2) (gX D P W₀ r v) ≤ Modal.Random.s215c D.card P.card W₀.card := by
  have hv' : v ∉ D ∧ v ∉ P ∧ v ≠ r := by
    simp only [Vs, mem_sdiff, mem_univ, mem_union, mem_singleton, true_and, not_or] at hv
    exact ⟨hv.1.1, hv.1.2, hv.2⟩
  obtain ⟨hvD, hvP, hvr⟩ := hv'
  have hWD : ∀ u ∈ W₀, u ∉ D ∧ u ∉ P ∧ u ≠ r := by
    intro u hu
    have := hW hu
    simp only [Vs, mem_sdiff, mem_univ, mem_union, mem_singleton, true_and, not_or] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  unfold gX
  refine (s215_pr_or_le _ _).trans (le_of_eq ?_)
  rw [pr_and (dep_allEq _ _) (dep_someTrue _) (by disj215),
    pr_and (dep_allEq _ _) ((dep_someTrue _).and (dep_someTrue _)) (by disj215),
    pr_and (dep_someTrue _) (dep_someTrue _) (by disj215)]
  rw [pr_allFalse, pr_allTrue, pr_someTrue, pr_someTrue, pr_someTrue]
  have h1 : ((D ∪ P) ×ˢ ({v} : Finset (Fin n))).card = D.card + P.card := by
    rw [card_product, card_singleton, mul_one, card_union_of_disjoint (disjoint_left.2 hDP)]
  have h2 : (({v} : Finset (Fin n)) ×ˢ (({r} : Finset _) ∪ P ∪ W₀)).card =
      1 + P.card + W₀.card := by
    rw [card_product, card_singleton, one_mul, card_union_of_disjoint, card_union_of_disjoint,
      card_singleton]
    · rw [disjoint_singleton_left]; exact hrP
    · rw [disjoint_left]
      intro u hu huW
      simp only [mem_union, mem_singleton] at hu
      rcases hu with rfl | hu
      · exact (hWD u huW).2.2 rfl
      · exact (hWD u huW).2.1 hu
  rw [h1, h2]
  simp only [card_product, card_singleton, one_mul, Modal.Random.s215c]
  norm_num
  ring

/-- **The probability of `Ev`**: at most `X^I (X^{s+m+1})^w c(w)^{n-s-1-m-w}`. -/
lemma pr_Ev_le (hrD : r ∉ D) (hrP : r ∉ P) (hDP : ∀ u ∈ D, u ∉ P) (hW : W₀ ⊆ Vs D P r) :
    pr (1 / 2) (Ev D P W₀ r) ≤ (1 / 2 : ℝ) ^ (D.card ^ 2 + 2 * D.card + 1 + D.card * P.card +
      2 * P.card + P.card ^ 2) * ((1 / 2 : ℝ) ^ (D.card + P.card + 1)) ^ W₀.card *
      Modal.Random.s215c D.card P.card W₀.card ^ (n - D.card - 1 - P.card - W₀.card) := by
  classical
  have hVs : ∀ v ∈ Vs D P r, v ∉ D ∪ P ∪ {r} := fun v hv => (mem_sdiff.1 hv).2
  have hdepA := DependsOn.forall_finset W₀ (fun v => wX D P r v) (fun v => Lv D P r v)
    fun v _ => dep_wX v
  have hdepB := DependsOn.forall_finset (Vs D P r \ W₀) (fun v => gX D P W₀ r v)
    (fun v => Lv D P r v) fun v _ => dep_gX v
  have hdepPre : Modal.Random.DependsOn (preX D P r) ↑((D ∪ P ∪ {r}) ×ˢ (D ∪ P ∪ {r})) :=
    ((dep_allEq _ _).and ((dep_allEq _ _).and ((dep_allEq _ _).and ((dep_allEq _ _).and
      ((dep_allEq _ _).and ((dep_allEq _ _).and ((dep_allEq _ _).and
      (dep_allEq _ _)))))))).mono fun i hi => by
      rcases i with ⟨a, b⟩
      simp only [Set.mem_union, coe_product, coe_singleton, Set.mem_prod, mem_coe,
        Set.mem_singleton_iff, mem_union, mem_singleton, Prod.mk.injEq] at hi ⊢
      aesop
  unfold Ev
  rw [pr_and hdepPre (hdepA.and hdepB) ?_, pr_and hdepA hdepB ?_]
  · rw [pr_preX hrD hrP hDP, pr_forall_finset W₀ _ _ (fun v _ => dep_wX v) ?_,
      pr_forall_finset _ _ _ (fun v _ => dep_gX v) ?_]
    · rw [prod_congr rfl fun v _ => pr_wX hrD hrP hDP v, prod_const]
      have hB : ∏ v ∈ Vs D P r \ W₀, pr (1 / 2) (gX D P W₀ r v) ≤
          Modal.Random.s215c D.card P.card W₀.card ^ (n - D.card - 1 - P.card - W₀.card) := by
        have hcard : (Vs D P r \ W₀).card = n - D.card - 1 - P.card - W₀.card := by
          rw [card_sdiff_of_subset hW, Vs, card_sdiff_of_subset (subset_univ _), card_univ,
            Fintype.card_fin, s215_card_src hrD hrP hDP]
          omega
        rw [← hcard, ← prod_const]
        exact Finset.prod_le_prod₀ (fun v _ => s215_pr_nonneg _)
          fun v hv => pr_gX_le hrD hrP hDP hW (mem_sdiff.1 hv).1
      have h0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (D.card ^ 2 + 2 * D.card + 1 + D.card * P.card +
          2 * P.card + P.card ^ 2) * ((1 / 2 : ℝ) ^ (D.card + P.card + 1)) ^ W₀.card := by
        positivity
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left hB h0
    · intro v hv v' hv' hvv
      exact Lv_disjoint (hVs v (mem_sdiff.1 hv).1) (hVs v' (mem_sdiff.1 hv').1) hvv
    · intro v hv v' hv' hvv
      exact Lv_disjoint (hVs v (hW hv)) (hVs v' (hW hv')) hvv
  · refine Set.disjoint_iUnion₂_left.2 fun v hv => Set.disjoint_iUnion₂_right.2 fun v' hv' => ?_
    exact Lv_disjoint (hVs v (hW hv)) (hVs v' (mem_sdiff.1 hv').1)
      fun h => (mem_sdiff.1 hv').2 (h ▸ hv)
  · rw [Set.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [coe_product, Set.mem_prod, mem_coe] at h1
    simp only [Set.mem_union, Set.mem_iUnion, Lv, Set.mem_ofPred_eq, exists_prop] at h2
    rcases h2 with ⟨v, hv, h⟩ | ⟨v, hv, h⟩
    · rcases h with ⟨-, rfl⟩ | rfl
      · exact hVs b (hW hv) h1.2
      · exact hVs a (hW hv) h1.1
    · rcases h with ⟨-, rfl⟩ | rfl
      · exact hVs b (mem_sdiff.1 hv).1 h1.2
      · exact hVs a (mem_sdiff.1 hv).1 h1.1

end prob

/-! ## The union bound -/

/-- A sum over the non-empty subsets of `Y` of a function of the size. -/
lemma s215_sum_nonempty {α : Type*} (Y : Finset α) (f : ℕ → ℝ) :
    ∑ A ∈ Y.powerset.filter Finset.Nonempty, f A.card =
      ∑ k ∈ range (Y.card + 1), (Y.card.choose k : ℝ) * (if k = 0 then 0 else f k) := by
  classical
  rw [sum_filter]
  have : ∀ A ∈ Y.powerset, (if A.Nonempty then f A.card else 0) =
      (fun k => if k = 0 then 0 else f k) A.card := by
    intro A _
    by_cases h : A.Nonempty
    · simp [h, card_ne_zero.2 h]
    · simp [not_nonempty_iff_eq_empty.1 h]
  rw [sum_congr rfl this, sum_powerset_apply_card (fun k => if k = 0 then 0 else f k)]
  simp [nsmul_eq_mul]

/-- The bound for one `(D, r, P, W₀)`. -/
noncomputable def bnd (n s m w : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (s ^ 2 + 2 * s + 1 + s * m + 2 * m + m ^ 2) * ((1 / 2 : ℝ) ^ (s + m + 1)) ^ w *
    Modal.Random.s215c s m w ^ (n - s - 1 - m - w)

lemma bnd_nonneg (n s m w : ℕ) : 0 ≤ bnd n s m w := by
  unfold bnd; have := Modal.Random.s215c_nonneg s m w; positivity

/-- **S215(b)**, the union bound: the probability that `𝒢_n` has a valuation and a point of type
`τ*` is at most the sum `s215Tot n`. -/
theorem S215b_bound (n : ℕ) :
    prob (1 / 2) (fun E : Config n => ∃ V : ℕ → Set (Fin n), ∃ w, Sat (rel E) V tauStar w) ≤
      Modal.Random.s215Tot n := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set S1 := (univ : Finset (Finset (Fin n))).filter Finset.Nonempty
  set S3 := fun (D : Finset (Fin n)) (r : Fin n) =>
    ((univ \ (D ∪ {r})).powerset).filter Finset.Nonempty
  -- the probability of one event
  have hone : ∀ D ∈ S1, ∀ r ∈ Dᶜ, ∀ P ∈ S3 D r, ∀ W₀ ∈ (Vs D P r).powerset,
      prob (1 / 2) (fun E : Config n => Ev D P W₀ r (fun i => E i.1 i.2)) ≤
        bnd n D.card P.card W₀.card := by
    intro D _ r hr P hP W₀ hW
    have hrD : r ∉ D := by simpa using hr
    simp only [S3, mem_filter, mem_powerset] at hP
    have hP' : ∀ u ∈ P, u ∉ D ∧ u ≠ r := fun u hu => by
      have := hP.1 hu
      simp only [mem_sdiff, mem_univ, mem_union, mem_singleton, true_and, not_or] at this
      exact this
    rw [prob_eq_pr]
    exact pr_Ev_le hrD (fun h => (hP' r h).2 rfl) (fun u hu hu' => (hP' u hu').1 hu)
      (mem_powerset.1 hW)
  -- the inner sums
  have hW : ∀ D ∈ S1, ∀ r ∈ Dᶜ, ∀ P ∈ S3 D r,
      ∑ W₀ ∈ (Vs D P r).powerset, bnd n D.card P.card W₀.card =
        (1 / 2 : ℝ) ^ (D.card ^ 2 + 2 * D.card + 1 + D.card * P.card + 2 * P.card + P.card ^ 2) *
          Modal.Random.s215S n D.card P.card := by
    intro D _ r hr P hP
    have hrD : r ∉ D := by simpa using hr
    simp only [S3, mem_filter, mem_powerset] at hP
    have hP' : ∀ u ∈ P, u ∉ D ∧ u ≠ r := fun u hu => by
      have := hP.1 hu
      simp only [mem_sdiff, mem_univ, mem_union, mem_singleton, true_and, not_or] at this
      exact this
    have hcard : (Vs D P r).card = n - D.card - 1 - P.card := by
      rw [Vs, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
        s215_card_src hrD (fun h => (hP' r h).2 rfl) (fun u hu hu' => (hP' u hu').1 hu)]
      omega
    rw [sum_powerset_apply_card (fun w => bnd n D.card P.card w), hcard, Modal.Random.s215S,
      mul_sum]
    refine sum_congr rfl fun w _ => ?_
    rw [nsmul_eq_mul, bnd]
    ring
  have hY : ∀ D : Finset (Fin n), ∀ r ∈ Dᶜ, (univ \ (D ∪ {r})).card = n - D.card - 1 := by
    intro D r hr
    have hrD : r ∉ D := by simpa using hr
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_union_of_disjoint
      (disjoint_singleton_right.2 hrD), card_singleton]
    omega
  -- the function of `(s, m)`
  set G : ℕ → ℕ → ℝ := fun s m => if m = 0 then 0 else
    (1 / 2 : ℝ) ^ (s ^ 2 + 2 * s + 1 + s * m + 2 * m + m ^ 2) * Modal.Random.s215S n s m with hG
  set H : ℕ → ℝ := fun s => ((n - s : ℕ) : ℝ) *
    ∑ m ∈ range (n - s - 1 + 1), ((n - s - 1).choose m : ℝ) * G s m with hH
  calc prob (1 / 2) (fun E : Config n => ∃ V : ℕ → Set (Fin n), ∃ w, Sat (rel E) V tauStar w)
      ≤ prob (1 / 2) (fun E : Config n => ∃ D ∈ S1, ∃ r ∈ Dᶜ, ∃ P ∈ S3 D r,
          ∃ W₀ ∈ (Vs D P r).powerset, Ev D P W₀ r (fun i => E i.1 i.2)) :=
        prob_mono hp hp1 fun E h => realises_Ev E h
    _ ≤ ∑ D ∈ S1, ∑ r ∈ Dᶜ, ∑ P ∈ S3 D r, ∑ W₀ ∈ (Vs D P r).powerset,
          prob (1 / 2) (fun E : Config n => Ev D P W₀ r (fun i => E i.1 i.2)) := by
        refine (prob_exists_le hp hp1 _ _).trans (sum_le_sum fun D _ => ?_)
        refine (prob_exists_le hp hp1 _ _).trans (sum_le_sum fun r _ => ?_)
        refine (prob_exists_le hp hp1 _ _).trans (sum_le_sum fun P _ => ?_)
        exact prob_exists_le hp hp1 _ _
    _ ≤ ∑ D ∈ S1, ∑ r ∈ Dᶜ, ∑ P ∈ S3 D r, ∑ W₀ ∈ (Vs D P r).powerset,
          bnd n D.card P.card W₀.card := by
        refine sum_le_sum fun D hD => sum_le_sum fun r hr => sum_le_sum fun P hP =>
          sum_le_sum fun W₀ hW₀ => hone D hD r hr P hP W₀ hW₀
    _ = ∑ D ∈ S1, ∑ r ∈ Dᶜ, ∑ P ∈ S3 D r, G D.card P.card := by
        refine sum_congr rfl fun D hD => sum_congr rfl fun r hr => sum_congr rfl fun P hP => ?_
        rw [hW D hD r hr P hP]
        have : P.card ≠ 0 := by
          simp only [S3, mem_filter] at hP; exact card_ne_zero.2 hP.2
        simp [G, this]
    _ = ∑ D ∈ S1, H D.card := by
        refine sum_congr rfl fun D _ => ?_
        have : ∀ r ∈ Dᶜ, ∑ P ∈ S3 D r, G D.card P.card =
            ∑ m ∈ range (n - D.card - 1 + 1), ((n - D.card - 1).choose m : ℝ) * G D.card m := by
          intro r hr
          rw [s215_sum_nonempty, hY D r hr]
          refine sum_congr rfl fun m _ => ?_
          by_cases hm : m = 0 <;> simp [hm, G]
        rw [sum_congr rfl this, sum_const, card_compl, Fintype.card_fin, nsmul_eq_mul, hH]
    _ = ∑ s ∈ range (n + 1), (n.choose s : ℝ) * (if s = 0 then 0 else H s) := by
        rw [show S1 = (univ : Finset (Fin n)).powerset.filter Finset.Nonempty by
          simp [S1, powerset_univ], s215_sum_nonempty, card_univ, Fintype.card_fin]
    _ ≤ Modal.Random.s215Tot n := by
        unfold Modal.Random.s215Tot Modal.Random.s215F
        refine sum_le_sum fun s _ => ?_
        by_cases hs : s = 0
        · simp only [hs, ↓reduceIte, mul_zero]
          exact sum_nonneg fun m _ => Modal.Random.s215T_nonneg n 0 m
        simp only [hs, ↓reduceIte, hH]
        rw [mul_sum, mul_sum]
        refine (sum_le_sum_of_subset_of_nonneg
          (fun m hm => by simp only [mem_range] at hm ⊢; omega) ?_).trans
          (le_of_eq (sum_congr rfl fun m _ => ?_))
        · intro m _ _
          simp only [G]
          split_ifs
          · simp
          · have := Modal.Random.s215S_nonneg n s m; positivity
        · simp only [Modal.Random.s215T, G, hs, false_or]
          split_ifs <;> ring

/-- **S215(b)**: the type `τ*` is almost surely not realised, so **`φ* ∈ ML^as` at `p = 1/2`**
(corollary (1)). -/
theorem S215b : phiStar ∈ MLas (1 / 2) ℕ := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  refine mem_MLas_of_lower hp hp1 (fun n => 1 - Modal.Random.s215Tot n) ?_ fun n => ?_
  · simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub Modal.Random.s215_tot_tendsto_zero
  · have hsplit := prob_add_not (p := (1 / 2 : ℝ))
      (fun E : Config n => ∃ V : ℕ → Set (Fin n), ∃ w, Sat (rel E) V tauStar w)
    have hle := S215b_bound n
    have heq : Pn (1 / 2) n phiStar = prob (1 / 2) (fun E : Config n =>
        ¬ ∃ V : ℕ → Set (Fin n), ∃ w, Sat (rel E) V tauStar w) := by
      unfold Pn
      congr 1
      funext E
      simp [ValidOn, phiStar]
    rw [heq]
    linarith

/-- The probability that `τ*` is realised tends to `0` (S215(b) as stated). -/
theorem S215b_tendsto : Filter.Tendsto (fun n => prob (1 / 2) (fun E : Config n =>
    ∃ V : ℕ → Set (Fin n), ∃ w, Sat (rel E) V tauStar w)) Filter.atTop (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    Modal.Random.s215_tot_tendsto_zero (fun n => prob_nonneg (by norm_num) (by norm_num) _)
    S215b_bound

end Modal.S215
