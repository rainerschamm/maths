import Maths.Random.S209Sum
import Maths.Random.S236Types
import Maths.Statements.S217.Bound
import Maths.Statements.S096
import Maths.Statements.S005

/-!
# S209 (monograph Theorem 12.6 = chapter 12, `thm:critical-type`): the critical type `T₂`

Source: `thesis/statements/209-a-critical-type.md` and the monograph, chapter 12. `p = 1/2`.

Types are those of `Maths/Random/S236Types.lean` (one variable `x`, colour `1` = `true` where `x`
holds; a 1-type is (colour, set of the colours of the successors), and so on). Put

  `g₀ = (0,{0,1})`, `g₁ = (1,{0,1})`, `d₁ = (1,{0})`,
  `A = (0,{g₀,g₁,d₁})`, `B = (1,{g₀,g₁})`, `T₂ = (1,{A,B})`   (`typeT2`),

and `φ_{T₂} = ¬T̂₂` (`phiT2`), which holds at a point iff the point does not have the type `T₂`.

## Statements

* **(a)** `S209a`: on any frame, if `r` has the type `T₂` and `D` is the set of the points of
  type `d₁`, then `D ≠ ∅`, no arrow inside `D`, no arrow between `r` and `D` in either direction,
  `r ∉ D`, and no successor `v` of `r` without an arrow into `D` receives an arrow from `D`.
  (The book restricts the last clause to `v ∉ D ∪ {r}`; it holds for every `v`.)
* **(b)** `S209b`: `Pr(some point of 𝒢_n has the type T₂ under some valuation) ≤ ∑_{s=1}^n e_s(n)`,
  `e_s(n) = C(n,s)(n-s) 2^{-s²-2s} (1 - 2^{-s-1}(1-2^{-s}))^{n-s-1}` (`s209e`), with the exact
  probability `prob_Fev209` of the event of (a) for one pair `(D, r)`.
* **(c)** `S209c`: the exceptional set `s071Exc` has density `0`, and the probability of (b)
  tends to `0` along the sizes outside it.
* **(d)** `S209d_MLd`: `φ_{T₂} ∈ ML^d`; `S209d_MLasA`: `φ_{T₂} ∈ ML^as_A` for `A` the complement
  of `s071Exc`. `S209d_K5`: `K₅` (central `x`, loop at `y₁`, `y₂` without arrows to non-central
  points; `Maths/Statements/S005.lean`) realises `T₂` at `y₁` under the valuation true at
  `y₁, y₂`, has a central point and no kernel; hence `φ_{T₂} ∉ ML^r` (`S209d_notMem_MLr`).

## Differences from the book

* (c): the exceptional set is `s071Exc` of Corollary 72 (`Maths/Random/S071Dens.lean`), the sizes
  with `(n/(k2^{k+1}) - 1)² < 27 ln k/k` for some `k ≥ 1`, i.e. `θ_k = n2^{-k}/k` within
  `2√(27 ln k/k) ≈ 10.4 √(ln k/k)` of `2`, instead of the book's `W` (`8 √(ln k/k)`). Both have
  density `0`, which is all that (d) uses. The route: `e_s ≤ e · T₁(n,s)` for `4^s ≥ n`, where
  `T₁` is the term of Theorem 71 (`s209_large`), and `e_s ≤ K/n` for `4^s ≤ n` (`s209_small`);
  then `s071_part1_le`. The book's estimate (c) with `g(θ)` and the constant along
  `n_k = ⌈2.8 k 2^k⌉` (rate `C e^{-0.05k}`) are **not** verified, nor `ML^as_A` for `A = {n_k}`.
* (d): "`φ_{T₂} ∉ ML^r ⊕ κ`" is verified only as far as `κ` is not involved: `K₅` validates `ML^r`,
  has no kernel and refutes `φ_{T₂}`; that a frame without a kernel validates `κ` (Proposition
  205(b)) is not formalised, since `κ` is not defined in Lean.
* The corollary (frames realising `T₂` are not present; the seven-point class) is not formalised.
-/

namespace Modal.S209

open Modal.S236 Modal.Random Finset Filter Topology

/-! ## The types -/

/-- `g₀`: colour 0, sees both colours. -/
def g0 : T1 := (false, {false, true})
/-- `g₁`: colour 1, sees both colours. -/
def g1 : T1 := (true, {false, true})
/-- `d₁`: colour 1, sees only colour 0. -/
def d1 : T1 := (true, {false})
/-- `A = (0, {g₀, g₁, d₁})`. -/
def tA : T2 := (false, {g0, g1, d1})
/-- `B = (1, {g₀, g₁})`. -/
def tB : T2 := (true, {g0, g1})
/-- `T₂ = (1, {A, B})`. -/
def typeT2 : T3 := (true, {tA, tB})

/-- `φ_{T₂}`: "this point does not have the type `T₂`". -/
noncomputable def phiT2 : Formula ℕ := Formula.neg (hat3 typeT2)

lemma t1of_tA : t1of tA ≠ d1 := by decide
lemma t1of_tB : t1of tB ≠ d1 := by decide
lemma t1of_typeT2 : t1of typeT2 ≠ d1 := by decide

/-! ## (a) The structure lemma -/

section s209structure

variable {W : Type*} {R : W → W → Prop} {V : ℕ → Set W}

lemma succ_cases {r : W} (hr : tp3 R V r = typeT2) {v : W} (hv : R r v) :
    tp2 R V v = tA ∨ tp2 R V v = tB := by
  have : tp2 R V v ∈ (tp3 R V r).2 := (mem_tp3 r _).2 ⟨v, hv, rfl⟩
  rw [hr] at this
  simpa [typeT2] using this

lemma col_of_d1 {u : W} (hu : tp1 R V u = d1) : col V u = true := by
  rw [← tp1_fst (R := R), hu]; rfl

lemma succ_of_d1 {u w : W} (hu : tp1 R V u = d1) (huw : R u w) : col V w = false := by
  have : col V w ∈ (tp1 R V u).2 := (mem_tp1 u _).2 ⟨w, huw, rfl⟩
  rw [hu] at this
  simpa [d1] using this

lemma d1_succ_of_A {v : W} (hv : tp2 R V v = tA) : ∃ w, R v w ∧ tp1 R V w = d1 := by
  have : d1 ∈ (tp2 R V v).2 := by rw [hv]; simp [tA]
  exact (mem_tp2 v d1).1 this

lemma col_of_B {v : W} (hv : tp2 R V v = tB) : col V v = true := by
  have : (tp2 R V v).1 = col V v := rfl
  rw [← this, hv]; rfl

/-- **S209(a)**, the structure lemma. -/
theorem S209a {r : W} (hr : tp3 R V r = typeT2) :
    (∃ u, tp1 R V u = d1) ∧
    (∀ u v, tp1 R V u = d1 → tp1 R V v = d1 → ¬ R u v) ∧
    (∀ u, tp1 R V u = d1 → ¬ R r u ∧ ¬ R u r) ∧
    tp1 R V r ≠ d1 ∧
    (∀ v, R r v → (∀ u, tp1 R V u = d1 → ¬ R v u) → ∀ u, tp1 R V u = d1 → ¬ R u v) := by
  have hcolr : col V r = true := by
    have : (tp3 R V r).1 = col V r := rfl
    rw [← this, hr]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have : tA ∈ (tp3 R V r).2 := by rw [hr]; simp [typeT2]
    obtain ⟨v, -, hv⟩ := (mem_tp3 r tA).1 this
    obtain ⟨w, -, hw⟩ := d1_succ_of_A hv
    exact ⟨w, hw⟩
  · intro u v hu hv huv
    have := succ_of_d1 hu huv
    rw [col_of_d1 hv] at this
    exact Bool.noConfusion this
  · intro u hu
    refine ⟨fun hru => ?_, fun hur => ?_⟩
    · have h1 : t1of (tp2 R V u) = tp1 R V u := t1of_tp2 u
      rcases succ_cases hr hru with h | h
      · rw [h, hu] at h1; exact t1of_tA h1
      · rw [h, hu] at h1; exact t1of_tB h1
    · have := succ_of_d1 hu hur
      rw [hcolr] at this
      exact Bool.noConfusion this
  · intro h
    have h1 : t1of (tp3 R V r) = tp1 R V r := t1of_tp3 r
    rw [hr, h] at h1
    exact t1of_typeT2 h1
  · intro v hrv hno u hu huv
    rcases succ_cases hr hrv with h | h
    · obtain ⟨w, hvw, hw⟩ := d1_succ_of_A h
      exact hno w hw hvw
    · have := succ_of_d1 hu huv
      rw [col_of_B h] at this
      exact Bool.noConfusion this

end s209structure

/-! ## (b) The event and its probability -/

variable {n : ℕ}

/-- `v` is bad for `(D, r)`: `r → v`, no arrow from `v` into `D`, some arrow from `D` to `v`. -/
def Bad (D : Finset (Fin n)) (r : Fin n) (E : Config n) (v : Fin n) : Prop :=
  E r v = true ∧ (∀ u ∈ D, E v u = false) ∧ ∃ u ∈ D, E u v = true

/-- The event `E_{D,r}` of the proof of (b). -/
def Fev (D : Finset (Fin n)) (r : Fin n) (E : Config n) : Prop :=
  (∀ u ∈ D, ∀ v ∈ D, E u v = false) ∧ (∀ u ∈ D, E r u = false ∧ E u r = false) ∧
  ∀ v, v ∉ D → v ≠ r → ¬ Bad D r E v

/-- Realising `T₂`. -/
def RealisesT2 (E : Config n) : Prop := ∃ V : ℕ → Set (Fin n), ∃ w, tp3 (rel E) V w = typeT2

/-- By (a), a realisation of `T₂` gives some `E_{D,r}`. -/
theorem realises_Fev (E : Config n) (h : RealisesT2 E) :
    ∃ D : Finset (Fin n), ∃ r, D.Nonempty ∧ r ∉ D ∧ Fev D r E := by
  classical
  obtain ⟨V, r, hr⟩ := h
  obtain ⟨hne, hind, hrD, hrd, hbad⟩ := S209a (R := rel E) hr
  set D : Finset (Fin n) := univ.filter fun u => tp1 (rel E) V u = d1
  have hmem : ∀ u, u ∈ D ↔ tp1 (rel E) V u = d1 := fun u => by simp [D]
  have hf : ∀ {u v : Fin n}, ¬ rel E u v → E u v = false := fun h => by simpa [rel] using h
  refine ⟨D, r, ?_, fun h => hrd ((hmem r).1 h), ?_, ?_, ?_⟩
  · obtain ⟨u, hu⟩ := hne; exact ⟨u, (hmem u).2 hu⟩
  · intro u hu v hv; exact hf (hind u v ((hmem u).1 hu) ((hmem v).1 hv))
  · intro u hu; exact ⟨hf (hrD u ((hmem u).1 hu)).1, hf (hrD u ((hmem u).1 hu)).2⟩
  · rintro v - - ⟨hrv, hnoD, ⟨u, hu, huv⟩⟩
    refine hbad v hrv (fun u' hu' hvu' => ?_) u ((hmem u).1 hu) huv
    have := hnoD u' ((hmem u').2 hu')
    simp [rel, this] at hvu'

variable (D : Finset (Fin n)) (r : Fin n)

/-- The arrows that decide whether `v` is bad. -/
def Kv (v : Fin n) : Finset (Fin n × Fin n) := {(r, v)} ∪ ({v} ×ˢ D) ∪ (D ×ˢ {v})

/-- `v` is bad, as an event on the arrows. -/
def badX (v : Fin n) (x : Fin n × Fin n → Bool) : Prop :=
  (∀ i ∈ ({(r, v)} : Finset _), x i = true) ∧ (∀ i ∈ {v} ×ˢ D, x i = false) ∧
    (∃ i ∈ D ×ˢ {v}, x i = true)

/-- The prescribed arrows. -/
def preX (x : Fin n × Fin n → Bool) : Prop :=
  (∀ i ∈ D ×ˢ D, x i = false) ∧ (∀ i ∈ ({r} : Finset _) ×ˢ D, x i = false) ∧
    (∀ i ∈ D ×ˢ ({r} : Finset _), x i = false)

/-- The points that can be bad. -/
def Rest : Finset (Fin n) := univ \ (D ∪ {r})

variable {D r}

lemma Fev_imp (x : Fin n × Fin n → Bool) (h : Fev D r (fun u v => x (u, v))) :
    preX D r x ∧ ∀ v ∈ Rest D r, ¬ badX D r v x := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rintro ⟨u, v⟩ hi
    obtain ⟨hu, hv⟩ := Finset.mem_product.1 hi
    exact h1 u hu v hv
  · rintro ⟨u, v⟩ hi
    obtain ⟨hu, hv⟩ := Finset.mem_product.1 hi
    simp only [Finset.mem_singleton] at hu
    subst hu; exact (h2 v hv).1
  · rintro ⟨u, v⟩ hi
    obtain ⟨hu, hv⟩ := Finset.mem_product.1 hi
    simp only [Finset.mem_singleton] at hv
    subst hv; exact (h2 u hu).2
  · intro v hv hbad
    simp only [Rest, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_singleton, not_or] at hv
    obtain ⟨b1, b2, b3⟩ := hbad
    refine h3 v hv.1 hv.2 ⟨b1 _ (Finset.mem_singleton_self _),
      fun u hu => b2 _ (Finset.mem_product.2 ⟨Finset.mem_singleton_self _, hu⟩), ?_⟩
    obtain ⟨⟨u, w⟩, hi, hx⟩ := b3
    obtain ⟨hu, hw⟩ := Finset.mem_product.1 hi
    simp only [Finset.mem_singleton] at hu hw
    subst hw
    exact ⟨u, hu, hx⟩

/-- Disjointness of sets of arrows, from the positions of `r` and the points `v`. -/
macro "s209_disj_tac" : tactic => `(tactic| (
  rw [Set.disjoint_left]
  rintro ⟨u, w⟩ h1 h2
  simp only [Set.mem_union, Finset.coe_union, Finset.mem_coe, Finset.mem_product,
    Finset.mem_insert, Finset.mem_singleton, Set.mem_iUnion, Prod.mk.injEq, Modal.S209.Kv,
    Modal.S209.Rest, Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ, true_and, not_or,
    exists_prop] at h1 h2
  aesop))

open Modal.S217 in
lemma pr_badX (hr : r ∉ D) {v : Fin n} (hv : v ∈ Rest D r) :
    pr (1 / 2) (badX D r v) = 1 / 2 * (1 / 2) ^ D.card * (1 - (1 / 2) ^ D.card) := by
  simp only [Rest, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
    Finset.mem_singleton, not_or] at hv
  obtain ⟨hvD, hvr⟩ := hv
  unfold badX
  rw [pr_and (dep_allEq _ _) ((dep_allEq _ _).and (dep_someTrue _)) (by s209_disj_tac)]
  rw [pr_and (dep_allEq _ _) (dep_someTrue _) (by s209_disj_tac)]
  rw [pr_allTrue, pr_allFalse, pr_someTrue]
  simp only [Finset.card_singleton, Finset.card_product, one_mul, mul_one]
  ring

open Modal.S217 in
/-- **The probability of `E_{D,r}`** at `p = 1/2`:
`2^{-s²-2s} (1 - 2^{-s-1}(1 - 2^{-s}))^{n-s-1}`. -/
lemma pr_Fev (hr : r ∉ D) :
    pr (1 / 2) (fun x => preX D r x ∧ ∀ v ∈ Rest D r, ¬ badX D r v x) =
      (1 / 2) ^ (D.card ^ 2 + 2 * D.card) *
        (1 - (1 / 2) ^ (D.card + 1) * (1 - (1 / 2) ^ D.card)) ^ (n - D.card - 1) := by
  classical
  have hdepB : ∀ v ∈ Rest D r, Modal.Random.DependsOn (fun x => ¬ badX D r v x)
      ↑(Kv D r v) := fun v _ =>
    ((dep_allEq _ _).and ((dep_allEq _ _).and (dep_someTrue _))).not.mono
      (by intro i hi; simp only [Kv, Finset.coe_union, Set.mem_union] at hi ⊢; tauto)
  have hdepNB := DependsOn.forall_finset (Rest D r) (fun v x => ¬ badX D r v x)
    (fun v => ↑(Kv D r v)) hdepB
  have hNB : pr (1 / 2) (fun x => ∀ v ∈ Rest D r, ¬ badX D r v x) =
      (1 - (1 / 2) ^ (D.card + 1) * (1 - (1 / 2) ^ D.card)) ^ (n - D.card - 1) := by
    rw [pr_forall_finset _ _ _ hdepB (fun v hv v' hv' hvv' => by
      simp only [Rest, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_singleton, not_or] at hv hv'
      s209_disj_tac)]
    have : ∀ v ∈ Rest D r, pr (1 / 2) (fun x => ¬ badX D r v x) =
        1 - (1 / 2) ^ (D.card + 1) * (1 - (1 / 2) ^ D.card) := by
      intro v hv
      have := pr_add_not (p := (1 / 2 : ℝ)) (badX D r v)
      rw [pr_badX hr hv] at this
      rw [pow_succ]
      linarith
    rw [Finset.prod_congr rfl this, Finset.prod_const]
    congr 1
    have hcard : (D ∪ {r}).card = D.card + 1 := by
      rw [Finset.card_union_of_disjoint (by
        rw [Finset.disjoint_left]; intro u hu hu'
        rw [Finset.mem_singleton] at hu'
        subst hu'; contradiction), Finset.card_singleton]
    rw [Rest, Finset.card_sdiff, Finset.card_univ, Fintype.card_fin, Finset.inter_univ, hcard]
    omega
  have hdepPre := (dep_allEq (D ×ˢ D) false).and ((dep_allEq (({r} : Finset _) ×ˢ D) false).and
    (dep_allEq (D ×ˢ ({r} : Finset _)) false))
  unfold preX
  rw [pr_and hdepPre hdepNB (by s209_disj_tac), hNB]
  congr 1
  rw [pr_and (dep_allEq _ _) ((dep_allEq _ _).and (dep_allEq _ _)) (by s209_disj_tac)]
  rw [pr_and (dep_allEq _ _) (dep_allEq _ _) (by s209_disj_tac)]
  rw [pr_allFalse, pr_allFalse, pr_allFalse]
  simp only [Finset.card_product, Finset.card_singleton]
  ring

/-- **S209(b)**, the union bound. -/
theorem S209b (n : ℕ) :
    prob (1 / 2) (fun E : Config n => RealisesT2 E) ≤ ∑ s ∈ Icc 1 n, s209e n s := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set g : ℕ → ℝ := fun s => (1 / 2 : ℝ) ^ (s ^ 2 + 2 * s) *
    (1 - (1 / 2 : ℝ) ^ (s + 1) * (1 - (1 / 2 : ℝ) ^ s)) ^ (n - s - 1) with hg
  set T : Finset (Finset (Fin n) × Fin n) := univ.filter fun t => t.1.Nonempty ∧ t.2 ∉ t.1
  calc prob (1 / 2) (fun E : Config n => RealisesT2 E)
      ≤ prob (1 / 2) (fun E : Config n => ∃ t ∈ T, Fev t.1 t.2 E) := by
        refine prob_mono hp hp1 fun E h => ?_
        obtain ⟨D, r, hD, hr, hF⟩ := realises_Fev E h
        exact ⟨(D, r), by simp [T, hD, hr], hF⟩
    _ ≤ ∑ t ∈ T, prob (1 / 2) (Fev (n := n) t.1 t.2) := prob_exists_le hp hp1 _ _
    _ ≤ ∑ t ∈ T, g t.1.card := by
        refine Finset.sum_le_sum fun t ht => ?_
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        rw [prob_eq_pr]
        refine (pr_mono hp hp1 fun x hx => Fev_imp x hx).trans (le_of_eq ?_)
        rw [pr_Fev ht.2]
    _ = ∑ D ∈ univ.filter (fun D : Finset (Fin n) => D.Nonempty),
          ((Dᶜ.card : ℕ) : ℝ) * g D.card := by
        rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun D _ => ?_
        by_cases hD : D.Nonempty
        · simp only [hD, true_and, ↓reduceIte]
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          congr 2
          congr 1
          ext r
          simp
        · simp [hD]
    _ = ∑ s ∈ Icc 1 n, s209e n s := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun D : Finset (Fin n) => D.card)
          (t := Icc 1 n) (fun D hD => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hD
            simp only [Finset.mem_Icc]
            exact ⟨Finset.card_pos.2 hD, by simpa using Finset.card_le_univ D⟩)]
        refine Finset.sum_congr rfl fun s hs => ?_
        have hs1 : 1 ≤ s := (Finset.mem_Icc.1 hs).1
        have hfib : (univ.filter (fun D : Finset (Fin n) => D.Nonempty)).filter
            (fun D => D.card = s) = powersetCard s univ := by
          ext D
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
            Finset.subset_univ]
          exact ⟨fun h => h.2, fun h => ⟨Finset.card_pos.1 (by omega), h⟩⟩
        rw [hfib]
        have hterm : ∀ D ∈ powersetCard s (univ : Finset (Fin n)),
            ((Dᶜ.card : ℕ) : ℝ) * g D.card = ((n - s : ℕ) : ℝ) * g s := by
          intro D hD
          have hc : D.card = s := (Finset.mem_powersetCard.1 hD).2
          rw [Finset.card_compl, Fintype.card_fin, hc]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, s209e, hg]
        ring

/-! ## (c) and (d) -/

/-- **S209(c)**: the exceptional sizes have density `0`, and along the others the probability
that `𝒢_n` realises `T₂` tends to `0`. -/
theorem S209c : DensityZero s071Exc ∧
    Tendsto (fun n => prob (1 / 2) (fun E : Config n => RealisesT2 E))
      (atTop ⊓ 𝓟 s071Excᶜ) (𝓝 0) :=
  ⟨s071_Exc_density, squeeze_zero (fun n => prob_nonneg (by norm_num) (by norm_num) _) S209b
    s209_sum_tendsto⟩

lemma Pn_phiT2 (n : ℕ) :
    Pn (1 / 2) n phiT2 = 1 - prob (1 / 2) (fun E : Config n => RealisesT2 E) := by
  have hsplit := prob_add_not (p := (1 / 2 : ℝ)) (fun E : Config n => RealisesT2 E)
  have : Pn (1 / 2) n phiT2 = prob (1 / 2) (fun E : Config n => ¬ RealisesT2 E) := by
    unfold Pn
    congr 1
    funext E
    simp only [phiT2, RealisesT2, ValidOn, sat_neg, sat_hat3, not_exists]
  rw [this]; linarith

lemma tendsto_Pn_phiT2 : Tendsto (fun n => Pn (1 / 2) n phiT2) (atTop ⊓ 𝓟 s071Excᶜ) (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub S209c.2
  simp only [sub_zero] at h
  exact h.congr fun n => (Pn_phiT2 n).symm

/-- **S209(d)**: `φ_{T₂} ∈ ML^as_A` for `A` the complement of the exceptional sizes. -/
theorem S209d_MLasA : phiT2 ∈ MLasA (1 / 2) s071Excᶜ ℕ := tendsto_Pn_phiT2

/-- **S209(d)**: `φ_{T₂} ∈ ML^d`. -/
theorem S209d_MLd : phiT2 ∈ MLd (1 / 2) ℕ := by
  rw [MLd_eq (by norm_num) (by norm_num)]
  show Tendsto _ densityFilter _
  rw [tendsto_densityFilter_iff]
  refine ⟨s071Excᶜ, ?_, tendsto_Pn_phiT2⟩
  unfold DensityOne
  rw [compl_compl]
  exact s071_Exc_density

/-! ## (d) `K₅` -/

/-- The valuation of `K₅`: true at `y₁, y₂`. -/
def V5 : ℕ → Set (Option (Fin 2)) := fun _ => {u | u ≠ none}

lemma col_V5 (u : Option (Fin 2)) : col V5 u = decide (u ≠ none) := by
  classical
  rcases u with _ | i <;> simp [col, V5]

/-- The 1-types on `K₅`. -/
def f1 : Option (Fin 2) → T1
  | none => g0
  | some i => if i = 0 then g1 else d1

lemma tp1_K5 (u : Option (Fin 2)) : tp1 K5 V5 u = f1 u := by
  refine Prod.ext ?_ ?_
  · show col V5 u = _
    rw [col_V5]
    rcases u with _ | i
    · rfl
    · fin_cases i <;> rfl
  · ext b
    rw [mem_tp1]
    simp only [col_V5]
    rcases u with _ | i
    · cases b <;> simp [f1, g0, K5, Option.exists]
    · fin_cases i <;> cases b <;> simp [f1, g1, d1, K5, Option.exists]

lemma tp2_K5_y1 : tp2 K5 V5 (some 0) = tB := by
  refine Prod.ext ?_ ?_
  · show col V5 (some 0) = _
    rw [col_V5]; rfl
  · ext σ
    rw [mem_tp2]
    simp only [tp1_K5]
    simp only [K5, Option.exists, Fin.exists_fin_two, f1, tB]
    simp
    tauto

lemma tp2_K5_x : tp2 K5 V5 none = tA := by
  refine Prod.ext ?_ ?_
  · show col V5 none = _
    rw [col_V5]; rfl
  · ext σ
    rw [mem_tp2]
    simp only [tp1_K5]
    simp only [K5, Option.exists, Fin.exists_fin_two, f1, tA]
    simp
    tauto

/-- `y₁` has the type `T₂` in `K₅`. -/
lemma tp3_K5_y1 : tp3 K5 V5 (some 0) = typeT2 := by
  refine Prod.ext ?_ ?_
  · show col V5 (some 0) = _
    rw [col_V5]; rfl
  · ext σ
    rw [mem_tp3]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rcases w with _ | i
      · rw [tp2_K5_x]; simp [typeT2]
      · have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
        rcases hi with rfl | rfl
        · rw [tp2_K5_y1]; simp [typeT2]
        · exact absurd hw (by simp [K5])
    · intro h
      simp only [typeT2, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl
      · exact ⟨none, trivial, tp2_K5_x⟩
      · exact ⟨some 0, ⟨rfl, rfl⟩, tp2_K5_y1⟩

/-- `K₅` has no kernel. -/
lemma K5_no_kernel : ¬ ∃ C, IsKernel K5 C := by
  rintro ⟨C, ⟨u, hu⟩, hind, hout⟩
  have hx : none ∉ C := fun h => hind _ h _ h trivial
  have hy1 : some 0 ∉ C := fun h => hind _ h _ h ⟨rfl, rfl⟩
  obtain ⟨v, hv, hv'⟩ := hout _ hy1
  rcases v with _ | j
  · exact hx hv
  · have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    rcases hj with rfl | rfl
    · exact hy1 hv
    · exact absurd hv' (by simp [K5])

/-- **S209(d)**, the frame `K₅`: it has a central point and no kernel, and it refutes
`φ_{T₂}` (at `y₁`, under the valuation true at `y₁, y₂`). -/
theorem S209d_K5 : IsCentral K5 none ∧ (¬ ∃ C, IsKernel K5 C) ∧ ¬ ValidOn K5 phiT2 := by
  refine ⟨K5_central, K5_no_kernel, fun h => ?_⟩
  have := h V5 (some 0)
  simp only [phiT2, sat_neg, sat_hat3] at this
  exact this tp3_K5_y1

/-- `φ_{T₂} ∉ ML^r` (as `K₅` validates `ML^r`). -/
theorem S209d_notMem_MLr : phiT2 ∉ MLr ℕ := fun h =>
  S209d_K5.2.2 (validOn_MLr K5_central h)

end Modal.S209
