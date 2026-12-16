import Maths.Statements.S017
import Maths.Statements.S171.Paths
import Maths.Random.S036Cover

/-!
# S35, S36: frame 319 and its partitions; frame 319 is present for every `p`

Monograph chapter 6, section "Frames 221 and 319", subsection "Frame 319".

Frame 319 (`frame319 = s017codeFrame 3 319`) has, among its non-central points `y₁, y₂, y₃`
(`some 0, some 1, some 2`), all arrows except `y₃ → y₁` and `y₃ → y₂`; `none` is the central
point `x`.

## Statements

* **S35 (`lem:319-partitions`)** (`S035`): for any frame `(G, R)` and any map
  `f : G → Option (Fin 3)`, `f` is a surjective p-morphism onto frame 319 iff its four fibres
  `A = f⁻¹(x)`, `P₁ = f⁻¹(y₁)`, `P₂ = f⁻¹(y₂)`, `T = f⁻¹(y₃)` are non-empty and
  (a) every point sends an arrow into `T`; (b) no point of `T` sends an arrow into `P₁ ∪ P₂`;
  (c) every point outside `T` sends an arrow into `P₁` and one into `P₂`; (d) every point sends
  an arrow into `A`. (The fibres of a map are automatically disjoint and cover `G`; this is the
  book's "disjoint and cover".)
* **S36 (`thm:319-present`)** (`S036_present`, `S036_chi`): for every `0 < p < 1`,
  `Present p frame319` (the probability that `𝒢_n` maps onto frame 319 tends to `1`), and hence
  `χ_319 ∉ ML^as`.

## The proof of S36: not the book's, and what that means

The book's five-stage proof uses Lemma 37 (a second moment for `j`-sets, `j` a large constant
depending on `q`) to make `T` slightly smaller than a typical covering set, and Chernoff bounds.
The monograph notes that S36 is superseded by S85 (out-forests): frame 319 is an out-forest with
`y₃` the parent of `y₁` and `y₂`. Here the proof is the staged construction already verified for
the path frames `P_k` (`Maths/Statements/S171/Paths.lean`, `Maths/Random/PathStages.lean`),
which is the S85 construction:
* split `Fin n` by residues mod 4 into `W₀, …, W₃` (`part 3 n i`);
* stage 1: `T` is a `ρ`-subset of `W₁` hit by every point (`stage_cover` with `a = ∅`: the
  second-moment `cover` lemma, `ρ` with `γL < n q^ρ ≤ γL/q`, here `γ = 64`);
* stages 2, 3: `P₁`, `P₂` are the points of `W₂`, `W₃` that receive no arrow from `T`; every point
  outside `T` hits each (`stage_last`, a Chebyshev lower tail for `|P_i|` and a union bound);
* `A` is the rest; it contains `W₀`, which every point hits outside probability `n q^{n/4}`.
The stages look at arrows ending in `W₁`, `W₂`, `W₃`, `W₀` respectively (`pr_condition`).
So the **statement** of S36 is verified for every `0 < p < 1`, limit only, but not the book's
route through Lemma 37 and the constants (K1)–(K3). Lemma 37 itself is verified separately, as
stated, in `Maths/Random/S036Cover.lean` (`Modal.S037.S037_cover`).
-/

namespace Modal.S036

open Modal Modal.Random Modal.Paths Finset Filter Topology

/-- Frame 319: among `y₁, y₂, y₃` all arrows except `y₃ → y₁` and `y₃ → y₂`. -/
abbrev frame319 : Option (Fin 3) → Option (Fin 3) → Prop := s017codeFrame 3 319

lemma frame319_none_left (b : Option (Fin 3)) : frame319 none b := by
  cases b <;> rfl

lemma frame319_none_right (a : Option (Fin 3)) : frame319 a none := by
  cases a <;> rfl

/-- The absent arrows of frame 319 are exactly `y₃ ↛ y₁`, `y₃ ↛ y₂`. -/
lemma frame319_some (a b : Fin 3) :
    frame319 (some a) (some b) ↔ ¬ (a = 2 ∧ (b = 0 ∨ b = 1)) := by
  fin_cases a <;> fin_cases b <;> decide

/-! ## Lemma 35 -/

section S035

variable {G : Type*} (R : G → G → Prop) (f : G → Option (Fin 3))

/-- **Lemma 35.** `f` is a surjective p-morphism onto frame 319 iff its fibres
`A = f⁻¹(none)`, `P₁ = f⁻¹(some 0)`, `P₂ = f⁻¹(some 1)`, `T = f⁻¹(some 2)` are non-empty and
(a)–(d) hold. -/
theorem S035 :
    (Function.Surjective f ∧ IsPMorphism R frame319 f) ↔
      (((∃ v, f v = none) ∧ (∃ v, f v = some 0) ∧ (∃ v, f v = some 1) ∧
          ∃ v, f v = some 2) ∧
        -- (a) every point sends an arrow into `T`
        (∀ u, ∃ v, R u v ∧ f v = some 2) ∧
        -- (b) no point of `T` sends an arrow into `P₁ ∪ P₂`
        (∀ u v, f u = some 2 → (f v = some 0 ∨ f v = some 1) → ¬ R u v) ∧
        -- (c) every point outside `T` sends an arrow into `P₁` and one into `P₂`
        (∀ u, f u ≠ some 2 → (∃ v, R u v ∧ f v = some 0) ∧ ∃ v, R u v ∧ f v = some 1) ∧
        -- (d) every point sends an arrow into `A`
        (∀ u, ∃ v, R u v ∧ f v = none)) := by
  constructor
  · rintro ⟨hs, hf⟩
    refine ⟨⟨hs none, hs (some 0), hs (some 1), hs (some 2)⟩, fun u => ?_, ?_, fun u hu => ?_,
      fun u => hf.back u none (frame319_none_right _)⟩
    · refine hf.back u (some 2) ?_
      rcases hfu : f u with _ | a
      · exact frame319_none_left _
      · rw [frame319_some]; omega
    · intro u v hu hv huv
      have := hf.forth u v huv
      rw [hu] at this
      rcases hv with hv | hv <;> rw [hv, frame319_some] at this <;> exact this (by decide)
    · have key : ∀ b : Fin 3, b ≠ 2 → frame319 (f u) (some b) := by
        intro b hb
        rcases hfu : f u with _ | a
        · exact frame319_none_left _
        · rw [frame319_some]
          rintro ⟨rfl, -⟩
          exact hu hfu
      exact ⟨hf.back u (some 0) (key 0 (by decide)), hf.back u (some 1) (key 1 (by decide))⟩
  · rintro ⟨⟨h0, h1, h2, h3⟩, ha, hb, hc, hd⟩
    refine ⟨fun t => ?_, ⟨fun u v huv => ?_, fun u t ht => ?_⟩⟩
    · rcases t with _ | t
      · exact h0
      · fin_cases t
        · exact h1
        · exact h2
        · exact h3
    · rcases hfu : f u with _ | a
      · exact frame319_none_left _
      rcases hfv : f v with _ | b
      · exact frame319_none_right _
      rw [frame319_some]
      rintro ⟨rfl, hb'⟩
      refine hb u v hfu ?_ huv
      rcases hb' with rfl | rfl
      · exact Or.inl hfv
      · exact Or.inr hfv
    · rcases t with _ | t
      · exact hd u
      · fin_cases t
        · refine (hc u fun h => ?_).1
          rw [h, frame319_some] at ht
          exact ht (by decide)
        · refine (hc u fun h => ?_).2
          rw [h, frame319_some] at ht
          exact ht (by decide)
        · exact ha u

end S035

/-! ## The construction -/

variable {n : ℕ}

/-- The cluster `T` of `y₃`: a `ρ`-subset of `W₁` hit by every point, if there is one. -/
noncomputable def tSet (n ρ : ℕ) (x : Fin n × Fin n → Bool) : Finset (Fin n) :=
  pick (Good ∅ (missed ∅ (part 3 n 1) x) ρ x)

/-- The clusters `P₁ = missed T W₂` and `P₂ = missed T W₃`. -/
def pSet (n i : ℕ) (T : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Finset (Fin n) :=
  missed T (part 3 n i) x

open Classical in
/-- The map onto frame 319. -/
noncomputable def toF (n ρ : ℕ) (x : Fin n × Fin n → Bool) (v : Fin n) : Option (Fin 3) :=
  if v ∈ tSet n ρ x then some 2
  else if v ∈ pSet n 2 (tSet n ρ x) x then some 0
  else if v ∈ pSet n 3 (tSet n ρ x) x then some 1 else none

lemma tSet_subset (ρ : ℕ) (x : Fin n × Fin n → Bool) : tSet n ρ x ⊆ part 3 n 1 := by
  unfold tSet
  rcases pick_or (Good ∅ (missed ∅ (part 3 n 1) x) ρ x) with h | h
  · exact h.1.trans (missed_subset _ _ _)
  · rw [h]; exact Finset.empty_subset _

lemma part_disj {i j : ℕ} (hij : i ≠ j) {v : Fin n} (hi : v ∈ part 3 n i) (hj : v ∈ part 3 n j) :
    False := hij ((mem_part.1 hi).symm.trans (mem_part.1 hj))

/-- **The deterministic step**: if every point hits `W₀`, stage 1 succeeds, and every point
outside `T` hits `P₁` and `P₂`, then `toF` is a surjective p-morphism onto frame 319
(through Lemma 35). -/
theorem mapsOnto_of_stages (hn : 0 < n) {ρ : ℕ} {x : Fin n × Fin n → Bool}
    (hA : ∀ s, ∃ v ∈ part 3 n 0, x (s, v) = true)
    (h1 : ∃ Q, Good ∅ (missed ∅ (part 3 n 1) x) ρ x Q)
    (h2 : ∀ s ∉ tSet n ρ x, ∃ v ∈ pSet n 2 (tSet n ρ x) x, x (s, v) = true)
    (h3 : ∀ s ∉ tSet n ρ x, ∃ v ∈ pSet n 3 (tSet n ρ x) x, x (s, v) = true) :
    MapsOnto (rel fun u v => x (u, v)) frame319 := by
  classical
  set T := tSet n ρ x with hT
  have hTg : Good ∅ (missed ∅ (part 3 n 1) x) ρ x T := pick_spec h1
  have hTW := tSet_subset ρ x
  rw [← hT] at hTW
  have hP2 : ∀ v ∈ pSet n 2 T x, v ∈ part 3 n 2 := fun v hv => missed_subset _ _ _ hv
  have hP3 : ∀ v ∈ pSet n 3 T x, v ∈ part 3 n 3 := fun v hv => missed_subset _ _ _ hv
  have f2 : ∀ v, toF n ρ x v = some 2 ↔ v ∈ T := fun v => by
    unfold toF; rw [← hT]; split_ifs <;> simp_all
  have f0 : ∀ v, toF n ρ x v = some 0 ↔ v ∉ T ∧ v ∈ pSet n 2 T x := fun v => by
    unfold toF; rw [← hT]; split_ifs <;> simp_all
  have f1 : ∀ v ∈ pSet n 3 T x, toF n ρ x v = some 1 := fun v hv => by
    have h3' := hP3 v hv
    have hvT : v ∉ T := fun h => part_disj (by decide) (hTW h) h3'
    have hv2 : v ∉ pSet n 2 T x := fun h => part_disj (by decide) (hP2 v h) h3'
    unfold toF; rw [← hT]; simp [hvT, hv2, hv]
  have fn : ∀ v ∈ part 3 n 0, toF n ρ x v = none := fun v hv => by
    have hvT : v ∉ T := fun h => part_disj (by decide) (hTW h) hv
    have hv2 : v ∉ pSet n 2 T x := fun h => part_disj (by decide) (hP2 v h) hv
    have hv3 : v ∉ pSet n 3 T x := fun h => part_disj (by decide) (hP3 v h) hv
    unfold toF; rw [← hT]; simp [hvT, hv2, hv3]
  have hz : (⟨0, hn⟩ : Fin n) ∈ part 3 n 0 := mem_part.2 (by simp)
  have hzT : (⟨0, hn⟩ : Fin n) ∉ T := fun h => part_disj (by decide) (hTW h) hz
  -- (a)
  have ha : ∀ u, ∃ v, (rel fun u v => x (u, v)) u v ∧ toF n ρ x v = some 2 := fun u => by
    obtain ⟨v, hv, hx⟩ := hTg.2.2 u (Finset.notMem_empty u)
    exact ⟨v, hx, (f2 v).2 hv⟩
  -- (c)
  have hc : ∀ u, toF n ρ x u ≠ some 2 →
      (∃ v, (rel fun u v => x (u, v)) u v ∧ toF n ρ x v = some 0) ∧
        ∃ v, (rel fun u v => x (u, v)) u v ∧ toF n ρ x v = some 1 := fun u hu => by
    have huT : u ∉ T := fun h => hu ((f2 u).2 h)
    obtain ⟨v, hv, hx⟩ := h2 u huT
    obtain ⟨w, hw, hxw⟩ := h3 u huT
    exact ⟨⟨v, hx, (f0 v).2 ⟨fun h => part_disj (by decide) (hTW h) (hP2 v hv), hv⟩⟩,
      ⟨w, hxw, f1 w hw⟩⟩
  -- (b)
  have hb : ∀ u v, toF n ρ x u = some 2 → (toF n ρ x v = some 0 ∨ toF n ρ x v = some 1) →
      ¬ (rel fun u v => x (u, v)) u v := by
    intro u v hu hv huv
    have huT := (f2 u).1 hu
    have hvP : v ∈ missed T (part 3 n 2) x ∨ v ∈ missed T (part 3 n 3) x := by
      rcases hv with hv | hv
      · exact Or.inl ((f0 v).1 hv).2
      · right
        unfold toF at hv; rw [← hT] at hv
        split_ifs at hv with c1 c2 c3 <;> first | exact c3 | simp at hv
    have hfalse : x (u, v) = false := by
      rcases hvP with h | h <;> exact (Finset.mem_filter.1 h).2 u huT
    simp only [rel] at huv
    rw [huv] at hfalse
    exact Bool.noConfusion hfalse
  have hcz := hc ⟨0, hn⟩ (fun h => hzT ((f2 _).1 h))
  have hall := (S035 (rel fun u v => x (u, v)) (toF n ρ x)).2
    ⟨⟨⟨_, fn _ hz⟩, hcz.1.imp fun v h => h.2, hcz.2.imp fun v h => h.2,
      (ha ⟨0, hn⟩).imp fun v h => h.2⟩, ha, hb, hc,
      fun u => by obtain ⟨v, hv, hx⟩ := hA u; exact ⟨v, hx, fn v hv⟩⟩
  exact ⟨toF n ρ x, hall.1, hall.2⟩

/-! ## Which arrows each stage looks at -/

/-- Stage 1 fails: no `ρ`-subset of `W₁` is hit by every point. -/
def Fail1 (n ρ : ℕ) (x : Fin n × Fin n → Bool) : Prop :=
  ¬ ∃ Q, Good ∅ (missed ∅ (part 3 n 1) x) ρ x Q

/-- Stage `i ∈ {2, 3}` fails, starting from `a`: some point outside `a` misses `missed a W_i`. -/
def FailP (n i : ℕ) (a : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  ¬ ∀ s ∉ a, ∃ v ∈ missed a (part 3 n i) x, x (s, v) = true

/-- `T` is determined by the arrows ending in `W₁`. -/
lemma tSet_congr {ρ : ℕ} {x y : Fin n × Fin n → Bool}
    (h : ∀ c : Fin n × Fin n, c.2.val % (3 + 1) = 1 → x c = y c) :
    tSet n ρ x = tSet n ρ y := by
  have hW : ∀ s, ∀ v ∈ part 3 n 1, x (s, v) = y (s, v) := fun s v hv => h (s, v) (mem_part.1 hv)
  have hD : missed ∅ (part 3 n 1) x = missed ∅ (part 3 n 1) y :=
    missed_congr _ _ fun u _ v hv => hW u v hv
  unfold tSet
  rw [hD]
  congr 1
  funext Q
  exact propext (good_congr (fun s v hv => hW s v (missed_subset _ _ _ hv)) Q)

/-- Stage `i` looks only at the arrows ending in `W_i`. -/
lemma failP_dependsOn (i : ℕ) (a : Finset (Fin n)) :
    Random.DependsOn (FailP n i a) {c | c.2.val % (3 + 1) = i} := by
  intro x y h
  have hW : ∀ s, ∀ v ∈ part 3 n i, x (s, v) = y (s, v) := fun s v hv =>
    h (s, v) (mem_part.1 hv)
  have hD : missed a (part 3 n i) x = missed a (part 3 n i) y :=
    missed_congr _ _ fun u _ v hv => hW u v hv
  unfold FailP
  rw [hD]
  exact not_congr (forall₂_congr fun s _ => exists_congr fun v => and_congr_right fun hv => by
    rw [hW s v (missed_subset _ _ _ hv)])

section Prob

variable {p : ℝ}

/-- Stages 2 and 3, after stage 1 (`pr_condition` on the arrows ending in `W₁`). -/
lemma pr_stageP_le (hp : 0 ≤ p) (hp1 : p ≤ 1) {ρ i : ℕ} (hi : i ≠ 1) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ a : Finset (Fin n), a.card = ρ → pr p (FailP n i a) ≤ ε) :
    pr p (fun x => (tSet n ρ x).card = ρ ∧ FailP n i (tSet n ρ x) x) ≤ ε :=
  pr_condition hp hp1 (K := {c : Fin n × Fin n | c.2.val % (3 + 1) = 1})
    (fun x => tSet n ρ x) (fun x y hxy => tSet_congr fun c hc => hxy c hc)
    (fun a => a.card = ρ) (fun a x => FailP n i a x)
    (fun a => (failP_dependsOn i a).mono fun c hc hK => by
      simp only [Set.mem_ofPred_eq] at hc hK
      exact hi (hc.symm.trans hK)) hε h

/-- **The union bound over the stages.** -/
theorem prob_not_maps_le (hp : 0 ≤ p) (hp1 : p ≤ 1) (hn : 0 < n) (ρ : ℕ) :
    prob p (fun E : Config n => ¬ MapsOnto (rel E) frame319) ≤
      n * (1 - p) ^ (part 3 n 0).card + pr p (Fail1 n ρ) +
        pr p (fun x => (tSet n ρ x).card = ρ ∧ FailP n 2 (tSet n ρ x) x) +
        pr p (fun x => (tSet n ρ x).card = ρ ∧ FailP n 3 (tSet n ρ x) x) := by
  rw [prob_eq_pr]
  calc pr p (fun x : Fin n × Fin n → Bool => ¬ MapsOnto (rel fun u v => x (u, v)) frame319)
      ≤ pr p (fun x => (((∃ s ∈ (univ : Finset (Fin n)), ∀ v ∈ part 3 n 0, x (s, v) = false) ∨
          Fail1 n ρ x) ∨ ((tSet n ρ x).card = ρ ∧ FailP n 2 (tSet n ρ x) x)) ∨
          ((tSet n ρ x).card = ρ ∧ FailP n 3 (tSet n ρ x) x)) := pr_mono hp hp1 fun x hx => by
        by_contra hc
        simp only [not_or] at hc
        obtain ⟨⟨⟨hA, h1⟩, h2⟩, h3⟩ := hc
        have h1' : ∃ Q, Good ∅ (missed ∅ (part 3 n 1) x) ρ x Q := by
          unfold Fail1 at h1; push Not at h1; exact h1
        have hcard : (tSet n ρ x).card = ρ := (pick_spec h1').2.1
        refine hx (mapsOnto_of_stages hn (fun s => ?_) h1' ?_ ?_)
        · by_contra hs
          push Not at hs
          exact hA ⟨s, mem_univ _, fun v hv => by simpa using hs v hv⟩
        · exact by_contra fun hh => h2 ⟨hcard, hh⟩
        · exact by_contra fun hh => h3 ⟨hcard, hh⟩
    _ ≤ _ := by
        refine (pr_or_le hp hp1 _ _).trans (add_le_add ((pr_or_le hp hp1 _ _).trans
          (add_le_add ((pr_or_le hp hp1 _ _).trans (add_le_add ?_ le_rfl)) le_rfl)) le_rfl)
        refine (pr_exists_le hp hp1 _ _).trans (le_of_eq ?_)
        simp only [pr_row_allFalse, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

end Prob

/-! ## The theorem -/

/-- The constant `κ = e^{(γ+2)/q}` of stage 1, with `γ = 64`. -/
noncomputable def kap (p : ℝ) : ℝ := Real.exp ((64 + 2) / (1 - p))

/-- For every `ε > 0`, eventually `Pr(𝒢_n has no surjective p-morphism onto frame 319) ≤ ε`. -/
theorem eventually_not_maps_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, prob p (fun E : Config n => ¬ MapsOnto (rel E) frame319) ≤ ε := by
  have hp : 0 ≤ p := hp0.le
  have hp1' : p ≤ 1 := hp1.le
  have hq : 0 < 1 - p := by linarith
  set δ : ℝ := ε / 8 with hδ
  have hδ0 : 0 < δ := by positivity
  have hκ1 : 1 ≤ kap p := Real.one_le_exp (div_nonneg (by norm_num) hq.le)
  have hκ : Real.exp ((64 + 1) / (1 - p)) < kap p :=
    Real.exp_lt_exp.2 (div_lt_div_of_pos_right (by norm_num) hq)
  obtain ⟨N, hN⟩ := stage_cover hp0 hp1 64 (kap p) (by norm_num) hκ hκ1 δ hδ0
  have hLt := tendsto_coverL hp0 hp1
  filter_upwards [eventually_ge_atTop N, eventually_coverL_le hp0 hp1 (64 / (1 - p)) 1 1 one_pos,
    eventually_coverL_le hp0 hp1 (2 * kap p) 2 (1 / 8) (by norm_num),
    hLt.eventually_ge_atTop 1, hLt.eventually_ge_atTop (2 / δ), eventually_ge_atTop (3 + 1),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (1 / δ),
    eventually_nq hp0 hp1 3 (by positivity : 0 < ε / 4)]
    with n hnN hrhon hW1n hL hL2 hnk hn1 hnq
  set L := coverL p n with hLdef
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  set ρ := rhoN p 64 n with hρ
  have hbr : 64 * L < n * (1 - p) ^ ρ ∧ (n : ℝ) * (1 - p) ^ ρ ≤ 64 * L / (1 - p) := by
    refine rhoN_spec hp0 hp1 (by positivity) ?_
    have e : 64 * L / (1 - p) = 64 / (1 - p) * L := by ring
    rw [e]; linarith
  have hcard : ∀ i, i ≤ 3 → (n : ℝ) / 8 ≤ (part 3 n i).card := fun i hi => by
    have := sigma_le_card_part (n := n) hi hnk
    norm_num at this ⊢
    linarith
  -- stage 1
  have h1 : pr p (Fail1 n ρ) ≤ 2 / L + δ := by
    have hW : 2 * (⌈kap p * L⌉₊ : ℝ) ≤ (part 3 n 1).card * (1 - p) ^ (∅ : Finset (Fin n)).card := by
      rw [Finset.card_empty, pow_zero, mul_one]
      have h1 : (⌈kap p * L⌉₊ : ℝ) < kap p * L + 1 := Nat.ceil_lt_add_one (by positivity)
      have := hcard 1 (by norm_num)
      linarith
    have := hN n hnN ∅ (part 3 n 1) ρ hL hW hbr.1 hbr.2
    refine le_trans (le_of_eq (pr_congr fun x => ?_)) this
    simp only [Fail1, Good]
  -- stages 2 and 3
  have hP : ∀ i, i ≠ 1 → i ≤ 3 →
      pr p (fun x => (tSet n ρ x).card = ρ ∧ FailP n i (tSet n ρ x) x) ≤ 2 / L + 1 / n := by
    intro i hi1 hi3
    refine pr_stageP_le hp hp1' hi1 (by positivity) fun a ha => ?_
    have hW : 2 * (⌈2 * L⌉₊ : ℝ) ≤ (part 3 n i).card * (1 - p) ^ a.card := by
      rw [ha]
      have hXY : 1 / 8 * (n * (1 - p) ^ ρ) ≤ (part 3 n i).card * (1 - p) ^ ρ := by
        have := mul_le_mul_of_nonneg_right (hcard i hi3) (pow_nonneg hq.le ρ)
        linarith
      exact two_ceil_le (by norm_num) hL (by norm_num) hXY hbr.1 (by norm_num)
    exact stage_last hp0 hp1 a (part 3 n i) hL hW
  have hmain := prob_not_maps_le hp hp1' hn0 ρ
  have h2 := hP 2 (by norm_num) (by norm_num)
  have h3 := hP 3 (by norm_num) (by norm_num)
  have hW0 : (n : ℝ) * (1 - p) ^ (part 3 n 0).card ≤ ε / 4 :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq.le (by linarith)
      (card_part_ge (Nat.zero_le 3))) hnR.le) hnq
  have h2L : 2 / L ≤ δ := by
    rw [div_le_iff₀ (by linarith)]
    rw [div_le_iff₀ hδ0] at hL2
    linarith
  have h1n : 1 / (n : ℝ) ≤ δ := by
    rw [div_le_iff₀ hnR]
    rw [div_le_iff₀ hδ0] at hn1
    linarith
  linarith

end Modal.S036

namespace Modal

open Modal.Random Modal.S036 Filter Topology

/-- **Theorem 36.** For every `0 < p < 1`, frame 319 is present: the probability that the random
frame of size `n` has a 319-partition (maps onto frame 319) tends to `1`. -/
theorem S036_present {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : Present p frame319 := by
  unfold Present
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun a ha =>
    Eventually.of_forall fun n => (prob_le_one hp0.le hp1.le _).trans_lt ha⟩
  filter_upwards [eventually_not_maps_le hp0 hp1 (by linarith : 0 < (1 - a) / 2)] with n hn
  have := prob_add_not (p := p) (fun E : Config n => MapsOnto (rel E) frame319)
  linarith

/-- **Theorem 36**, second sentence: `χ_319` is almost surely not valid, `χ_319 ∉ ML^as`. -/
theorem S036_chi {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    chi frame319 ∉ MLas p (Option (Fin 3)) := by
  intro h
  have hab := (chi_mem_MLas_iff_absent hp0 hp1.le frame319).1 h
  have := tendsto_nhds_unique hab (S036_present hp0 hp1)
  norm_num at this

end Modal
