import Maths.Random.S100Harris
import Maths.Statements.S081

/-!
# S100 (Lemma 100, joins of present frames) and S164(a) (the join with small clusters)

Statement files `100-join-lemma.md`, `164-join-with-small-clusters.md`; monograph chapter 7
(`07-presence-by-construction.tex`).

Frames `ℱ_X` on `Option X` and `ℱ_Y` on `Option Y`, central point `none`. Their **join**
`s100Join RX RY` on `Option (X ⊕ Y)`: the arrows inside `X` and inside `Y` are those of the
parts, all arrows between `X` and `Y` are present, `none` is central.

* `s100Eqs R P x`: the set equations of Lemma 38 for the non-central points:
  `Z(P_t) = ⋃_{c ∈ N_t} P_c` (`Z(Q)` the points with no arrow into `Q`, `N_t` the non-central
  `c` with `c ↛ t`). `s100_partition` (**Lemma 38**, any finite frame with a central point):
  non-empty disjoint clusters with these equations, and a rest `A` into which every point sends
  an arrow (`Z(A) = ∅`), give `𝒢 ↠ ℱ`, by a map whose central cluster is exactly `A`.
* **Condition (X)** (`s100X`): configurations `ω ∈ Ω` with a set `U_ω` of at most `s` points,
  disjoint non-empty clusters `P_t ⊆ U_ω`, and `G_ω = A_ω ∩ I_ω` where `A_ω` depends only on the
  arrows inside `U_ω` and `I_ω` only on the arrows with exactly one end in `U_ω` and is
  increasing in them (X1); on `G_ω ∩ D` the set equations of `ℱ_X` hold (X2, weakened: only
  the equations of the non-central points, which is what the proof uses); (X3) is a hypothesis
  of the limit theorem. `D` is the book's event "every point has more than `pn/2` successors"
  (`s081Ev 0 0 (p/2)`).
* **Condition (Y_β)** (`s100H RY β U`): disjoint non-empty `Q_u ⊆ V \ U`, together at most `β`
  points, with the set equations of `ℱ_Y`. With `β = pn/8` this is the book's `H_U`; with a
  smaller `β` it is `H^β_U` of Lemma 164.
* `s100_H_incr`, `s100_H_dep`: `H_U` is increasing in the arrows with one end in `U` and does
  not depend on the arrows inside `U` (step 2 of the proof).
* `s100_step2` (**the correlation inequality (1)**): `Pr(G_ω ∧ ¬H_U) ≤ Pr(G_ω) Pr(¬H_U)`, by
  Harris's inequality (`s100_harris`, `Maths/Random/S100Harris.lean`) and independence.
* `S100_bound` (**Lemma 100 with the bound of the statement, and Lemma 164(a)**): for every
  `n`, if `s + β ≤ pn/2`, `E[W] ≤ M`, `M > 0`, `c > 0` and `Pr(¬H^β_U) ≤ δ` for all `|U| ≤ s`,
  then `Pr(no ℱ-partition with non-central clusters of at most s + β points) ≤
  Pr(¬D) + Pr(W < cM) + δ/c`.
* `S100` (**Lemma 100**): with (X3) (`Pr(W < c M_n) → 0`) and (Y_β) (`δ_n → 0`), and
  `s_n + β_n ≤ pn/2` eventually, the join is present. `S164a`: with probability tending to `1`
  there is a join partition with non-central clusters of at most `s_n + β_n` points;
  `S164a_plus`: with `s_n + β_n = o(n)`, the join with `r` complete points is present
  (Lemma 81; the first row of Corollary 165).

Every `0 < p ≤ 1`; limit only. The book's `s_n = (log n)^C` and `β_n = pn/8` are one choice of
`s, β`; any with `s_n + β_n ≤ pn/2` will do.

## Elsewhere, and not verified

* Frame 215 satisfies (X) at `p = 1/2` (`Maths/Random/S100F215.lean`), frame 11 satisfies (Y) for
  every `0 < p < 1` (Lemma 101(b), `Maths/Random/S100F11Lim.lean`), and Theorem 101 for the class
  16121823, with complete points (`Maths/Random/S100T101.lean`).
* Not verified: part (a) of "When the hypotheses hold" in general (a second-moment frame
  satisfies (X) and (Y)); the (Y) half for frames 215, 30191, 30639, 46973, 40699; Lemma 101(a)
  (frame 5) and (c) (frame 221), hence the classes 16121789 and 16244669 of Theorem 101;
  Lemma 164(b) except frame 11, and (c); the remark "Adding a complete point" (Lemma 81 covers
  the frames of this collection instead).
-/

namespace Modal

open Modal.Random Modal.Paths Finset Filter Topology

variable {p : ℝ} {n : ℕ}

/-! ## The join -/

/-- The join of `ℱ_X` and `ℱ_Y` (central point `none`). -/
def s100Join {X Y : Type*} (RX : Option X → Option X → Prop) (RY : Option Y → Option Y → Prop) :
    Option (X ⊕ Y) → Option (X ⊕ Y) → Prop
  | some (.inl a), some (.inl b) => RX (some a) (some b)
  | some (.inr a), some (.inr b) => RY (some a) (some b)
  | _, _ => True

lemma s100Join_central {X Y : Type*} (RX : Option X → Option X → Prop)
    (RY : Option Y → Option Y → Prop) : IsCentral (s100Join RX RY) none :=
  ⟨trivial, fun u => by rcases u with _ | (u | u) <;> exact ⟨trivial, trivial⟩⟩

/-! ## Lemma 38 -/

/-- `Z(Q)`: the points that send no arrow into `Q`. -/
def s100InZ (x : Fin n × Fin n → Bool) (Q : Finset (Fin n)) (w : Fin n) : Prop :=
  ∀ v ∈ Q, x (w, v) = false

/-- The set equations of Lemma 38 for the non-central points: `Z(P_t) = ⋃_{c ∈ N_t} P_c`. -/
def s100Eqs {T : Type*} (R : Option T → Option T → Prop) (P : T → Finset (Fin n))
    (x : Fin n × Fin n → Bool) : Prop :=
  ∀ t w, s100InZ x (P t) w ↔ ∃ c, ¬ R (some c) (some t) ∧ w ∈ P c

/-- Non-empty, pairwise disjoint clusters. -/
def s100Fam {T : Type*} (P : T → Finset (Fin n)) : Prop :=
  (∀ t, (P t).Nonempty) ∧ ∀ t t', t ≠ t' → Disjoint (P t) (P t')

/-- **Lemma 38**: clusters with the set equations, and a rest into which every point sends an
arrow, give a surjective p-morphism whose central cluster is the rest. -/
theorem s100_partition {T : Type*} {R : Option T → Option T → Prop} (hR : IsCentral R none)
    {P : T → Finset (Fin n)} {x : Fin n × Fin n → Bool} (hn : 0 < n) (hfam : s100Fam P)
    (heq : s100Eqs R P x) (hA : ∀ u, ∃ v, (∀ t, v ∉ P t) ∧ x (u, v) = true) :
    ∃ f : Fin n → Option T, Function.Surjective f ∧
      IsPMorphism (fun u v => x (u, v) = true) R f ∧ ∀ v, f v = none ↔ ∀ t, v ∉ P t := by
  classical
  let f : Fin n → Option T := fun v => if h : ∃ t, v ∈ P t then some h.choose else none
  have hfs : ∀ v t, f v = some t ↔ v ∈ P t := by
    intro v t
    simp only [f]
    split_ifs with h
    · simp only [Option.some.injEq]
      constructor
      · rintro rfl; exact h.choose_spec
      · intro hv
        by_contra hne
        exact Finset.disjoint_left.1 (hfam.2 _ _ hne) h.choose_spec hv
    · simp only [false_iff]
      exact fun hv => h ⟨t, hv⟩
  have hfn : ∀ v, f v = none ↔ ∀ t, v ∉ P t := by
    intro v
    simp only [f]
    split_ifs with h
    · simp only [false_iff, not_forall, not_not]; exact h
    · simp only [true_iff]; exact fun t hv => h ⟨t, hv⟩
  refine ⟨f, ?_, ⟨?_, ?_⟩, hfn⟩
  · rintro (_ | t)
    · obtain ⟨v, hv, -⟩ := hA ⟨0, hn⟩
      exact ⟨v, (hfn v).2 hv⟩
    · obtain ⟨v, hv⟩ := hfam.1 t
      exact ⟨v, (hfs v t).2 hv⟩
  · intro u v huv
    rcases hfu : f u with _ | c
    · exact (hR.2 _).1
    rcases hfv : f v with _ | t
    · exact (hR.2 _).2
    by_contra hct
    have hu : u ∈ P c := (hfs u c).1 hfu
    have hv : v ∈ P t := (hfs v t).1 hfv
    have := (heq t u).2 ⟨c, hct, hu⟩ v hv
    rw [this] at huv; exact Bool.false_ne_true huv
  · intro u b hb
    rcases b with _ | t
    · obtain ⟨v, hv, hx⟩ := hA u
      exact ⟨v, hx, (hfn v).2 hv⟩
    · by_contra hno
      push Not at hno
      have hz : s100InZ x (P t) u := fun v hv => by
        have := hno v
        by_contra hx
        exact this (Bool.not_eq_false _ ▸ hx) ((hfs v t).2 hv)
      obtain ⟨c, hct, hc⟩ := (heq t u).1 hz
      rw [← hfs] at hc
      rw [hc] at hb
      exact hct hb

/-! ## The conditions -/

/-- The arrows with both ends in `U`. -/
def s100inner (U : Finset (Fin n)) : Set (Fin n × Fin n) := {e | e.1 ∈ U ∧ e.2 ∈ U}

/-- The arrows with exactly one end in `U`. -/
def s100cross (U : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  univ.filter fun e => (e.1 ∈ U ∧ e.2 ∉ U) ∨ (e.1 ∉ U ∧ e.2 ∈ U)

lemma s100_cross_compl (U : Finset (Fin n)) :
    (↑(s100cross U) : Set (Fin n × Fin n)) ⊆ (s100inner U)ᶜ := by
  intro e he
  simp only [s100cross, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at he
  simp only [s100inner, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and]
  tauto

/-- **The event `D`**: every point has more than `pn/2` successors. -/
abbrev s100D (p : ℝ) (x : Fin n × Fin n → Bool) : Prop := s081Ev 0 0 (p / 2) x

/-- On `D`, every point has a successor outside any set of at most `pn/2` points. -/
lemma s100_succ_out {x : Fin n × Fin n → Bool} (hD : s100D p x) (u : Fin n) (T : Finset (Fin n))
    (hT : (T.card : ℝ) ≤ p / 2 * n) : ∃ v, v ∉ T ∧ x (u, v) = true := by
  have h := hD ∅ (by simp) 0 le_rfl u
  have hlt : T.card < (s081Succ x ∅ 0 0 u).card := by exact_mod_cast hT.trans_lt h
  obtain ⟨v, hv, hvT⟩ := exists_mem_notMem_of_card_lt_card hlt
  simp only [s081Succ, mem_filter] at hv
  exact ⟨v, hvT, hv.2⟩

/-- **Condition (X)**, (X1) and (X2), for one `n` (with `s` the bound on `|U_ω|`). -/
structure s100X {X : Type*} (RX : Option X → Option X → Prop) (p : ℝ) (n s : ℕ) where
  /-- The configurations. -/
  Ω : Type
  /-- The family `Ω`. -/
  Ωs : Finset Ω
  /-- The union `U_ω`. -/
  U : Ω → Finset (Fin n)
  /-- The clusters `P_t`. -/
  P : Ω → X → Finset (Fin n)
  /-- The part of `G_ω` on the arrows inside `U_ω`. -/
  A : Ω → (Fin n × Fin n → Bool) → Prop
  /-- The part of `G_ω` on the arrows with one end in `U_ω`. -/
  I : Ω → (Fin n × Fin n → Bool) → Prop
  card_U : ∀ ω ∈ Ωs, (U ω).card ≤ s
  fam : ∀ ω ∈ Ωs, s100Fam (P ω)
  sub : ∀ ω ∈ Ωs, ∀ t, P ω t ⊆ U ω
  depA : ∀ ω ∈ Ωs, Random.DependsOn (A ω) (s100inner (U ω))
  depI : ∀ ω ∈ Ωs, Random.DependsOn (I ω) ↑(s100cross (U ω))
  incI : ∀ ω ∈ Ωs, s100Incr (s100cross (U ω)) (I ω)
  eqs : ∀ ω ∈ Ωs, ∀ x, A ω x → I ω x → s100D p x → s100Eqs RX (P ω) x

open Classical in
/-- `W = ∑_ω 1[G_ω]`. -/
noncomputable def s100X.W {X : Type*} {RX : Option X → Option X → Prop} {s : ℕ}
    (d : s100X RX p n s) (x : Fin n × Fin n → Bool) : ℝ :=
  ∑ ω ∈ d.Ωs, if d.A ω x ∧ d.I ω x then 1 else 0

/-- **The event `H^β_U`** (the book's `H_U` for `β = pn/8`). -/
def s100H {Y : Type*} [Fintype Y] [DecidableEq Y] (RY : Option Y → Option Y → Prop) (β : ℕ)
    (U : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  ∃ Q : Y → Finset (Fin n), s100Fam Q ∧ (∀ u, Disjoint (Q u) U) ∧
    (univ.biUnion Q).card ≤ β ∧ s100Eqs RY Q x

section HU

variable {Y : Type*} [Fintype Y] [DecidableEq Y] {RY : Option Y → Option Y → Prop} {β : ℕ}

/-- `H_U` does not depend on the arrows inside `U`. -/
lemma s100_H_dep (U : Finset (Fin n)) : Random.DependsOn (s100H RY β U) (s100inner U)ᶜ := by
  have key : ∀ x y : Fin n × Fin n → Bool, (∀ e ∈ (s100inner U)ᶜ, x e = y e) →
      s100H RY β U x → s100H RY β U y := by
    intro x y hxy ⟨Q, hQ, hQU, hcard, heq⟩
    refine ⟨Q, hQ, hQU, hcard, fun t w => ?_⟩
    rw [← heq t w]
    unfold s100InZ
    refine forall₂_congr fun v hv => ?_
    have hvU : v ∉ U := Finset.disjoint_left.1 (hQU t) hv
    rw [hxy (w, v) (by simp [s100inner, hvU])]
  intro x y hxy
  exact ⟨key x y hxy, key y x fun e he => (hxy e he).symm⟩

/-- `H_U` is increasing in the arrows with one end in `U`. -/
lemma s100_H_incr (U : Finset (Fin n)) : s100Incr (s100cross U) (s100H RY β U) := by
  intro x e he ⟨Q, hQ, hQU, hcard, heq⟩
  refine ⟨Q, hQ, hQU, hcard, fun t w => ?_⟩
  rw [← heq t w]
  by_cases h : ∃ v ∈ Q t, (w, v) = e
  · obtain ⟨v, hv, rfl⟩ := h
    have hvU : v ∉ U := Finset.disjoint_left.1 (hQU t) hv
    have hwU : w ∈ U := by
      simp only [s100cross, mem_filter, mem_univ, true_and] at he
      tauto
    -- both sides are false: `w ∈ U` lies in no `Q_c`
    have hR : ¬ ∃ c, ¬ RY (some c) (some t) ∧ w ∈ Q c := fun ⟨c, _, hc⟩ =>
      Finset.disjoint_left.1 (hQU c) hc hwU
    rw [heq t w]
    simp only [hR, iff_false]
    intro hz
    have := hz v hv
    simp at this
  · push Not at h
    unfold s100InZ
    refine forall₂_congr fun v hv => ?_
    rw [Function.update_of_ne (h v hv), Function.update_of_ne (h v hv)]

end HU

/-! ## Step 2: the correlation inequality -/

/-- **The correlation inequality (1)**: `Pr(G_ω ∧ ¬H_U) ≤ Pr(G_ω) Pr(¬H_U)`. -/
theorem s100_step2 (hp : 0 ≤ p) (hp1 : p ≤ 1) (U : Finset (Fin n))
    {A I H : (Fin n × Fin n → Bool) → Prop} (hA : Random.DependsOn A (s100inner U))
    (hI : Random.DependsOn I ↑(s100cross U)) (hIi : s100Incr (s100cross U) I)
    (hH : Random.DependsOn H (s100inner U)ᶜ) (hHi : s100Incr (s100cross U) H) :
    pr p (fun x => (A x ∧ I x) ∧ ¬ H x) ≤ pr p (fun x => A x ∧ I x) * pr p (fun x => ¬ H x) := by
  have hdec : s100Decr (s100cross U) (fun x => ¬ H x) := fun x e he h1 h2 => h1 (hHi x e he h2)
  have harris := s100_harris hp hp1 (s100cross U) I (fun x => ¬ H x) hI hIi hdec
  have hIc : Random.DependsOn I (s100inner U)ᶜ := hI.mono (s100_cross_compl U)
  have hd : Disjoint (s100inner U) (s100inner U)ᶜ := disjoint_compl_right
  have e1 : pr p (fun x => (A x ∧ I x) ∧ ¬ H x) = pr p A * pr p (fun x => I x ∧ ¬ H x) := by
    rw [← pr_and hA (hIc.and hH.not) (by rw [Set.union_self]; exact hd)]
    exact pr_congr fun x => and_assoc
  have e2 : pr p (fun x => A x ∧ I x) = pr p A * pr p I := by
    rw [← pr_and hA hIc hd]
  rw [e1, e2, mul_assoc]
  exact mul_le_mul_of_nonneg_left harris (pr_nonneg hp hp1 _)

/-! ## Step 3 and the bound -/

section Moments

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Markov's inequality. -/
lemma s100_markov (hp : 0 ≤ p) (hp1 : p ≤ 1) (f : (ι → Bool) → ℝ) (hf : ∀ x, 0 ≤ f x) {t : ℝ}
    (ht : 0 < t) : pr p (fun x => t ≤ f x) ≤ ex p f / t := by
  classical
  rw [le_div_iff₀ ht]
  unfold pr ex
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  have hw := wt_nonneg hp hp1 x
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left h hw
  · rw [zero_mul]; exact mul_nonneg hw (hf x)

/-- The expectation of a count of events. -/
lemma s100_ex_count {Ω : Type*} (Ωs : Finset Ω) (B : Ω → (ι → Bool) → Prop)
    [∀ ω, DecidablePred (B ω)] :
    ex p (fun x => ∑ ω ∈ Ωs, if B ω x then (1 : ℝ) else 0) = ∑ ω ∈ Ωs, pr p (B ω) := by
  classical
  unfold ex pr
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

end Moments

variable {X Y : Type*} [Fintype Y] [DecidableEq Y]
  {RX : Option X → Option X → Prop} {RY : Option Y → Option Y → Prop}

/-- **Step 1**: on `D`, a configuration `ω` with `G_ω` and `H^β_{U_ω}` gives a join partition
whose non-central clusters have together at most `s + β` points. -/
theorem s100_step1 {s β : ℕ} (hn : 0 < n) (hsβ : ((s + β : ℕ) : ℝ) ≤ p / 2 * n)
    (d : s100X RX p n s) {x : Fin n × Fin n → Bool} (hD : s100D p x) {ω : d.Ω} (hω : ω ∈ d.Ωs)
    (hA : d.A ω x) (hI : d.I ω x) (hH : s100H RY β (d.U ω) x) :
    ∃ f : Fin n → Option (X ⊕ Y), Function.Surjective f ∧
      IsPMorphism (fun u v => x (u, v) = true) (s100Join RX RY) f ∧
      (univ.filter fun v => f v ≠ none).card ≤ s + β := by
  classical
  obtain ⟨Q, hQ, hQU, hQc, hQeq⟩ := hH
  have hXeq := d.eqs ω hω x hA hI hD
  let P : X ⊕ Y → Finset (Fin n) := fun t => Sum.elim (d.P ω) Q t
  have hsub : ∀ a, d.P ω a ⊆ d.U ω := d.sub ω hω
  have hfam : s100Fam P := by
    refine ⟨fun t => ?_, fun t t' htt => ?_⟩
    · rcases t with a | b
      · exact (d.fam ω hω).1 a
      · exact hQ.1 b
    · rcases t with a | b <;> rcases t' with a' | b'
      · exact (d.fam ω hω).2 a a' fun h => htt (h ▸ rfl)
      · exact Finset.disjoint_of_subset_left (hsub a) (hQU b').symm
      · exact Finset.disjoint_of_subset_right (hsub a') (hQU b)
      · exact hQ.2 b b' fun h => htt (h ▸ rfl)
  have heq : s100Eqs (s100Join RX RY) P x := by
    intro t w
    rcases t with a | b
    · change s100InZ x (d.P ω a) w ↔ _
      rw [hXeq a w]
      constructor
      · rintro ⟨c, hc, hw⟩; exact ⟨.inl c, hc, hw⟩
      · rintro ⟨c, hc, hw⟩
        rcases c with c | c
        · exact ⟨c, hc, hw⟩
        · exact absurd trivial hc
    · change s100InZ x (Q b) w ↔ _
      rw [hQeq b w]
      constructor
      · rintro ⟨c, hc, hw⟩; exact ⟨.inr c, hc, hw⟩
      · rintro ⟨c, hc, hw⟩
        rcases c with c | c
        · exact absurd trivial hc
        · exact ⟨c, hc, hw⟩
  -- the union of the clusters
  set T : Finset (Fin n) := d.U ω ∪ univ.biUnion Q with hT
  have hTc : T.card ≤ s + β :=
    (card_union_le _ _).trans (Nat.add_le_add (d.card_U ω hω) hQc)
  have hin : ∀ v, (∃ t, v ∈ P t) → v ∈ T := by
    rintro v ⟨t, ht⟩
    rcases t with a | b
    · exact mem_union_left _ (hsub a ht)
    · exact mem_union_right _ (mem_biUnion.2 ⟨b, mem_univ _, ht⟩)
  have hA' : ∀ u, ∃ v, (∀ t, v ∉ P t) ∧ x (u, v) = true := by
    intro u
    obtain ⟨v, hvT, hv⟩ := s100_succ_out hD u T (by
      have : (T.card : ℝ) ≤ ((s + β : ℕ) : ℝ) := by exact_mod_cast hTc
      linarith)
    exact ⟨v, fun t ht => hvT (hin v ⟨t, ht⟩), hv⟩
  obtain ⟨f, hs, hf, hnone⟩ := s100_partition (s100Join_central RX RY) hn hfam heq hA'
  refine ⟨f, hs, hf, (card_le_card fun v hv => ?_).trans hTc⟩
  simp only [mem_filter, mem_univ, true_and] at hv
  have : ¬ ∀ t, v ∉ P t := fun h => hv ((hnone v).2 h)
  push Not at this
  exact hin v this

/-- **Lemma 100 with its bound, and Lemma 164(a)**, for one `n`: if `s + β ≤ pn/2`,
`E[W] ≤ M` with `M > 0`, `c > 0`, and `Pr(¬H^β_U) ≤ δ` for every `|U| ≤ s`, then the
probability that there is no join partition with non-central clusters of at most `s + β`
points is at most `Pr(¬D) + Pr(W < cM) + δ/c`. -/
theorem S100_bound (hp : 0 ≤ p) (hp1 : p ≤ 1) {s β : ℕ} (hn : 0 < n)
    (hsβ : ((s + β : ℕ) : ℝ) ≤ p / 2 * n) (d : s100X RX p n s) {M c δ : ℝ} (hM : 0 < M)
    (hc : 0 < c) (hEW : ∑ ω ∈ d.Ωs, pr p (fun x => d.A ω x ∧ d.I ω x) ≤ M)
    (hδ : ∀ U : Finset (Fin n), U.card ≤ s → pr p (fun x => ¬ s100H RY β U x) ≤ δ) :
    pr p (fun x => ¬ ∃ f : Fin n → Option (X ⊕ Y), Function.Surjective f ∧
      IsPMorphism (fun u v => x (u, v) = true) (s100Join RX RY) f ∧
      (univ.filter fun v => f v ≠ none).card ≤ s + β) ≤
      pr p (fun x : Fin n × Fin n → Bool => ¬ s100D p x) + pr p (fun x => d.W x < c * M) +
        δ / c := by
  classical
  have hδ0 : 0 ≤ δ := by
    have := hδ ∅ (by simp)
    exact (pr_nonneg (ι := Fin n × Fin n) hp hp1 _).trans this
  -- the count of bad configurations
  let B : (Fin n × Fin n → Bool) → ℝ := fun x =>
    ∑ ω ∈ d.Ωs, if (d.A ω x ∧ d.I ω x) ∧ ¬ s100H RY β (d.U ω) x then 1 else 0
  have hB0 : ∀ x, 0 ≤ B x := fun x => sum_nonneg fun ω _ => by split_ifs <;> norm_num
  have hEB : ex p B ≤ δ * M := by
    have hB : ex p B = ∑ ω ∈ d.Ωs,
        pr p (fun x => (d.A ω x ∧ d.I ω x) ∧ ¬ s100H RY β (d.U ω) x) := s100_ex_count _ _
    rw [hB]
    calc ∑ ω ∈ d.Ωs, pr p (fun x => (d.A ω x ∧ d.I ω x) ∧ ¬ s100H RY β (d.U ω) x)
        ≤ ∑ ω ∈ d.Ωs, pr p (fun x => d.A ω x ∧ d.I ω x) * δ := by
          refine sum_le_sum fun ω hω => ?_
          refine (s100_step2 hp hp1 (d.U ω) (d.depA ω hω) (d.depI ω hω) (d.incI ω hω)
            (s100_H_dep (d.U ω)) (s100_H_incr (d.U ω))).trans ?_
          exact mul_le_mul_of_nonneg_left (hδ _ (d.card_U ω hω)) (pr_nonneg hp hp1 _)
      _ = δ * ∑ ω ∈ d.Ωs, pr p (fun x => d.A ω x ∧ d.I ω x) := by rw [← sum_mul, mul_comm]
      _ ≤ δ * M := mul_le_mul_of_nonneg_left hEW hδ0
  have hmark : pr p (fun x => c * M ≤ B x) ≤ δ / c := by
    refine (s100_markov hp hp1 B hB0 (mul_pos hc hM)).trans ?_
    rw [div_le_div_iff₀ (mul_pos hc hM) hc]
    nlinarith
  have hsub : ∀ x : Fin n × Fin n → Bool, (¬ ∃ f : Fin n → Option (X ⊕ Y),
      Function.Surjective f ∧ IsPMorphism (fun u v => x (u, v) = true) (s100Join RX RY) f ∧
      (univ.filter fun v => f v ≠ none).card ≤ s + β) →
      (¬ s100D p x ∨ d.W x < c * M) ∨ c * M ≤ B x := by
    intro x hx
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨hD, hW⟩, hBx⟩ := hcon
    have hlt : B x < d.W x := lt_of_lt_of_le hBx hW
    -- some configuration has `G_ω` and `H_{U_ω}`
    have : ∃ ω ∈ d.Ωs, (d.A ω x ∧ d.I ω x) ∧ s100H RY β (d.U ω) x := by
      by_contra hno
      push Not at hno
      refine absurd hlt (not_lt.2 (le_of_eq ?_))
      unfold s100X.W
      refine sum_congr rfl fun ω hω => ?_
      by_cases hg : d.A ω x ∧ d.I ω x
      · simp [hg, hno ω hω hg]
      · simp [hg]
    obtain ⟨ω, hω, ⟨hA, hI⟩, hH⟩ := this
    exact hx (s100_step1 hn hsβ d hD hω hA hI hH)
  refine (pr_mono hp hp1 hsub).trans ((pr_or_le hp hp1 _ _).trans ?_)
  have := pr_or_le hp hp1 (fun x => ¬ s100D p x) (fun x => d.W x < c * M)
  linarith

/-- **Lemma 164(a)** (with Lemma 100 for `β ≤ pn/8`): if `ℱ_X` satisfies (X) (configurations
`d n` with `|U_ω| ≤ s_n`, `E[W] ≤ M_n`, `Pr(W < c M_n) → 0`) and `ℱ_Y` satisfies (Y_β)
(`Pr(¬H^β_U) ≤ δ_n → 0` uniformly in `|U| ≤ s_n`), and `s_n + β_n ≤ pn/2` eventually, then with
probability tending to `1` the random frame has a join partition whose non-central clusters have
together at most `s_n + β_n` points. -/
theorem S164a (hp : 0 < p) (hp1 : p ≤ 1) (s β : ℕ → ℕ)
    (hsβ : ∀ᶠ n : ℕ in atTop, ((s n + β n : ℕ) : ℝ) ≤ p / 2 * n)
    (d : ∀ n, s100X RX p n (s n)) (M : ℕ → ℝ) {c : ℝ} (hc : 0 < c)
    (hM : ∀ᶠ n in atTop, 0 < M n ∧ ∑ ω ∈ (d n).Ωs, pr p (fun x => (d n).A ω x ∧ (d n).I ω x)
      ≤ M n)
    (hX3 : Tendsto (fun n => pr p (fun x => (d n).W x < c * M n)) atTop (𝓝 0))
    (δ : ℕ → ℝ) (hδ : ∀ᶠ n in atTop, ∀ U : Finset (Fin n), U.card ≤ s n →
      pr p (fun x => ¬ s100H RY (β n) U x) ≤ δ n) (hδ0 : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => prob p (fun E : Config n => ∃ f : Fin n → Option (X ⊕ Y),
      Function.Surjective f ∧ IsPMorphism (rel E) (s100Join RX RY) f ∧
      ((univ.filter fun v => f v ≠ none).card : ℝ) ≤ s n + β n)) atTop (𝓝 1) := by
  classical
  have hD := s081_tendsto_Ev hp hp1 0 0
  have hD' : Tendsto (fun n => pr p (fun x : Fin n × Fin n → Bool => ¬ s100D p x)) atTop
      (𝓝 0) := by
    refine hD.congr fun n => ?_
    simp only [s100D]
    norm_num
  have hsum : Tendsto (fun n => pr p (fun x : Fin n × Fin n → Bool => ¬ s100D p x) +
      pr p (fun x => (d n).W x < c * M n) + δ n / c) atTop (𝓝 0) := by
    have := (hD'.add hX3).add (hδ0.div_const c)
    simpa using this
  have hle : ∀ᶠ n in atTop, 1 - (pr p (fun x : Fin n × Fin n → Bool => ¬ s100D p x) +
      pr p (fun x => (d n).W x < c * M n) + δ n / c) ≤
      prob p (fun E : Config n => ∃ f : Fin n → Option (X ⊕ Y),
        Function.Surjective f ∧ IsPMorphism (rel E) (s100Join RX RY) f ∧
        ((univ.filter fun v => f v ≠ none).card : ℝ) ≤ s n + β n) := by
    filter_upwards [hsβ, hM, hδ, eventually_ge_atTop 1] with n hn1 hn2 hn3 hn4
    have hb := S100_bound hp.le hp1 (RY := RY) hn4 hn1 (d n) hn2.1 hc hn2.2 hn3
    rw [prob_eq_pr]
    have hc' := pr_add_not (p := p) (fun x : Fin n × Fin n → Bool =>
      ∃ f : Fin n → Option (X ⊕ Y), Function.Surjective f ∧
        IsPMorphism (fun u v => x (u, v) = true) (s100Join RX RY) f ∧
        (univ.filter fun v => f v ≠ none).card ≤ s n + β n)
    have hmono : pr p (fun x : Fin n × Fin n → Bool => ∃ f : Fin n → Option (X ⊕ Y),
        Function.Surjective f ∧ IsPMorphism (fun u v => x (u, v) = true) (s100Join RX RY) f ∧
        (univ.filter fun v => f v ≠ none).card ≤ s n + β n) ≤
        pr p (fun x : Fin n × Fin n → Bool => ∃ f : Fin n → Option (X ⊕ Y),
        Function.Surjective f ∧ IsPMorphism (rel fun u v => x (u, v)) (s100Join RX RY) f ∧
        ((univ.filter fun v => f v ≠ none).card : ℝ) ≤ s n + β n) :=
      pr_mono hp.le hp1 fun x ⟨f, h1, h2, h3⟩ => ⟨f, h1, h2, by exact_mod_cast h3⟩
    linarith
  have hlim : Tendsto (fun n => 1 - (pr p (fun x : Fin n × Fin n → Bool => ¬ s100D p x) +
      pr p (fun x => (d n).W x < c * M n) + δ n / c)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hsum
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds hle
    (Eventually.of_forall fun n => prob_le_one hp.le hp1 _)

/-- **Lemma 100**: if `ℱ_X` satisfies (X) and `ℱ_Y` satisfies (Y_β), with `s_n + β_n ≤ pn/2`
eventually (the book: `s_n = (log n)^C`, `β_n = pn/8`), the join `ℱ_X ⋈ ℱ_Y` is present. -/
theorem S100 (hp : 0 < p) (hp1 : p ≤ 1) (s β : ℕ → ℕ)
    (hsβ : ∀ᶠ n : ℕ in atTop, ((s n + β n : ℕ) : ℝ) ≤ p / 2 * n)
    (d : ∀ n, s100X RX p n (s n)) (M : ℕ → ℝ) {c : ℝ} (hc : 0 < c)
    (hM : ∀ᶠ n in atTop, 0 < M n ∧ ∑ ω ∈ (d n).Ωs, pr p (fun x => (d n).A ω x ∧ (d n).I ω x)
      ≤ M n)
    (hX3 : Tendsto (fun n => pr p (fun x => (d n).W x < c * M n)) atTop (𝓝 0))
    (δ : ℕ → ℝ) (hδ : ∀ᶠ n in atTop, ∀ U : Finset (Fin n), U.card ≤ s n →
      pr p (fun x => ¬ s100H RY (β n) U x) ≤ δ n) (hδ0 : Tendsto δ atTop (𝓝 0)) :
    Present p (s100Join RX RY) := by
  have h := S164a hp hp1 s β hsβ d M hc hM hX3 δ hδ hδ0
  unfold Present
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
    (Eventually.of_forall fun n => prob_mono hp.le hp1 fun E ⟨f, h1, h2, _⟩ => ⟨f, h1, h2⟩)
    (Eventually.of_forall fun n => prob_le_one hp.le hp1 _)

/-- **Lemma 164(a) with Lemma 81** (the first row of Corollary 165): if moreover
`(s_n + β_n)/n → 0`, the join with `r` further complete points is present. -/
theorem S164a_plus (hp : 0 < p) (hp1 : p ≤ 1) (s β : ℕ → ℕ)
    (hsβ : ∀ᶠ n : ℕ in atTop, ((s n + β n : ℕ) : ℝ) ≤ p / 2 * n)
    (hsmall : Tendsto (fun n => ((s n : ℝ) + β n) / n) atTop (𝓝 0))
    (d : ∀ n, s100X RX p n (s n)) (M : ℕ → ℝ) {c : ℝ} (hc : 0 < c)
    (hM : ∀ᶠ n in atTop, 0 < M n ∧ ∑ ω ∈ (d n).Ωs, pr p (fun x => (d n).A ω x ∧ (d n).I ω x)
      ≤ M n)
    (hX3 : Tendsto (fun n => pr p (fun x => (d n).W x < c * M n)) atTop (𝓝 0))
    (δ : ℕ → ℝ) (hδ : ∀ᶠ n in atTop, ∀ U : Finset (Fin n), U.card ≤ s n →
      pr p (fun x => ¬ s100H RY (β n) U x) ≤ δ n) (hδ0 : Tendsto δ atTop (𝓝 0)) (r : ℕ) :
    Present p (s081Plus (s100Join RX RY) r) := by
  classical
  have hp1' := hp1
  refine S081_of_littleO hp hp1 (s100Join_central RX RY) r (fun n => (s n : ℝ) + β n) hsmall ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (S164a hp hp1 s β hsβ d M hc hM hX3 δ hδ hδ0) tendsto_const_nhds
    (Eventually.of_forall fun n => prob_mono hp.le hp1' fun E h => ?_)
    (Eventually.of_forall fun n => prob_le_one hp.le hp1' _)
  obtain ⟨f, h1, h2, h3⟩ := h
  refine ⟨f, h1, h2, ?_⟩
  convert h3 using 3
  ext v; simp

end Modal
