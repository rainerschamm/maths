import Maths.Random.S146Rest
import Maths.Statements.S071
import Maths.Statements.S148

/-!
# S146 (monograph chapter 5, `thm:cut-off-missed-by-anchor`): a cut-off cluster missed by the
anchor is absent

Source: `thesis/statements/146-cut-off-cluster-missed-by-the-anchor.md` and the monograph,
chapter 5, section `sec:seed-anchor-cutoffs`, Theorem `thm:cut-off-missed-by-anchor`. At
`p = 1/2`.

## Statement (book)

`ℱ` has distinct non-central points `s, c, y, b` with: `s` has no loop and `N_s = {s, c, y}`,
`N_c = ∅`, `c ↛ y` (the hypotheses of Theorem 71, `S071Hyp`); `s ↛ b`, `y ↛ b` and
`N_b ⊆ {s, c, y}` (so `N_b = {s, y}` or `{s, c, y}`). Then `Pr(𝒢_n ↠ ℱ) → 0`.

## What is verified

* `S146` (**with one extra hypothesis**): if moreover `c → b` (that is, `N_b = {s, y}`, the
  first of the book's two cases), then `ℱ` is absent at `p = 1/2`; with a central point,
  `χ_ℱ ∈ ML^as \ ML^r` (`S146_chi`). The frame may be any frame (finite or not); "non-central"
  is not used.
* `S146_classes`: the eight six-point classes of the source (3259631, 3276015, 3529975, 3538167,
  3657071, 3800303, 8232315, 8363387; `s017codeFrame 5`, with `(s, c, y, b)` read off the
  source's table) satisfy the hypotheses including `c → b` (checked by `decide`), so all eight
  are absent and their `χ` lie in `ML^as \ ML^r`. So the extra hypothesis costs nothing for the
  classes the theorem was made for.
* **Not verified**: the case `N_b = {s, c, y}` (`c ↛ b`); the rate `n^{-0.170+o(1)}` of the
  book (only the limit `0`); that the eight classes are axiom frames (minimality).

## Proof (a different route from the book's for the part `|P_y| = 1`)

The union bound of Theorem 71 (`Maths/Random/S071Prob.lean`) is kept for the event `D` (a set
of fewer than `m₀` points hit by every point) and for the parts `|P_y| ≥ 2`
(`Maths/Random/S146Rest.lean`: at most `∑ (T₂ + T₃)`, which tends to `0` as in S71).

For a partition with `P_y = {v}`, `S = P_s`, the book restricts the event `E₁(S, v)` by the
pool `Q(S, v)` and bounds the result with a Chernoff bound. Here instead it is reduced to the
event of S151 (`s151Ev`, `Maths/Statements/S148.lean`) with `V = {v}`, after a
*measure-preserving flip* of arrows (`s146flip`): the arrow `u → v` is flipped for every
`u ∉ S ∪ {v}` that sends no arrow into `S` (these are the points of `P_c`, which send none to
`v`; after the flip they send one), for every `u ∉ S ∪ {v}` if `b → y` (so the points of `P_b`
send no arrow to `v` after the flip), and for `u ∈ S` if `s → y`. The flip is an involution that
reads only arrows it does not change, so at `p = 1/2` it preserves probabilities
(`s146_pr_invol`). After the flip, `P_b` lies in the S151 pool of `({v}, S)` and every point
outside `S ∪ {v}` (including those of `P_c`, as `c → b`) sends an arrow into it; so
`s151Ev ({v}, S)` holds (`s146_structure1`). Hence the part `|P_y| = 1` is at most the `a = 1`
part of the S151 sum, `∑_k n C(n-1,k) s151B n 1 k`, which tends to `0` (`s151_sum_tendsto`).
This is the same quantity: the book's exponent `2 + 2 ln γ - 3γ/4 - 3 ln 2 ≤ ln(8/9)` is that of
S151 at `a = 1`.

Why `c → b` is needed by this route: if `c ↛ b`, the points of `P_c` need not send an arrow into
`P_b`, and the S151 event (which asks it of every point outside `V ∪ S`) no longer follows; the
book's pool argument does not need it.

Verified 15 December 2026 (AI session), not reviewed by a person.
-/

namespace Modal.Random

open Finset Filter Topology

/-! ## Measure preservation at `p = 1/2` -/

section Invol

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma s146_af_half (b : Bool) : af (1 / 2 : ℝ) b = 1 / 2 := by
  unfold af; cases b <;> norm_num

omit [DecidableEq ι] in
lemma s146_wt_half (x : ι → Bool) : wt (1 / 2 : ℝ) x = (1 / 2 : ℝ) ^ Fintype.card ι := by
  unfold wt
  rw [Finset.prod_congr rfl (fun i _ => s146_af_half (x i)), prod_const, card_univ]

/-- At `p = 1/2` every involution of the states preserves probabilities. -/
lemma s146_pr_invol (φ : (ι → Bool) → (ι → Bool)) (hφ : Function.Involutive φ)
    (A : (ι → Bool) → Prop) : pr (1 / 2 : ℝ) (fun x => A (φ x)) = pr (1 / 2 : ℝ) A := by
  classical
  unfold pr
  calc ∑ x, (if A (φ x) then wt (1 / 2 : ℝ) x else 0) =
        ∑ x, (if A (φ x) then wt (1 / 2 : ℝ) (φ x) else 0) :=
        sum_congr rfl fun x _ => by rw [s146_wt_half, s146_wt_half]
    _ = ∑ x, (if A x then wt (1 / 2 : ℝ) x else 0) :=
        Equiv.sum_comp (Function.Involutive.toPerm φ hφ) (fun x => if A x then wt (1 / 2 : ℝ) x
          else 0)

end Invol

/-! ## The flip -/

section Flip

variable {n : ℕ}

/-- Which arrows are flipped: arrows `u → v` with `v ∉ S`, `u ≠ v`, and either `u ∉ S` and (`b → y`
or `u` sends no arrow into `S`), or `u ∈ S` and `s → y`. -/
def s146cond (bs bb : Bool) (S : Finset (Fin n)) (v : Fin n) (x : Fin n × Fin n → Bool)
    (i : Fin n × Fin n) : Prop :=
  v ∉ S ∧ i.2 = v ∧ i.1 ≠ v ∧
    ((i.1 ∉ S ∧ (bb = true ∨ ∀ t ∈ S, x (i.1, t) = false)) ∨ (i.1 ∈ S ∧ bs = true))

open Classical in
/-- The flipped state. -/
noncomputable def s146flip (bs bb : Bool) (S : Finset (Fin n)) (v : Fin n)
    (x : Fin n × Fin n → Bool) : Fin n × Fin n → Bool :=
  fun i => if s146cond bs bb S v x i then !x i else x i

lemma s146_flip_ne {bs bb : Bool} {S : Finset (Fin n)} {v : Fin n} (x : Fin n × Fin n → Bool)
    {u w : Fin n} (hw : w ≠ v) : s146flip bs bb S v x (u, w) = x (u, w) := by
  unfold s146flip
  exact ite_eq_right (fun h => hw h.2.1) |>.trans rfl

lemma s146_cond_flip {bs bb : Bool} {S : Finset (Fin n)} {v : Fin n} (x : Fin n × Fin n → Bool)
    (i : Fin n × Fin n) :
    s146cond bs bb S v (s146flip bs bb S v x) i ↔ s146cond bs bb S v x i := by
  unfold s146cond
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, h3, ?_⟩
    rcases h4 with ⟨h5, h6 | h6⟩ | h5
    · exact Or.inl ⟨h5, Or.inl h6⟩
    · refine Or.inl ⟨h5, Or.inr fun t ht => ?_⟩
      rw [← s146_flip_ne x (fun (e : t = v) => h1 (e ▸ ht))]
      exact h6 t ht
    · exact Or.inr h5
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, h3, ?_⟩
    rcases h4 with ⟨h5, h6 | h6⟩ | h5
    · exact Or.inl ⟨h5, Or.inl h6⟩
    · refine Or.inl ⟨h5, Or.inr fun t ht => ?_⟩
      rw [s146_flip_ne x (fun (e : t = v) => h1 (e ▸ ht))]
      exact h6 t ht
    · exact Or.inr h5

lemma s146_flip_invol (bs bb : Bool) (S : Finset (Fin n)) (v : Fin n) :
    Function.Involutive (s146flip bs bb S v) := by
  classical
  intro x
  funext i
  have hc := s146_cond_flip (bs := bs) (bb := bb) (S := S) (v := v) x i
  by_cases h : s146cond bs bb S v x i
  · have h' := hc.2 h
    simp only [s146flip] at h' ⊢
    simp [h, h']
  · have h' : ¬ s146cond bs bb S v (s146flip bs bb S v x) i := fun h'' => h (hc.1 h'')
    simp only [s146flip] at h' ⊢
    simp [h, h']

end Flip

/-! ## The hypotheses and the structure of a partition -/

/-- The hypotheses of Theorem 146 as in the book: those of Theorem 71 for `s, c, y`, a fourth
point `b` with `s ↛ b`, `y ↛ b` and `N_b ⊆ {s, c, y}`. -/
structure S146Hyp {X : Type*} (RF : X → X → Prop) (s c y b : X) : Prop where
  h71 : S071Hyp RF s c y
  hbs : b ≠ s
  hbc : b ≠ c
  hby : b ≠ y
  hsb : ¬ RF s b
  hyb : ¬ RF y b
  hNb : ∀ t, ¬ RF t b → t = s ∨ t = c ∨ t = y

section Structure

variable {n : ℕ} {X : Type*} {RF : X → X → Prop} {s c y b : X}

open Classical in
/-- The structure of Theorem 71, with the fibres of `s` and `y` given explicitly (the proof of
`s071_structure`). -/
theorem s146_structure71 (H : S071Hyp RF s c y) {x : Fin n × Fin n → Bool} {f : Fin n → X}
    (hsurj : Function.Surjective f) (hf : IsPMorphism (fun u v => x (u, v) = true) RF f) :
    s071Ev (RF s y) (univ.filter fun u => f u = s) (univ.filter fun u => f u = y) x := by
  classical
  have hno : ∀ u v, ¬ RF (f u) (f v) → x (u, v) = false := fun u v h => by
    by_contra h'
    exact h (hf.forth u v (by simpa using h'))
  have hyes : ∀ u t, RF (f u) t → ∃ v, f v = t ∧ x (u, v) = true := fun u t h => by
    obtain ⟨v, huv, hv⟩ := hf.back u t h
    exact ⟨v, hv, huv⟩
  set S := univ.filter fun u => f u = s with hSdef
  set Y := univ.filter fun u => f u = y with hYdef
  have mS : ∀ u, u ∈ S ↔ f u = s := fun u => by simp [S]
  have mY : ∀ u, u ∈ Y ↔ f u = y := fun u => by simp [Y]
  have hcls : ∀ u, u ∈ s055cls x S ↔ (f u = c ∨ f u = y) := by
    intro u
    rw [s055_mem_cls, s055_mem_Z, mS]
    constructor
    · rintro ⟨h1, h2⟩
      by_contra h3
      push Not at h3
      have hR : RF (f u) s := by
        by_contra hR
        rcases (H.hN (f u)).1 hR with h | h | h
        · exact h2 h
        · exact h3.1 h
        · exact h3.2 h
      obtain ⟨v, hv, hx⟩ := hyes u s hR
      rw [h1 v ((mS v).2 hv)] at hx
      exact Bool.false_ne_true hx
    · intro h
      have hR : ¬ RF (f u) s := (H.hN (f u)).2 (Or.inr h)
      refine ⟨fun v hv => hno u v (by rw [(mS v).1 hv]; exact hR), ?_⟩
      rcases h with h | h
      · rw [h]; exact H.hsc.symm
      · rw [h]; exact H.hsy.symm
  have hC : ∀ u, u ∈ s055cls x S \ Y ↔ f u = c := by
    intro u
    rw [Finset.mem_sdiff, hcls, mY]
    constructor
    · rintro ⟨h | h, h'⟩
      · exact h
      · exact absurd h h'
    · intro h
      exact ⟨Or.inl h, fun h' => H.hcy (h.symm.trans h')⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨u, hu⟩ := hsurj s; exact ⟨u, (mS u).2 hu⟩
  · intro u hu v hv
    exact hno u v (by rw [(mS u).1 hu, (mS v).1 hv]; exact (H.hN s).2 (Or.inl rfl))
  · intro u hu
    exact (hcls u).2 (Or.inr ((mY u).1 hu))
  · obtain ⟨u, hu⟩ := hsurj y; exact ⟨u, (mY u).2 hu⟩
  · intro u hu v hv
    exact hno u v (by rw [(hC u).1 hu, (mY v).1 hv]; exact H.hcy')
  · refine ⟨fun hP u hu => ?_, fun hP u hu v hv => ?_⟩
    · obtain ⟨v, hv, hx⟩ := hyes u y (by rw [(mS u).1 hu]; exact hP)
      exact ⟨v, (mY v).2 hv, hx⟩
    · exact hno u v (by rw [(mS u).1 hu, (mY v).1 hv]; exact hP)
  · intro u
    obtain ⟨v, hv, hx⟩ := hyes u c (H.hc (f u))
    exact ⟨v, (hC v).2 hv, hx⟩

open Classical in
/-- **The structure of a partition with `P_y = {v}`**: after the flip, the S151 event holds for
`V = {v}` and `S = P_s`. -/
theorem s146_structure1 (H : S146Hyp RF s c y b) (hcb : RF c b) {x : Fin n × Fin n → Bool}
    {f : Fin n → X} (hsurj : Function.Surjective f)
    (hf : IsPMorphism (fun u v => x (u, v) = true) RF f) {v : Fin n}
    (hv : ∀ u, f u = y ↔ u = v) :
    v ∉ univ.filter (fun u => f u = s) ∧ (univ.filter fun u => f u = s).Nonempty ∧
      s151Ev (s151R (s146flip (decide (RF s y)) (decide (RF b y))
        (univ.filter fun u => f u = s) v x)) {v} (univ.filter fun u => f u = s) := by
  classical
  have H71 := H.h71
  have hno : ∀ u w, ¬ RF (f u) (f w) → x (u, w) = false := fun u w h => by
    by_contra h'
    exact h (hf.forth u w (by simpa using h'))
  have hyes : ∀ u t, RF (f u) t → ∃ w, f w = t ∧ x (u, w) = true := fun u t h => by
    obtain ⟨w, huw, hw⟩ := hf.back u t h
    exact ⟨w, hw, huw⟩
  set S := univ.filter fun u => f u = s with hSdef
  set bs := decide (RF s y) with hbsdef
  set bb := decide (RF b y) with hbbdef
  set x' := s146flip bs bb S v x with hx'def
  have mS : ∀ u, u ∈ S ↔ f u = s := fun u => by simp [S]
  have hfv : f v = y := (hv v).2 rfl
  have hvS : v ∉ S := fun h => H71.hsy (((mS v).1 h).symm.trans hfv)
  have hne : ∀ u w, w ≠ v → x' (u, w) = x (u, w) := fun u w hw => s146_flip_ne x hw
  -- the frame facts
  have hRbs : RF b s := by
    by_contra h
    rcases (H71.hN b).1 h with h | h | h
    · exact H.hbs h
    · exact H.hbc h
    · exact H.hby h
  have hss : ¬ RF s s := (H71.hN s).2 (Or.inl rfl)
  have hys : ¬ RF y s := (H71.hN y).2 (Or.inr (Or.inr rfl))
  have hcs : ¬ RF c s := (H71.hN c).2 (Or.inr (Or.inl rfl))
  -- the arrow `u → v` for a point of `S`
  have hSv : ∀ u ∈ S, x (u, v) = bs := by
    intro u hu
    have hfu := (mS u).1 hu
    by_cases hsy : RF s y
    · obtain ⟨w, hw, hx⟩ := hyes u y (by rw [hfu]; exact hsy)
      rw [(hv w).1 hw] at hx
      rw [hx, hbsdef]; simp [hsy]
    · rw [hno u v (by rw [hfu, hfv]; exact hsy), hbsdef]; simp [hsy]
  -- the pool
  have hpool : ∀ q, f q = b → s151Pool (s151R x') {v} S q := by
    intro q hq
    have hqv : q ≠ v := fun e => H.hby (hq.symm.trans (e ▸ hfv))
    have hqS : q ∉ S := fun h => H.hbs (hq.symm.trans ((mS q).1 h))
    refine ⟨by simp [hqv], hqS, ?_, ?_⟩
    · intro w hw
      rw [mem_singleton] at hw
      subst hw
      refine ⟨?_, ?_⟩
      · -- `x (q, v) = bb`, and the flip happens iff `bb`
        have hqx : x (q, w) = bb := by
          by_cases hby' : RF b y
          · obtain ⟨w', hw', hx⟩ := hyes q y (by rw [hq]; exact hby')
            rw [(hv w').1 hw'] at hx
            rw [hx, hbbdef]; simp [hby']
          · rw [hno q w (by rw [hq, hfv]; exact hby'), hbbdef]; simp [hby']
        have hsee : ¬ ∀ t ∈ S, x (q, t) = false := by
          intro hall
          obtain ⟨w', hw', hx⟩ := hyes q s (by rw [hq]; exact hRbs)
          rw [hall w' ((mS w').2 hw')] at hx
          exact Bool.false_ne_true hx
        have hcond : s146cond bs bb S w x (q, w) ↔ bb = true := by
          unfold s146cond
          simp only [true_and]
          constructor
          · rintro ⟨-, -, (⟨-, h | h⟩ | ⟨h, -⟩)⟩
            · exact h
            · exact absurd h hsee
            · exact absurd h hqS
          · intro h
            exact ⟨hvS, hqv, Or.inl ⟨hqS, Or.inl h⟩⟩
        simp only [s151R, x', s146flip]
        by_cases hbb : bb = true
        · rw [ite_eq_left (hcond.2 hbb), hqx, hbb]; simp
        · rw [ite_eq_right (fun h => hbb (hcond.1 h)), hqx]; simpa using hbb
      · simp only [s151R]
        rw [hne w q hqv, hno w q (by rw [hfv, hq]; exact H.hyb)]
        simp
    · intro t ht
      simp only [s151R]
      rw [hne t q hqv, hno t q (by rw [(mS t).1 ht, hq]; exact H.hsb)]
      simp
  refine ⟨hvS, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨u, hu⟩ := hsurj s; exact ⟨u, (mS u).2 hu⟩
  · -- `S` independent
    intro u hu w hw
    have hwv : w ≠ v := fun e => hvS (e ▸ hw)
    simp only [s151R]
    rw [hne u w hwv, hno u w (by rw [(mS u).1 hu, (mS w).1 hw]; exact hss)]
    simp
  · -- no arrow from `v` into `S`
    intro u hu w hw
    rw [mem_singleton] at hu
    subst hu
    have hwv : w ≠ u := fun e => hvS (e ▸ hw)
    simp only [s151R]
    rw [hne u w hwv, hno u w (by rw [hfv, (mS w).1 hw]; exact hys)]
    simp
  · -- no arrow from `S` to `v` after the flip
    intro u hu w hw
    rw [mem_singleton] at hw
    subst hw
    have huv : u ≠ w := fun e => hvS (e ▸ hu)
    have hcond : s146cond bs bb S w x (u, w) ↔ bs = true := by
      unfold s146cond
      simp only [true_and]
      constructor
      · rintro ⟨-, -, (⟨h, -⟩ | ⟨-, h⟩)⟩
        · exact absurd hu h
        · exact h
      · intro h
        exact ⟨hvS, huv, Or.inr ⟨hu, h⟩⟩
    simp only [s151R, x', s146flip]
    by_cases hb : bs = true
    · rw [ite_eq_left (hcond.2 hb), hSv u hu, hb]; simp
    · rw [ite_eq_right (fun h => hb (hcond.1 h)), hSv u hu]; simpa using hb
  · -- every point outside `{v} ∪ S` has an arrow into `{v} ∪ S`
    intro u huv huS
    have huv' : u ≠ v := by simpa using huv
    by_cases hR : RF (f u) s
    · obtain ⟨w, hw, hx⟩ := hyes u s hR
      have hwS : w ∈ S := (mS w).2 hw
      refine ⟨w, mem_union_right _ hwS, ?_⟩
      simp only [s151R]
      rw [hne u w (fun e => hvS (e ▸ hwS)), hx]
    · have hfu : f u = c := by
        rcases (H71.hN (f u)).1 hR with h | h | h
        · exact absurd ((mS u).2 h) huS
        · exact h
        · exact absurd ((hv u).1 h) huv'
      have hxuv : x (u, v) = false := hno u v (by rw [hfu, hfv]; exact H71.hcy')
      have hall : ∀ t ∈ S, x (u, t) = false := fun t ht =>
        hno u t (by rw [hfu, (mS t).1 ht]; exact hcs)
      have hcond : s146cond bs bb S v x (u, v) := ⟨hvS, rfl, huv', Or.inl ⟨huS, Or.inr hall⟩⟩
      refine ⟨v, mem_union_left _ (mem_singleton_self v), ?_⟩
      simp only [s151R, x', s146flip]
      rw [ite_eq_left hcond, hxuv]; rfl
  · -- the pool is non-empty
    obtain ⟨q, hq⟩ := hsurj b
    exact ⟨q, hpool q hq⟩
  · -- every point outside `{v} ∪ S` sends an arrow into the pool
    intro u huv huS
    have huv' : u ≠ v := by simpa using huv
    have hRb : RF (f u) b := by
      by_contra h
      rcases H.hNb (f u) h with h' | h' | h'
      · exact huS ((mS u).2 h')
      · exact h (h' ▸ hcb)
      · exact huv' ((hv u).1 h')
    obtain ⟨q, hq, hx⟩ := hyes u b hRb
    refine ⟨q, hpool q hq, ?_⟩
    have hqv : q ≠ v := fun e => H.hby (hq.symm.trans (e ▸ hfv))
    simp only [s151R]
    rw [hne u q hqv, hx]

end Structure

/-! ## The union bound -/

section Union

variable {n : ℕ}

/-- The event for a pair `(V, S)`: `V = {v}` and, after the flip, the S151 event. -/
def s146A (bs bb : Bool) (VS : Finset (Fin n) × Finset (Fin n)) (x : Fin n × Fin n → Bool) :
    Prop :=
  ∃ v, VS.1 = {v} ∧ v ∉ VS.2 ∧ VS.2.Nonempty ∧
    s151Ev (s151R (s146flip bs bb VS.2 v x)) VS.1 VS.2

lemma s146_pr_A (bs bb : Bool) (VS : Finset (Fin n) × Finset (Fin n)) :
    pr (1 / 2 : ℝ) (s146A bs bb VS) ≤
      if Disjoint VS.1 VS.2 ∧ VS.1.Nonempty ∧ VS.2.Nonempty then
        s151B n VS.1.card VS.2.card else 0 := by
  classical
  obtain ⟨V, S⟩ := VS
  by_cases h : ∃ v, V = {v} ∧ v ∉ S ∧ S.Nonempty
  · obtain ⟨v, rfl, hvS, hS⟩ := h
    have hd : Disjoint ({v} : Finset (Fin n)) S := disjoint_singleton_left.2 hvS
    rw [ite_eq_left ⟨hd, singleton_nonempty v, hS⟩]
    have e : pr (1 / 2 : ℝ) (s146A bs bb ({v}, S)) = pr (1 / 2 : ℝ)
        (fun x => s151Ev (s151R (s146flip bs bb S v x)) {v} S) := by
      refine pr_congr fun x => ⟨?_, fun h => ⟨v, rfl, hvS, hS, h⟩⟩
      rintro ⟨w, hw, -, -, h⟩
      have : w = v := (singleton_inj.1 hw).symm
      subst this
      exact h
    rw [e, s146_pr_invol (s146flip bs bb S v) (s146_flip_invol bs bb S v)
      (fun x => s151Ev (s151R x) {v} S)]
    have hθ := s151θ_nonneg n ({v} : Finset (Fin n)).card S.card (by simp)
    have h1 := s151_bound1 hd
    have h2 := s151_bound2 hd hθ
    unfold s151B
    rw [mul_min_of_nonneg _ _ (by positivity)]
    exact le_min h1 h2
  · have h0 : pr (1 / 2 : ℝ) (s146A bs bb (V, S)) = 0 :=
      s071_pr_false fun x ⟨v, hv, hvS, hS, _⟩ => h ⟨v, hv, hvS, hS⟩
    rw [h0]
    split_ifs with hc
    · exact s151B_nonneg n S.card (card_pos.2 hc.2.1)
    · exact le_rfl

/-- The sum over the pairs is at most the S151 sum. -/
lemma s146_sum_A (bs bb : Bool) :
    ∑ VS : Finset (Fin n) × Finset (Fin n), pr (1 / 2 : ℝ) (s146A bs bb VS) ≤
      ∑ a ∈ Icc 1 n, ∑ b ∈ Icc 1 (n - a),
        ((n.choose a : ℝ) * ((n - a).choose b : ℝ)) * s151B n a b := by
  classical
  refine (sum_le_sum fun VS _ => s146_pr_A bs bb VS).trans (le_of_eq ?_)
  rw [← s021_pair_sum (fun k w => s151B n k w)]
  exact Fintype.sum_prod_type' (fun (V S : Finset (Fin n)) =>
    if Disjoint V S ∧ V.Nonempty ∧ S.Nonempty then s151B n V.card S.card else 0)

/-- **The union bound of Theorem 146**: `D`, the triples with `|Y| ≥ 2`, and the pairs
`({v}, S)` of the S151 sum. -/
theorem s146_prob_le {X : Type*} {RF : X → X → Prop} {s c y b : X} (H : S146Hyp RF s c y b)
    (hcb : RF c b) (m0 n : ℕ) :
    prob (1 / 2 : ℝ) (fun E : Config n => MapsOnto (rel E) RF) ≤
      (∑ j ∈ range m0, (n.choose j : ℝ) * (1 - (1 / 2 : ℝ) ^ j) ^ n) + s146Triple2 n m0 +
        ∑ a ∈ Icc 1 n, ∑ b ∈ Icc 1 (n - a),
          ((n.choose a : ℝ) * ((n - a).choose b : ℝ)) * s151B n a b := by
  classical
  set bs := decide (RF s y)
  set bb := decide (RF b y)
  set Trip := (univ : Finset (Finset (Fin n))) ×ˢ (univ : Finset (Finset (Fin n))) ×ˢ
    (univ : Finset (Finset (Fin n))) with hTrip
  rw [prob_eq_pr]
  have hsub : ∀ x : Fin n × Fin n → Bool, MapsOnto (rel fun u v => x (u, v)) RF →
      s071D m0 x ∨ (∃ T ∈ Trip, s071Ev3 (RF s y) m0 T.1 T.2.1 T.2.2 x ∧ 2 ≤ T.2.2.card) ∨
        ∃ VS ∈ (univ : Finset (Finset (Fin n) × Finset (Fin n))), s146A bs bb VS x := by
    intro x hx
    obtain ⟨f, hsurj, hf⟩ := hx
    have hf' : IsPMorphism (fun u v => x (u, v) = true) RF f := hf
    set S := univ.filter fun u => f u = s
    set Y := univ.filter fun u => f u = y with hYdef
    have hEv := s146_structure71 H.h71 hsurj hf'
    by_cases h1 : Y.card = 1
    · obtain ⟨v, hv⟩ := card_eq_one.1 h1
      have hv' : ∀ u, f u = y ↔ u = v := fun u => by
        have := congrArg (u ∈ ·) hv
        simpa [Y] using this
      obtain ⟨hvS, hS, hE⟩ := s146_structure1 H hcb hsurj hf' hv'
      exact Or.inr (Or.inr ⟨({v}, S), mem_univ _, v, rfl, hvS, hS, hE⟩)
    · have h2 : 2 ≤ Y.card := by
        have := card_pos.2 (show Y.Nonempty from hEv.2.2.2.1)
        omega
      obtain ⟨hS, hI, hYZ, hY, hNo, hPat, hall⟩ := hEv
      by_cases hm : (s055cls x S \ Y).card < m0
      · exact Or.inl ⟨s055cls x S \ Y, by simp [hm], hall⟩
      · exact Or.inr (Or.inl ⟨(S, s055cls x S, Y), by simp [hTrip], ⟨hS, hY, hYZ,
          Nat.le_of_not_lt hm, ⟨hI, rfl⟩, hNo, hPat⟩, h2⟩)
  refine (pr_mono (by norm_num) (by norm_num) hsub).trans ?_
  have h1 := pr_or_le (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (s071D m0)
    (fun x => (∃ T ∈ Trip, s071Ev3 (RF s y) m0 T.1 T.2.1 T.2.2 x ∧ 2 ≤ T.2.2.card) ∨
      ∃ VS ∈ (univ : Finset (Finset (Fin n) × Finset (Fin n))), s146A bs bb VS x)
  have h2 := pr_or_le (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    (fun x => ∃ T ∈ Trip, s071Ev3 (RF s y) m0 T.1 T.2.1 T.2.2 x ∧ 2 ≤ T.2.2.card)
    (fun x => ∃ VS ∈ (univ : Finset (Finset (Fin n) × Finset (Fin n))), s146A bs bb VS x)
  have h3 := s071_pr_D_le (n := n) m0
  have h4 := (s071_pr_exists_le Trip (fun T x => s071Ev3 (RF s y) m0 T.1 T.2.1 T.2.2 x ∧
    2 ≤ T.2.2.card)).trans (s146_sum_triples m0 (RF s y))
  have h5 := (s071_pr_exists_le (univ : Finset (Finset (Fin n) × Finset (Fin n)))
    (s146A bs bb)).trans (s146_sum_A bs bb)
  linarith

end Union

/-! ## Theorem 146 -/

/-- **Theorem 146** (`thm:cut-off-missed-by-anchor`), with the extra hypothesis `c → b`: the frame
is absent at `p = 1/2`. -/
theorem S146 {X : Type*} {RF : X → X → Prop} {s c y b : X} (H : S146Hyp RF s c y b)
    (hcb : RF c b) : Absent (1 / 2 : ℝ) RF := by
  have hlim : Tendsto (fun n : ℕ => s071Rem n + ∑ a ∈ Icc 1 n, ∑ b ∈ Icc 1 (n - a),
      ((n.choose a : ℝ) * ((n - a).choose b : ℝ)) * s151B n a b) atTop (𝓝 0) := by
    simpa using s071_rem_tendsto.add s151_sum_tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n => prob_nonneg (by norm_num) (by norm_num) _) fun n => ?_
  refine (s146_prob_le H hcb (s071m0 n) n).trans ?_
  have h2 := s146_triple2_le n (s071m0 n)
  unfold s071Rem
  linarith

/-- **Theorem 146**, logic form: for a finite frame with a central point, `χ_ℱ ∈ ML^as \ ML^r`. -/
theorem S146_chi {X : Type*} [Fintype X] {RF : X → X → Prop} {x s c y b : X}
    (hx : IsCentral RF x) (H : S146Hyp RF s c y b) (hcb : RF c b) :
    chi RF ∈ MLas (1 / 2 : ℝ) X ∧ chi RF ∉ MLr X :=
  ⟨(chi_mem_MLas_iff_absent (by norm_num) (by norm_num) RF).2 (S146 H hcb),
    (chi_notMem_MLr_iff RF).2 ⟨x, hx⟩⟩

/-! ## The eight six-point classes -/

/-- The hypotheses (with `c → b`) for the eight classes of the source, with `(s, c, y, b)` read
off its table (`some i` is `y_{i+1}`). -/
theorem S146_classes_hyp :
    (S146Hyp (s017codeFrame 5 3259631) (some 3) (some 1) (some 4) (some 2) ∧
      s017codeFrame 5 3259631 (some 1) (some 2)) ∧
    (S146Hyp (s017codeFrame 5 3276015) (some 3) (some 1) (some 4) (some 2) ∧
      s017codeFrame 5 3276015 (some 1) (some 2)) ∧
    (S146Hyp (s017codeFrame 5 3529975) (some 4) (some 1) (some 3) (some 2) ∧
      s017codeFrame 5 3529975 (some 1) (some 2)) ∧
    (S146Hyp (s017codeFrame 5 3538167) (some 4) (some 1) (some 3) (some 2) ∧
      s017codeFrame 5 3538167 (some 1) (some 2)) ∧
    (S146Hyp (s017codeFrame 5 3657071) (some 2) (some 1) (some 4) (some 3) ∧
      s017codeFrame 5 3657071 (some 1) (some 3)) ∧
    (S146Hyp (s017codeFrame 5 3800303) (some 3) (some 1) (some 4) (some 2) ∧
      s017codeFrame 5 3800303 (some 1) (some 2)) ∧
    (S146Hyp (s017codeFrame 5 8232315) (some 4) (some 1) (some 2) (some 3) ∧
      s017codeFrame 5 8232315 (some 1) (some 3)) ∧
    (S146Hyp (s017codeFrame 5 8363387) (some 4) (some 1) (some 2) (some 3) ∧
      s017codeFrame 5 8363387 (some 1) (some 3)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    first | decide | (constructor <;> first | decide | (constructor <;> decide))

/-- **Corollary**: the eight classes are absent at `p = 1/2`, and their `χ` lie in
`ML^as \ ML^r`. -/
theorem S146_classes :
    (Absent (1 / 2 : ℝ) (s017codeFrame 5 3259631) ∧ Absent (1 / 2 : ℝ) (s017codeFrame 5 3276015) ∧
      Absent (1 / 2 : ℝ) (s017codeFrame 5 3529975) ∧
      Absent (1 / 2 : ℝ) (s017codeFrame 5 3538167) ∧
      Absent (1 / 2 : ℝ) (s017codeFrame 5 3657071) ∧
      Absent (1 / 2 : ℝ) (s017codeFrame 5 3800303) ∧
      Absent (1 / 2 : ℝ) (s017codeFrame 5 8232315) ∧
      Absent (1 / 2 : ℝ) (s017codeFrame 5 8363387)) ∧
    (∀ code ∈ ({3259631, 3276015, 3529975, 3538167, 3657071, 3800303, 8232315, 8363387} :
      Finset ℕ), chi (s017codeFrame 5 code) ∈ MLas (1 / 2 : ℝ) (Option (Fin 5)) ∧
        chi (s017codeFrame 5 code) ∉ MLr (Option (Fin 5))) := by
  obtain ⟨⟨h1, k1⟩, ⟨h2, k2⟩, ⟨h3, k3⟩, ⟨h4, k4⟩, ⟨h5, k5⟩, ⟨h6, k6⟩, ⟨h7, k7⟩, ⟨h8, k8⟩⟩ :=
    S146_classes_hyp
  refine ⟨⟨S146 h1 k1, S146 h2 k2, S146 h3 k3, S146 h4 k4, S146 h5 k5, S146 h6 k6, S146 h7 k7,
    S146 h8 k8⟩, ?_⟩
  intro code hcode
  simp only [mem_insert, mem_singleton] at hcode
  rcases hcode with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact S146_chi (s017codeFrame_central 5 _) h1 k1
  · exact S146_chi (s017codeFrame_central 5 _) h2 k2
  · exact S146_chi (s017codeFrame_central 5 _) h3 k3
  · exact S146_chi (s017codeFrame_central 5 _) h4 k4
  · exact S146_chi (s017codeFrame_central 5 _) h5 k5
  · exact S146_chi (s017codeFrame_central 5 _) h6 k6
  · exact S146_chi (s017codeFrame_central 5 _) h7 k7
  · exact S146_chi (s017codeFrame_central 5 _) h8 k8

end Modal.Random
