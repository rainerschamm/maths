import Maths.Statements.S198

/-!
# S199(a) (monograph Theorem 10.41(a), `thm:simple-share`): the chain of points that each miss a
cell

Notation as in `Maths/Statements/S197.lean` and `S198.lean`: `ℱ` is a frame `R` on a finite type
`W` with a central point `x`; its *non-central points* are the points other than `x`; `ℱ` is
*simple* (`S225Simple R x`) if it has no sink and no proper congruence; `z` is a non-central
point without arrows to non-central points (Lemma 10.38, `s197_point_z`). A point *misses* a set
if it has no arrow to a point of the set.

**Theorem 199(a).** Let `ℱ` be simple with `k` non-central points and `m` with `k - m > 2^m`. Then
there are distinct non-central points `w 0 = z, w 1, …, w m` such that for `j < m` the point
`w (j+1)` misses a non-empty *cell* of the points `w 0, …, w j`: the set of all non-central points
other than `w 0, …, w j` that have the same arrows to `w 0, …, w j` as a given such point `c`.

* `s199_step`: one step. If `T` is a set of non-central points and more than `2^{|T|}`
  non-central points lie outside `T`, then some non-central `u ∉ T` misses the cell of some
  non-central `c ∉ T` (the points outside `T` with the same arrows into `T` as `c`).
* `S199a`: the chain, as `w : ℕ → W` (only `w 0, …, w m` matter), with the book's hypothesis
  `m + 2^m < k`. The book's indices are shifted by one: its `w_{j}` is `w (j-1)` here, and its
  cell of level `j` is the cell of `w 0, …, w (j-1)`.

**Proof.** The book's. In `s199_step` the division into `{x}`, the points `{t}` (`t ∈ T`) and the
cells is the division into the fibres of one map (`s197Div`); it has two blocks (`x` and a
non-central point) and, by the pigeonhole principle, a cell with two points, so it is not a
congruence; the failure of the congruence condition (`IsCongruence`, the back condition) can only
come from two points of one cell and an arrow into a cell. The chain is built by recursion, each
step choosing a point given by `s199_step` (`s199Seq`).

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Modal.S225

variable {W : Type*} {R : W → W → Prop} {x : W}

/-- The property of the step: `u ∉ T` is non-central and misses the cell of a non-central
`c ∉ T`. -/
def s199Good (R : W → W → Prop) (x : W) (T : Finset W) (u : W) : Prop :=
  u ≠ x ∧ u ∉ T ∧ ∃ c, c ≠ x ∧ c ∉ T ∧
    ∀ v, v ≠ x → v ∉ T → (∀ t ∈ T, R v t ↔ R c t) → ¬ R u v

/-- **One step of Theorem 199(a).** -/
theorem s199_step [Fintype W] [DecidableEq W] (hx : IsCentral R x) (hs : S225Simple R x)
    (T : Finset W)
    (_hxT : x ∉ T) (hcard : 2 ^ T.card < (univ.filter fun v => v ≠ x ∧ v ∉ T).card) :
    ∃ u, s199Good R x T u := by
  classical
  by_contra hno
  simp only [s199Good, not_exists, not_and, not_forall, not_not] at hno
  let f : W → W ⊕ Set W := fun a =>
    if a = x ∨ a ∈ T then Sum.inl a else Sum.inr {t | t ∈ T ∧ R a t}
  have hfs : ∀ a, (a = x ∨ a ∈ T) → f a = Sum.inl a := fun a h => by simp [f, h]
  have hfc : ∀ a, ¬ (a = x ∨ a ∈ T) → f a = Sum.inr {t | t ∈ T ∧ R a t} := fun a h => by
    simp only [f]; rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
  have hset : ∀ a b, ¬ (a = x ∨ a ∈ T) → ¬ (b = x ∨ b ∈ T) →
      (f a = f b ↔ ∀ t ∈ T, R a t ↔ R b t) := fun a b ha hb => by
    rw [hfc a ha, hfc b hb, Sum.inr.injEq]
    constructor
    · intro h t ht
      have := congrArg (fun S : Set W => t ∈ S) h
      simpa [ht] using this
    · intro h
      ext t
      simp only [Set.mem_ofPred_eq]
      exact ⟨fun ⟨ht, h1⟩ => ⟨ht, (h t ht).1 h1⟩, fun ⟨ht, h1⟩ => ⟨ht, (h t ht).2 h1⟩⟩
  have hsp : ∀ a b, (a = x ∨ a ∈ T) → f a = f b → b = a := fun a b ha hab => by
    rw [hfs a ha] at hab
    by_cases hb : b = x ∨ b ∈ T
    · rw [hfs b hb] at hab
      exact (Sum.inl.inj hab).symm
    · rw [hfc b hb] at hab
      exact absurd hab (by simp)
  obtain ⟨v0, hv0⟩ : (univ.filter fun v => v ≠ x ∧ v ∉ T).Nonempty := by
    rw [← Finset.card_pos]; exact lt_of_le_of_lt (Nat.zero_le _) hcard
  have hv0' := (Finset.mem_filter.1 hv0).2
  refine s197_not_proper hs (s := s197Div f) ?_ ⟨fun h => ?_, fun h => ?_⟩
  · intro u u' v huu' huv
    simp only [s197Div_iff] at huu' ⊢
    by_cases hu : u = x ∨ u ∈ T
    · obtain rfl := hsp u u' hu huu'
      exact ⟨v, huv, rfl⟩
    have hu' : ¬ (u' = x ∨ u' ∈ T) := fun h' => hu (hsp u' u h' huu'.symm ▸ h')
    have hsame := (hset u u' hu hu').1 huu'
    by_cases hv : v = x
    · exact ⟨x, (hx.2 u').2, by rw [hv]⟩
    by_cases hvT : v ∈ T
    · exact ⟨v, (hsame v hvT).1 huv, rfl⟩
    push Not at hu'
    obtain ⟨v', hv'x, hv'T, hv's, hR⟩ := hno u' hu'.1 hu'.2 v hv hvT
    refine ⟨v', hR, ?_⟩
    have hv1 : ¬ (v = x ∨ v ∈ T) := by push Not; exact ⟨hv, hvT⟩
    have hv2 : ¬ (v' = x ∨ v' ∈ T) := by push Not; exact ⟨hv'x, hv'T⟩
    exact (hset v v' hv1 hv2).2 fun t ht => (hv's t ht).symm
  · have h1 := h x v0
    simp only [s197Div_iff] at h1
    have := hsp x v0 (Or.inl rfl) h1
    exact hv0'.1 this
  · let g : W → ({t // t ∈ T} → Bool) := fun v t => decide (R v t)
    have hmaps : ∀ a ∈ (univ.filter fun v => v ≠ x ∧ v ∉ T),
        g a ∈ (univ : Finset ({t // t ∈ T} → Bool)) := fun _ _ => mem_univ _
    have hc : (univ : Finset ({t // t ∈ T} → Bool)).card <
        (univ.filter fun v => v ≠ x ∧ v ∉ T).card := by
      rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]; exact hcard
    obtain ⟨a, ha, b, hb, hab, hg⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc hmaps
    have ha' := (Finset.mem_filter.1 ha).2
    have hb' := (Finset.mem_filter.1 hb).2
    refine hab (h a b ?_)
    simp only [s197Div_iff]
    have hna : ¬ (a = x ∨ a ∈ T) := by push Not; exact ha'
    have hnb : ¬ (b = x ∨ b ∈ T) := by push Not; exact hb'
    refine (hset a b hna hnb).2 fun t ht => ?_
    have := congrFun hg ⟨t, ht⟩
    simpa [g] using this

/-! ## The chain -/

open Classical in
/-- The next point of the chain: a point given by `s199_step`, if there is one. -/
noncomputable def s199Next (R : W → W → Prop) (x z : W) (T : Finset W) : W :=
  if h : ∃ u, s199Good R x T u then h.choose else z

open Classical in
/-- The chain, built step by step: `s199Seq R x z j i` is the `i`-th point after `j` steps
(`i ≤ j`). -/
noncomputable def s199Seq (R : W → W → Prop) (x z : W) : ℕ → ℕ → W
  | 0 => fun _ => z
  | j + 1 => Function.update (s199Seq R x z j) (j + 1)
      (s199Next R x z ((range (j + 1)).image (s199Seq R x z j)))

lemma s199Seq_stable (z : W) {i j : ℕ} (hij : i ≤ j) :
    s199Seq R x z j i = s199Seq R x z i i := by
  induction j with
  | zero => obtain rfl : i = 0 := by omega
            rfl
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h | h
    · have hne : i ≠ j + 1 := by omega
      simp only [s199Seq]
      rw [Function.update_of_ne hne]
      exact ih (by omega)
    · obtain rfl : i = j + 1 := by omega
      rfl

lemma s199Seq_succ [DecidableEq W] (z : W) (j : ℕ) :
    s199Seq R x z (j + 1) (j + 1) =
      s199Next R x z ((range (j + 1)).image fun i => s199Seq R x z i i) := by
  simp only [s199Seq, Function.update_self]
  congr 1
  ext v
  simp only [mem_image, mem_range]
  refine exists_congr fun i => and_congr_right fun hi => ?_
  rw [s199Seq_stable z (by omega)]

/-- **Theorem 199(a)**: the chain `w 0 = z, w 1, …, w m` of distinct non-central points, each
`w (j+1)` missing a non-empty cell of `w 0, …, w j`. -/
theorem S199a [Fintype W] [DecidableEq W] (hx : IsCentral R x) (hs : S225Simple R x) {z : W}
    (hzx : z ≠ x)
    {m : ℕ} (hm : m + 2 ^ m < (univ.filter fun v : W => v ≠ x).card) :
    ∃ w : ℕ → W, w 0 = z ∧ (∀ i ≤ m, w i ≠ x) ∧
      (∀ i ≤ m, ∀ i' ≤ m, w i = w i' → i = i') ∧
      ∀ j < m, ∃ c, c ≠ x ∧ (∀ i ≤ j, c ≠ w i) ∧
        ∀ v, v ≠ x → (∀ i ≤ j, v ≠ w i) → (∀ i ≤ j, R v (w i) ↔ R c (w i)) →
          ¬ R (w (j + 1)) v := by
  classical
  let w : ℕ → W := fun i => s199Seq R x z i i
  have hw0 : w 0 = z := rfl
  let T : ℕ → Finset W := fun j => (range (j + 1)).image w
  -- the invariant after `j` steps
  have key : ∀ j ≤ m, (∀ i ≤ j, w i ≠ x) ∧ (T j).card = j + 1 ∧
      ∀ i < j, s199Good R x (T i) (w (i + 1)) := by
    intro j
    induction j with
    | zero => intro _
              refine ⟨fun i hi => ?_, ?_, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
              · obtain rfl : i = 0 := by omega
                exact hzx
              · simp [T]
    | succ j ih =>
      intro hj
      obtain ⟨hnx, hcard, hgood⟩ := ih (by omega)
      have hxT : x ∉ T j := by
        simp only [T, mem_image, mem_range, not_exists, not_and]
        exact fun i hi h => hnx i (by omega) h
      have hTsub : T j ⊆ univ.filter fun v : W => v ≠ x := by
        intro v hv
        simp only [T, mem_image, mem_range] at hv
        obtain ⟨i, hi, rfl⟩ := hv
        simpa using hnx i (by omega)
      have hout : (univ.filter fun v => v ≠ x ∧ v ∉ T j) =
          (univ.filter fun v : W => v ≠ x) \ T j := by
        ext v; simp
      have hc : 2 ^ (T j).card < (univ.filter fun v => v ≠ x ∧ v ∉ T j).card := by
        rw [hout, card_sdiff_of_subset hTsub, hcard]
        have : 2 ^ (j + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hj
        omega
      have hex := s199_step hx hs (T j) hxT hc
      have hnext : s199Good R x (T j) (w (j + 1)) := by
        change s199Good R x (T j) (s199Seq R x z (j + 1) (j + 1))
        rw [s199Seq_succ]
        change s199Good R x (T j) (s199Next R x z (T j))
        rw [s199Next, dite_eq_left_of_eq_true (eq_true hex)]
        exact hex.choose_spec
      refine ⟨fun i hi => ?_, ?_, fun i hi => ?_⟩
      · rcases Nat.lt_or_ge i (j + 1) with h | h
        · exact hnx i (by omega)
        · obtain rfl : i = j + 1 := by omega
          exact hnext.1
      · have : T (j + 1) = insert (w (j + 1)) (T j) := by
          simp only [T]
          rw [range_add_one, image_insert]
        rw [this, card_insert_of_notMem hnext.2.1, hcard]
      · rcases Nat.lt_or_ge i j with h | h
        · exact hgood i h
        · obtain rfl : i = j := by omega
          exact hnext
  obtain ⟨hnx, hcard, hgood⟩ := key m le_rfl
  refine ⟨w, hw0, hnx, fun i hi i' hi' h => ?_, fun j hj => ?_⟩
  · -- injectivity from the cardinality of the image
    have hinj : Set.InjOn w (range (m + 1) : Set ℕ) := by
      have := hcard
      simp only [T] at this
      exact Finset.injOn_of_card_image_eq (this.trans (card_range _).symm)
    exact hinj (by simpa [Nat.lt_succ_iff] using hi) (by simpa [Nat.lt_succ_iff] using hi') h
  · obtain ⟨-, -, c, hcx, hcT, hmiss⟩ := hgood j hj
    have hmem : ∀ v, v ∈ T j ↔ ∃ i ≤ j, w i = v := fun v => by
      simp [T]
    refine ⟨c, hcx, fun i hi h => hcT ((hmem c).2 ⟨i, hi, h.symm⟩), ?_⟩
    intro v hv hvw hsame
    refine hmiss v hv (fun h => ?_) (fun t ht => ?_)
    · obtain ⟨i, hi, rfl⟩ := (hmem v).1 h
      exact hvw i hi rfl
    · obtain ⟨i, hi, rfl⟩ := (hmem t).1 ht
      exact hsame i hi

end Modal
