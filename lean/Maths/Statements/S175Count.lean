import Maths.Statements.S175
import Maths.Statements.S198

/-!
# S175, part (d) (monograph Theorem 10.12(d), `thm:one-point-extensions`): the frames `T_k` and
at least `2^{k(k+1)/2-9}/k!` axiom classes

Labelled frames with `k` non-central points are the maps `e : Fin k × Fin k → Bool` (`s175L k`,
the arrows among the non-central points, loops included), read as the frame `s198Frame e` on
`Option (Fin k)` with the central point `none` (as in `Maths/Statements/S198.lean`).

* `s175Twin e O ℓ z`, `s175Adm e O ℓ`: `(O, ℓ)` is a twin of `z` (`O ∖ {z} = N(z) ∖ {z}` and
  `[z → z] ↔ [z ∉ O or ℓ]`); admissible: `O ≠ ∅` and a twin of no `z`. `s175Pairs e`: the
  admissible pairs, so `g(ℱ) = (s175Pairs e).card`.
* `s175Ext e O ℓ : s175L (k+1)`: the extension `ℱ^{O,ℓ}` with the new point `w = y_{k+1}`
  (`Fin.last k`): the old arrows (`Fin.castSucc`), no old point sees `w`, `w → y` iff `y ∉ O`, a
  loop at `w` iff `ℓ` (arrows to and from the central point are automatic in `s198Frame`).
* `s175T k`: `T_1 = {K₂}`, `T_{k+1}` the frames `s175Ext e O ℓ`, `e ∈ T_k`, `(O, ℓ)` admissible
  (`T_0 = ∅`).

**Theorem 175(d).**
* `S175d_simple`, `S175d_axiom`: every frame in `T_k` is simple, and an axiom frame for every
  `0 < p < 1` (by Theorem 175(b), as `s225_ext_simple` for `Fin.castSucc`, and 175(a)).
* `S175d_pairs`: for every labelled frame, `g(ℱ) ≥ 2^{k+1} - 3k - 2`, stated as
  `2^{k+1} ≤ g(ℱ) + 3k + 2`.
* `s175_T_card_succ`: `|T_{k+1}| ≥ |T_k| (2^{k+1} - 3k - 2)` (the map `(ℱ, O, ℓ) ↦ ℱ^{O,ℓ}` is
  injective, `s175Ext_inj`). `S175d_T3`, `S175d_T4`: `|T_3| = 2`, `|T_4| = 16` (by `decide`).
* `S175d_card`: `2^{k(k+1)/2} ≤ 2^9 |T_k|` for `k ≥ 3`, i.e. `|T_k| ≥ 2^{k(k+1)/2-9}`.
* `S175d_classes`: for `k ≥ 3` there is a set `S ⊆ T_k` of pairwise non-isomorphic frames
  (no `FrameIso` between distinct members, isomorphisms of any kind, not only those fixing the
  central point) with `2^{k(k+1)/2} ≤ 2^9 k! |S|`; all its members are simple axiom frames, so the
  number `N_k` of axiom classes with `k` non-central points is at least `2^{k(k+1)/2-9}/k!`, for
  every `0 < p < 1`. `S175d_classes_pow`: the same with `k^k` in place of `k!`, i.e.
  `log₂ N_k ≥ k²/2 - k log₂ k + k/2 - 9`, the lower half of the book's
  `2^{k²/2 - k log₂ k + O(k)}`.

**Proof.** The book's, with these changes. The product estimate (`∏_{j≥7}(1-(3j+2)/2^{j+1}) ≥
1-13/64`, Weierstrass) is replaced by an induction from `k = 7` with the invariant
`2^{k(k+1)/2} (3·2^k + 12k + 20) ≤ 3·2^k·2^9 |T_k|` (equivalently `|T_k| ≥ 2^{k(k+1)/2-9}
(1 + (4/3)(3k+5)/2^k)`; note `Σ_{j≥k}(3j+2)/2^{j+1} = (3k+5)/2^k`), whose step needs
`2^k ≥ 12k + 28`; `k = 3, …, 7` are done from `|T_3| ≥ 2` with the factors `5, 18, 47, 108`.
Isomorphism classes: an isomorphism between frames of `T_k` fixes the central point (in a simple
frame a central point other than `x` would be a sink), so it is a relabelling of the non-central
points, and each class meets `T_k` in at most `k!` frames.

**Not formalised.** The upper half of `2^{k(k+1)/2-9}/k! = 2^{k²/2-k log₂ k+O(k)}` (Stirling's
lower bound for `k!`, only needed to say the bound is not better than stated); the comparison with
Theorem 172; the rest of the table of the checks (`|T_5| = 354`, …, the classes, the least
values of `g`).

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Modal.Random Modal.S225

variable {k : ℕ}

/-- Labelled frames with `k` non-central points: the arrows among them. -/
abbrev s175L (k : ℕ) : Type := Fin k × Fin k → Bool

/-- `(O, ℓ)` is a twin of `z`. -/
def s175Twin (e : s175L k) (O : Finset (Fin k)) (ℓ : Bool) (z : Fin k) : Prop :=
  (∀ y, y ≠ z → (y ∈ O ↔ e (z, y) = false)) ∧ (e (z, z) = true ↔ (z ∉ O ∨ ℓ = true))

instance (e : s175L k) (O : Finset (Fin k)) (ℓ : Bool) (z : Fin k) :
    Decidable (s175Twin e O ℓ z) := by
  unfold s175Twin; infer_instance

/-- `(O, ℓ)` is admissible: `O ≠ ∅` and a twin of no `z`. -/
def s175Adm (e : s175L k) (O : Finset (Fin k)) (ℓ : Bool) : Prop :=
  O.Nonempty ∧ ∀ z, ¬ s175Twin e O ℓ z

instance (e : s175L k) (O : Finset (Fin k)) (ℓ : Bool) : Decidable (s175Adm e O ℓ) := by
  unfold s175Adm; infer_instance

/-- The admissible pairs; `g(ℱ)` is their number. -/
def s175Pairs (e : s175L k) : Finset (Finset (Fin k) × Bool) :=
  Finset.univ.filter fun q => s175Adm e q.1 q.2

/-- The extension `ℱ^{O,ℓ}` with the new point `Fin.last k`. -/
def s175Ext (e : s175L k) (O : Finset (Fin k)) (ℓ : Bool) : s175L (k + 1) := fun ij =>
  if hi : (ij.1 : ℕ) < k then
    if hj : (ij.2 : ℕ) < k then e (⟨ij.1, hi⟩, ⟨ij.2, hj⟩) else false
  else if hj : (ij.2 : ℕ) < k then decide ((⟨ij.2, hj⟩ : Fin k) ∉ O) else ℓ

section ext

variable (e : s175L k) (O : Finset (Fin k)) (ℓ : Bool)

@[simp] lemma s175Ext_cc (i j : Fin k) : s175Ext e O ℓ (i.castSucc, j.castSucc) = e (i, j) := by
  simp [s175Ext]

@[simp] lemma s175Ext_cl (i : Fin k) : s175Ext e O ℓ (i.castSucc, Fin.last k) = false := by
  simp [s175Ext]

@[simp] lemma s175Ext_lc (j : Fin k) : s175Ext e O ℓ (Fin.last k, j.castSucc) = decide (j ∉ O) := by
  simp [s175Ext]

@[simp] lemma s175Ext_ll : s175Ext e O ℓ (Fin.last k, Fin.last k) = ℓ := by
  simp [s175Ext]

end ext

/-- The map `(ℱ, O, ℓ) ↦ ℱ^{O,ℓ}` is injective. -/
lemma s175Ext_inj {e e' : s175L k} {O O' : Finset (Fin k)} {ℓ ℓ' : Bool}
    (h : s175Ext e O ℓ = s175Ext e' O' ℓ') : e = e' ∧ O = O' ∧ ℓ = ℓ' := by
  refine ⟨funext fun ij => ?_, Finset.ext fun j => ?_, ?_⟩
  · have := congrFun h (ij.1.castSucc, ij.2.castSucc)
    simpa using this
  · have := congrFun h (Fin.last k, j.castSucc)
    simp only [s175Ext_lc, decide_eq_decide] at this
    exact not_iff_not.1 this
  · have := congrFun h (Fin.last k, Fin.last k)
    simpa using this

/-- `K₂`: one non-central point, without a loop. -/
def s175K2 : s175L 1 := fun _ => false

/-- The sets `T_k`. -/
def s175T : (k : ℕ) → Finset (s175L k)
  | 0 => ∅
  | 1 => {s175K2}
  | k + 2 => (s175T (k + 1)).biUnion fun e => (s175Pairs e).image fun q => s175Ext e q.1 q.2

lemma s175T_succ (hk : 1 ≤ k) : s175T (k + 1) =
    (s175T k).biUnion fun e => (s175Pairs e).image fun q => s175Ext e q.1 q.2 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rfl

/-! ## Simplicity -/

lemma s175_K2_simple : S225Simple (s198Frame s175K2) none := by
  refine ⟨fun y hy => ⟨some 0, by simp, ?_⟩, fun s _ => ?_⟩
  · rcases y with _ | y
    · exact absurd rfl hy
    · rw [Subsingleton.elim y 0]
      simp [s198Frame, s175K2]
  · by_cases h : s none (some 0)
    · left
      have hu : ∀ u, s u none := by
        intro u
        rcases u with _ | u
        · exact s.refl _
        · rw [Subsingleton.elim u 0]
          exact s.symm h
      exact fun u v => s.trans (hu u) (s.symm (hu v))
    · right
      intro u v huv
      rcases u with _ | u <;> rcases v with _ | v
      · rfl
      · rw [Subsingleton.elim v 0] at huv
        exact absurd huv h
      · rw [Subsingleton.elim u 0] at huv
        exact absurd (s.symm huv) h
      · rw [Subsingleton.elim u v]

/-- **Theorem 175(b) for labelled frames**: an admissible extension of a simple frame is simple. -/
lemma s175_ext_simple {e : s175L k} {O : Finset (Fin k)} {ℓ : Bool} (hadm : s175Adm e O ℓ)
    (hs : S225Simple (s198Frame e) none) : S225Simple (s198Frame (s175Ext e O ℓ)) none := by
  obtain ⟨⟨o, ho⟩, htw⟩ := hadm
  refine s225_ext_simple (R := s198Frame (s175Ext e O ℓ)) (R0 := s198Frame e)
    (e := Option.map Fin.castSucc) (w := some (Fin.last k)) (x0 := none)
    (Option.map_injective (Fin.castSucc_injective k)) ?_ ?_ ?_ (s198Frame_central _) ?_ ?_ ?_ hs
  · intro u
    rcases u with _ | i
    · exact Or.inr ⟨none, rfl⟩
    · induction i using Fin.lastCases with
      | last => exact Or.inl rfl
      | cast j => exact Or.inr ⟨some j, rfl⟩
  · intro a
    rcases a with _ | i
    · simp
    · simp
  · intro a b
    rcases a with _ | i <;> rcases b with _ | j <;> simp [s198Frame]
  · intro a ha
    rcases a with _ | i
    · exact absurd rfl ha
    · simp [s198Frame]
  · exact ⟨some o, by simp, by simp [s198Frame, ho]⟩
  · rintro (_ | z) hz ⟨h1, h2⟩
    · exact hz rfl
    refine htw z ⟨fun y hy => ?_, ?_⟩
    · have := h1 (some y) (by simp) (by simpa using hy)
      simp only [s198Frame, Option.map_some, s175Ext_lc, decide_eq_true_eq] at this
      cases hzy : e (z, y) <;> simp_all
    · simp only [s198Frame, Option.map_some, s175Ext_lc, s175Ext_ll, decide_eq_true_eq] at h2
      exact h2

/-- **Theorem 175(d)**: every frame in `T_k` is simple. -/
theorem S175d_simple : ∀ (k : ℕ) (e : s175L k), e ∈ s175T k → S225Simple (s198Frame e) none
  | 0, e, h => by simp [s175T] at h
  | 1, e, h => by
    simp only [s175T, Finset.mem_singleton] at h
    subst h
    exact s175_K2_simple
  | k + 2, e, h => by
    simp only [s175T, Finset.mem_biUnion, Finset.mem_image] at h
    obtain ⟨e0, he0, q, hq, rfl⟩ := h
    exact s175_ext_simple (Finset.mem_filter.1 hq).2 (S175d_simple (k + 1) e0 he0)

lemma s175T_pos {e : s175L k} (h : e ∈ s175T k) : 1 ≤ k := by
  rcases k with _ | k
  · simp [s175T] at h
  · omega

/-- **Theorem 175(d)**: every frame in `T_k` is an axiom frame, for every `0 < p < 1`. -/
theorem S175d_axiom {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {e : s175L k} (h : e ∈ s175T k) :
    s168Axiom p (s198Frame e) :=
  S175a hp0 hp1 (s198Frame_central e) ⟨some ⟨0, s175T_pos h⟩, by simp⟩ (S175d_simple k e h)

/-! ## Counting -/

/-- **The pairs**: `g(ℱ) ≥ 2^{k+1} - 3k - 2` for every labelled frame. -/
theorem S175d_pairs (e : s175L k) : 2 ^ (k + 1) ≤ (s175Pairs e).card + (3 * k + 2) := by
  classical
  set A : Fin k → Finset (Fin k) := fun z => Finset.univ.filter fun y => y ≠ z ∧ e (z, y) = false
    with hA
  set bad : Finset (Finset (Fin k) × Bool) := {(∅, false), (∅, true)} ∪
    Finset.univ.biUnion fun z => {(A z, false), (A z, true), (insert z (A z), e (z, z))} with hbad
  have hsub : Finset.univ.filter (fun q : Finset (Fin k) × Bool => ¬ s175Adm e q.1 q.2) ⊆ bad := by
    rintro ⟨O, ℓ⟩ hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, s175Adm, not_and_or, not_forall,
      not_not] at hq
    rcases hq with hO | ⟨z, hz1, hz2⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hO
      subst hO
      cases ℓ <;> simp [hbad]
    · apply Finset.mem_union_right
      rw [Finset.mem_biUnion]
      refine ⟨z, Finset.mem_univ _, ?_⟩
      by_cases hzO : z ∈ O
      · have hOA : O = insert z (A z) := by
          ext y
          by_cases hyz : y = z
          · subst hyz
            simp [hzO]
          · simp [hA, hyz, hz1 y hyz]
        have hℓ : ℓ = e (z, z) := by
          cases hℓ' : ℓ <;> cases hzz : e (z, z) <;> simp_all
        subst hOA hℓ
        simp
      · have hOA : O = A z := by
          ext y
          by_cases hyz : y = z
          · subst hyz
            simp [hA, hzO]
          · simp [hA, hyz, hz1 y hyz]
        subst hOA
        cases ℓ <;> simp
  have hcard_bad : bad.card ≤ 3 * k + 2 := by
    refine (Finset.card_union_le _ _).trans ?_
    have h2 : ({(∅, false), (∅, true)} : Finset (Finset (Fin k) × Bool)).card ≤ 2 :=
      Finset.card_le_two
    have h3 : (Finset.univ.biUnion fun z =>
        ({(A z, false), (A z, true), (insert z (A z), e (z, z))} :
          Finset (Finset (Fin k) × Bool))).card ≤ 3 * k := by
      refine Finset.card_biUnion_le.trans ?_
      refine (Finset.sum_le_card_nsmul _ _ 3 fun z _ => Finset.card_le_three).trans ?_
      simp [mul_comm]
    omega
  have htot : (Finset.univ : Finset (Finset (Fin k) × Bool)).card = 2 ^ (k + 1) := by
    simp [Finset.card_univ, Fintype.card_prod, Fintype.card_finset, pow_succ]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Finset (Fin k) × Bool))) (fun q => s175Adm e q.1 q.2)
  have := Finset.card_le_card hsub
  unfold s175Pairs
  omega

/-- `|T_{k+1}| ≥ |T_k| (2^{k+1} - 3k - 2)`. -/
theorem s175_T_card_succ (hk : 1 ≤ k) :
    (s175T k).card * (2 ^ (k + 1) - (3 * k + 2)) ≤ (s175T (k + 1)).card := by
  classical
  have hinj : ∀ e : s175L k, Function.Injective fun q : Finset (Fin k) × Bool =>
      s175Ext e q.1 q.2 := fun e q q' h => by
    obtain ⟨-, h1, h2⟩ := s175Ext_inj h
    exact Prod.ext h1 h2
  rw [s175T_succ hk, Finset.card_biUnion]
  · rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun e _ => ?_
    rw [Finset.card_image_of_injective _ (hinj e)]
    have := S175d_pairs e
    omega
  · intro e1 _ e2 _ hne
    refine Finset.disjoint_left.2 fun a ha hb => hne ?_
    obtain ⟨q1, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨q2, -, h⟩ := Finset.mem_image.1 hb
    exact (s175Ext_inj h).1.symm

/-- `K₅`, the frame of `T_2`. -/
def s175K5 : s175L 2 := s175Ext s175K2 {0} true

/-- **`|T_3| = 2`.** -/
theorem S175d_T3 : (s175T 3).card = 2 := by decide

/-- **`|T_4| = 16`** (the table of the checks; not used). -/
theorem S175d_T4 : (s175T 4).card = 16 := by decide

lemma s175_T_card_step {m c : ℕ} (hk : 1 ≤ k) (hm : k + 1 = m)
    (hc : 2 ^ (k + 1) - (3 * k + 2) = c) : (s175T k).card * c ≤ (s175T m).card := by
  subst hm hc
  exact s175_T_card_succ hk

lemma s175_small : 10 ≤ (s175T 4).card ∧ 180 ≤ (s175T 5).card ∧ 8460 ≤ (s175T 6).card ∧
    913680 ≤ (s175T 7).card := by
  have h3 := S175d_T3
  have h4 := s175_T_card_step (k := 3) (m := 4) (c := 5) (by norm_num) rfl (by norm_num)
  have h5 := s175_T_card_step (k := 4) (m := 5) (c := 18) (by norm_num) rfl (by norm_num)
  have h6 := s175_T_card_step (k := 5) (m := 6) (c := 47) (by norm_num) rfl (by norm_num)
  have h7 := s175_T_card_step (k := 6) (m := 7) (c := 108) (by norm_num) rfl (by norm_num)
  omega

lemma s175_pow_ge (hk : 7 ≤ k) : 12 * k + 28 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n _ ih => rw [pow_succ]; omega

lemma s175_exp (k : ℕ) : (k + 1) * (k + 1 + 1) / 2 = k * (k + 1) / 2 + (k + 1) := by
  have : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
  rw [this, Nat.add_mul_div_left _ _ (by norm_num)]

lemma s175_step_arith {X D k : ℕ} (hX : 12 * k + 28 ≤ X) (hD : D + (3 * k + 2) = 2 * X) :
    X * (6 * X + 12 * k + 32) ≤ D * (3 * X + 12 * k + 20) := by
  have hD' : (D : ℤ) = 2 * X - 3 * k - 2 := by omega
  zify at hX ⊢
  rw [hD']
  nlinarith [mul_le_mul_of_nonneg_right hX (by positivity : (0 : ℤ) ≤ 3 * k + 2)]

/-- The invariant of the induction: `2^{k(k+1)/2} (3·2^k + 12k + 20) ≤ 3·2^k·2^9 |T_k|`,
`k ≥ 7`. -/
lemma s175_inv (hk : 7 ≤ k) :
    2 ^ (k * (k + 1) / 2) * (3 * 2 ^ k + 12 * k + 20) ≤ 3 * 2 ^ k * 2 ^ 9 * (s175T k).card := by
  induction k, hk using Nat.le_induction with
  | base =>
    have := s175_small.2.2.2
    norm_num
    omega
  | succ n hn ih =>
    have hstep := s175_T_card_succ (k := n) (by omega)
    have hX := s175_pow_ge hn
    set X := 2 ^ n with hXdef
    set t := (s175T n).card
    set t' := (s175T (n + 1)).card
    set P := 2 ^ (n * (n + 1) / 2) with hP
    have h2 : 2 ^ (n + 1) = 2 * X := by rw [pow_succ, mul_comm]
    have hD : (2 ^ (n + 1) - (3 * n + 2)) + (3 * n + 2) = 2 * X := by omega
    set D := 2 ^ (n + 1) - (3 * n + 2)
    have hkey := s175_step_arith hX hD
    rw [s175_exp, pow_add, ← hP, h2]
    calc P * (2 * X) * (3 * (2 * X) + 12 * (n + 1) + 20)
        = 2 * P * (X * (6 * X + 12 * n + 32)) := by ring
      _ ≤ 2 * P * (D * (3 * X + 12 * n + 20)) := by gcongr
      _ = 2 * D * (P * (3 * X + 12 * n + 20)) := by ring
      _ ≤ 2 * D * (3 * X * 2 ^ 9 * t) := by gcongr
      _ = 3 * (2 * X) * 2 ^ 9 * (t * D) := by ring
      _ ≤ 3 * (2 * X) * 2 ^ 9 * t' := by gcongr

/-- **Theorem 175(d), the count**: `|T_k| ≥ 2^{k(k+1)/2-9}` for `k ≥ 3`. -/
theorem S175d_card (hk : 3 ≤ k) : 2 ^ (k * (k + 1) / 2) ≤ 2 ^ 9 * (s175T k).card := by
  obtain ⟨h4, h5, h6, -⟩ := s175_small
  rcases Nat.lt_or_ge k 7 with h7 | h7
  · interval_cases k
    · rw [S175d_T3]; norm_num
    · norm_num; omega
    · norm_num; omega
    · norm_num; omega
  · have hinv := s175_inv h7
    have hpos : 0 < 3 * 2 ^ k := by positivity
    refine Nat.le_of_mul_le_mul_left ?_ hpos
    calc 3 * 2 ^ k * 2 ^ (k * (k + 1) / 2)
        ≤ 2 ^ (k * (k + 1) / 2) * (3 * 2 ^ k + 12 * k + 20) := by
          rw [mul_comm]; gcongr; omega
      _ ≤ 3 * 2 ^ k * 2 ^ 9 * (s175T k).card := hinv
      _ = 3 * 2 ^ k * (2 ^ 9 * (s175T k).card) := by ring

/-! ## Classes up to isomorphism -/

/-- Relabelling the non-central points by `σ`. -/
def s175Relabel (σ : Equiv.Perm (Fin k)) (e : s175L k) : s175L k :=
  fun ij => e (σ.symm ij.1, σ.symm ij.2)

/-- An isomorphism onto a simple labelled frame fixes the central point, so it is a relabelling. -/
lemma s175_iso_relabel {e e' : s175L k} (hs : S225Simple (s198Frame e') none)
    {f : Option (Fin k) ≃ Option (Fin k)} (hf : FrameIso (s198Frame e) (s198Frame e') f) :
    ∃ σ, e' = s175Relabel σ e := by
  have hfn : f none = none := by
    by_contra hne
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hne
    obtain ⟨y', hy', hn⟩ := hs.1 (some y) (by simp)
    apply hn
    have := (hf (f.symm y') none).1 (by cases f.symm y' <;> trivial)
    rwa [Equiv.apply_symm_apply, hy] at this
  have hsome : ∀ i, ∃ j, f (some i) = some j := by
    intro i
    apply Option.ne_none_iff_exists'.1
    intro h
    rw [← hfn] at h
    exact Option.some_ne_none i (f.injective h)
  refine ⟨Equiv.removeNone f, funext fun ij => ?_⟩
  obtain ⟨a, b⟩ := ij
  set σ := Equiv.removeNone f
  have hσ : ∀ i, f (some i) = some (σ i) := fun i => (Equiv.removeNone_some f (hsome i)).symm
  have := hf (some (σ.symm a)) (some (σ.symm b))
  rw [hσ, hσ, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
  simp only [s198Frame] at this
  simp only [s175Relabel]
  exact Bool.eq_iff_iff.2 this.symm

/-- Isomorphism of labelled frames. -/
def s175IsoSetoid (k : ℕ) : Setoid (s175L k) where
  r e e' := ∃ f, FrameIso (s198Frame e) (s198Frame e') f
  iseqv := ⟨fun _ => ⟨Equiv.refl _, fun _ _ => Iff.rfl⟩,
    fun ⟨f, hf⟩ => ⟨f.symm, s167_iso_symm f hf⟩,
    fun ⟨f, hf⟩ ⟨g, hg⟩ => ⟨f.trans g, fun u v => (hf u v).trans (hg _ _)⟩⟩

/-- **Theorem 175(d), the classes**: for `k ≥ 3` there is a set `S ⊆ T_k` of pairwise
non-isomorphic frames with `2^{k(k+1)/2} ≤ 2^9 k! |S|`; its members are simple axiom frames
(`S175d_simple`, `S175d_axiom`), so there are at least `2^{k(k+1)/2-9}/k!` axiom classes with `k`
non-central points, for every `0 < p < 1`. -/
theorem S175d_classes (hk : 3 ≤ k) :
    ∃ S ⊆ s175T k, (∀ e ∈ S, ∀ e' ∈ S,
      (∃ f, FrameIso (s198Frame e) (s198Frame e') f) → e = e') ∧
      2 ^ (k * (k + 1) / 2) ≤ 2 ^ 9 * k.factorial * S.card := by
  classical
  set T := s175T k
  let mk : s175L k → Quotient (s175IsoSetoid k) := Quotient.mk _
  set Q := T.image mk with hQ
  have hfib : ∀ q ∈ Q, (T.filter fun e => mk e = q).card ≤ k.factorial := by
    intro q hq
    obtain ⟨e0, -, rfl⟩ := Finset.mem_image.1 hq
    have hsub : (T.filter fun e => mk e = mk e0) ⊆
        Finset.univ.image fun σ : Equiv.Perm (Fin k) => s175Relabel σ e0 := by
      intro e he
      obtain ⟨heT, hmk⟩ := Finset.mem_filter.1 he
      obtain ⟨f, hf⟩ := Quotient.exact hmk
      obtain ⟨σ, hσ⟩ := s175_iso_relabel (S175d_simple k e heT) (s167_iso_symm f hf)
      exact Finset.mem_image.2 ⟨σ, Finset.mem_univ _, hσ.symm⟩
    refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
    simp [Finset.card_univ, Fintype.card_perm]
  have hTQ := Finset.card_le_mul_card_image T k.factorial hfib
  let rep : Quotient (s175IsoSetoid k) → s175L k := fun q =>
    if h : ∃ e ∈ T, mk e = q then h.choose else fun _ => false
  have hrep : ∀ q ∈ Q, rep q ∈ T ∧ mk (rep q) = q := by
    intro q hq
    have h : ∃ e ∈ T, mk e = q := Finset.mem_image.1 hq
    simp only [rep, h, ↓reduceDIte]
    exact h.choose_spec
  refine ⟨Q.image rep, fun e he => ?_, fun e he e' he' hiso => ?_, ?_⟩
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 he
    exact (hrep q hq).1
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 he'
    have : mk (rep q) = mk (rep q') := Quotient.sound hiso
    rw [(hrep q hq).2, (hrep q' hq').2] at this
    rw [this]
  · have hcard : (Q.image rep).card = Q.card := by
      refine Finset.card_image_of_injOn fun q hq q' hq' h => ?_
      have := congrArg mk h
      simpa [(hrep q hq).2, (hrep q' hq').2] using this
    rw [hcard]
    calc 2 ^ (k * (k + 1) / 2) ≤ 2 ^ 9 * T.card := S175d_card hk
      _ ≤ 2 ^ 9 * (k.factorial * Q.card) := by gcongr
      _ = 2 ^ 9 * k.factorial * Q.card := by ring

/-- **Theorem 175(d), explicit form**: the same with `k^k ≥ k!`, so that
`log₂ N_k ≥ k²/2 - k log₂ k + k/2 - 9`. -/
theorem S175d_classes_pow (hk : 3 ≤ k) :
    ∃ S ⊆ s175T k, (∀ e ∈ S, ∀ e' ∈ S,
      (∃ f, FrameIso (s198Frame e) (s198Frame e') f) → e = e') ∧
      2 ^ (k * (k + 1) / 2) ≤ 2 ^ 9 * k ^ k * S.card := by
  obtain ⟨S, hS, hiso, hc⟩ := S175d_classes hk
  refine ⟨S, hS, hiso, hc.trans ?_⟩
  gcongr
  exact Nat.factorial_le_pow k

end Modal
