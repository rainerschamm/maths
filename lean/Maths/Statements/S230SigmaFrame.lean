import Maths.Statements.S230

/-!
# S230σ, part 1: sign patterns, the 1,026 points of `𝓕_σ`, and the labels that occur

Source: the monograph, chapter 14, Definitions `def:sign-pattern` and `def:Fsigma` and the proof
of Theorem 14.37(c) (`\stno{230}`); `thesis/statements/230-*.md`.

## Sign patterns and the count of points

A pair `M = (M_D, M_E)` of sets of patterns (`s230_P → Bool`) is *borderline*
(`s230sg_border`) if `|M_D|, |M_E| ≤ 3` and `|M_D| + |M_E| = 4`; its complement
`M^c` (`s230sg_cpl`) complements both members. A *sign pattern* (`s230sg_IsSign σ`) is a
`σ : pair → Bool` with `σ(M^c) = !σ(M)` for every borderline `M` (the book's definition; the
values of `σ` off the borderline pairs are irrelevant, since `s230_bookS σ` reads `σ` only there).

* `s230sg_card_low`: `93` pairs have `|M_D| + |M_E| ≤ 3`; `s230sg_card_border`: `68` pairs are
  borderline (both `decide +kernel`);
* `s230sg_card_sign`: a sign pattern takes the value `1` on exactly `34` borderline pairs;
* `s230sg_card_points`: **for every sign pattern `σ`, the book's frame `𝓕_σ`
  (`s230_RF (s230_bookS σ)`) has exactly `1,026` points** (`2 + 8 + 8 · (93 + 34)`).

## The labels that occur are those of a sign pattern (the book's proof of (c))

For a frame `x` and `D, E₀, r, y` with `|D| = k`, `|E₀| = k + l - 1` (Theorem 229's sizes in
Lean: `m = |E| = k + l + 1`, `l = ⌊log₂ k⌋`), `s₀ = k - 15`, `s₁ = k + l + 17`, put
`σ_x(M) = [s(M) ≤ s₀]` (`s230sg_sig`). Assume

* (Base) the conditions of Theorem 229's configuration (`s230_Base`);
* (KG) the key is good: no `s(M)` with `M_D, M_E` proper lies in `(s₀, s₁)` (`s230_KG`);
* (Bal) every one of the eight classes `D_i`, `E_i` differs from its mean `|D|/4`, `|E₀|/4` by
  less than `k/24` (`s230sg_Bal`; the book's "all eight classes have at least `k/5` points", with
  an upper bound added);
* (N5) every point of `T` has a label with `s(M) ≤ s₀` (`s230sg_N5P`);
* (N6) every admissible label with `s(M) ≤ s₀` is the label of some point of `T`
  (`s230sg_N6P`).

Then (`s230sg_labs_eq`) `σ_x` is a sign pattern and the set of the labels that occur is
exactly `s230_bookS σ_x`. The proof is the book's: `|M_D| + |M_E| ≤ 3` forces `s(M) ≤ s₀` and
`≥ 5` forces `s(M) > s₀` (by (Bal), with `6l + 120 ≤ k`), and the complement argument
`s(M) + s(M^c) = |D| + |E₀| = 2k + l - 1` with (KG) gives `σ_x(M^c) = !σ_x(M)`.
-/

namespace Modal.S230

open Finset

/-- A pair `(M_D, M_E)`. -/
abbrev s230sg_Pair := (s230_P → Bool) × (s230_P → Bool)

/-- The complement of a pair. -/
def s230sg_cpl (M : s230sg_Pair) : s230sg_Pair := (fun i => !M.1 i, fun i => !M.2 i)

/-- A borderline pair: `|M_D|, |M_E| ≤ 3` and `|M_D| + |M_E| = 4`. -/
def s230sg_border (M : s230sg_Pair) : Prop :=
  s230_sz M.1 ≤ 3 ∧ s230_sz M.2 ≤ 3 ∧ s230_sz M.1 + s230_sz M.2 = 4

instance : DecidablePred s230sg_border := fun M => by unfold s230sg_border; infer_instance

/-- A sign pattern: `σ(M^c) = !σ(M)` for every borderline `M`. -/
def s230sg_IsSign (σ : s230sg_Pair → Bool) : Prop :=
  ∀ M, s230sg_border M → σ (s230sg_cpl M) = !σ M

/-! ## Counting -/

lemma s230sg_sz_cpl (f : s230_P → Bool) : s230_sz (fun i => !f i) + s230_sz f = 4 := by
  unfold s230_sz
  have h := card_filter_add_card_filter_not (s := (univ : Finset s230_P))
    (fun i => f i = true)
  rw [show (univ : Finset s230_P).card = 4 by simp [Finset.card_univ]] at h
  rw [show (univ.filter fun i => (!f i) = true) = univ.filter fun i => ¬ f i = true by
    ext i; simp]
  omega

lemma s230sg_cpl_cpl (M : s230sg_Pair) : s230sg_cpl (s230sg_cpl M) = M := by
  unfold s230sg_cpl; simp

lemma s230sg_border_cpl {M : s230sg_Pair} (h : s230sg_border M) :
    s230sg_border (s230sg_cpl M) := by
  have h1 := s230sg_sz_cpl M.1
  have h2 := s230sg_sz_cpl M.2
  obtain ⟨a, b, c⟩ := h
  refine ⟨?_, ?_, ?_⟩ <;> simp only [s230sg_cpl] <;> omega

/-- `93` pairs have `|M_D| + |M_E| ≤ 3`. -/
lemma s230sg_card_low :
    (univ.filter fun M : s230sg_Pair => s230_sz M.1 + s230_sz M.2 ≤ 3).card = 93 := by
  decide +kernel

/-- `68` pairs are borderline. -/
lemma s230sg_card_border : (univ.filter s230sg_border).card = 68 := by
  decide +kernel

/-- A sign pattern takes the value `1` on exactly `34` borderline pairs. -/
lemma s230sg_card_sign {σ : s230sg_Pair → Bool} (hσ : s230sg_IsSign σ) :
    ((univ.filter s230sg_border).filter fun M => σ M = true).card = 34 := by
  set B := univ.filter s230sg_border with hB
  have hsum := card_filter_add_card_filter_not (s := B) (fun M => σ M = true)
  rw [s230sg_card_border] at hsum
  have hinj : Set.InjOn s230sg_cpl (Set.univ : Set s230sg_Pair) := fun a _ b _ h => by
    rw [← s230sg_cpl_cpl a, h, s230sg_cpl_cpl]
  have h1 : (B.filter fun M => σ M = true).card ≤ (B.filter fun M => ¬ σ M = true).card := by
    refine card_le_card_of_injOn s230sg_cpl (fun M hM => ?_) (hinj.mono (Set.subset_univ _))
    obtain ⟨hMB, hs⟩ := mem_filter.1 (mem_coe.1 hM)
    have hb := (mem_filter.1 hMB).2
    refine mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, s230sg_border_cpl hb⟩, ?_⟩)
    rw [hσ M hb, hs]; decide
  have h2 : (B.filter fun M => ¬ σ M = true).card ≤ (B.filter fun M => σ M = true).card := by
    refine card_le_card_of_injOn s230sg_cpl (fun M hM => ?_) (hinj.mono (Set.subset_univ _))
    obtain ⟨hMB, hs⟩ := mem_filter.1 (mem_coe.1 hM)
    have hb := (mem_filter.1 hMB).2
    refine mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, s230sg_border_cpl hb⟩, ?_⟩)
    rw [hσ M hb]; simpa using hs
  omega

/-- The book's labels, as a product. -/
lemma s230sg_bookS_eq (σ : s230sg_Pair → Bool) :
    s230_bookS σ = (univ : Finset Bool) ×ˢ ((univ : Finset s230_P) ×ˢ
      ((univ.filter fun M : s230sg_Pair => s230_sz M.1 + s230_sz M.2 ≤ 3) ∪
        ((univ.filter s230sg_border).filter fun M => σ M = true))) := by
  ext ⟨c, a, mD, mE⟩
  simp only [s230_bookS, s230sg_border, mem_filter, mem_univ, true_and, mem_product,
    mem_union]
  constructor
  · rintro ⟨h1, h2, h3 | ⟨h3, h4⟩⟩
    · exact Or.inl h3
    · exact Or.inr ⟨⟨h1, h2, h3⟩, h4⟩
  · rintro (h | ⟨⟨h1, h2, h3⟩, h4⟩)
    · exact ⟨by omega, by omega, Or.inl h⟩
    · exact ⟨h1, h2, Or.inr ⟨h3, h4⟩⟩

/-- For a sign pattern the book's set of labels has `8 · 127 = 1016` members. -/
lemma s230sg_card_bookS {σ : s230sg_Pair → Bool} (hσ : s230sg_IsSign σ) :
    (s230_bookS σ).card = 1016 := by
  rw [s230sg_bookS_eq, card_product, card_product, card_union_of_disjoint, s230sg_card_low,
    s230sg_card_sign hσ]
  · simp [Finset.card_univ]
  · rw [Finset.disjoint_left]
    intro M h1 h2
    have := (mem_filter.1 h1).2
    have := (mem_filter.1 (mem_filter.1 h2).1).2.2.2
    omega

/-- The points of `𝓕_S`, as a sum type. -/
def s230sg_ptEquiv (S : Finset s230_Lab) : s230_FPt S ≃ Bool ⊕ s230_P ⊕ s230_P ⊕ S where
  toFun p := match p with
    | ⟨.r, _⟩ => .inl false
    | ⟨.y, _⟩ => .inl true
    | ⟨.d i, _⟩ => .inr (.inl i)
    | ⟨.e i, _⟩ => .inr (.inr (.inl i))
    | ⟨.t l, h⟩ => .inr (.inr (.inr ⟨l, h⟩))
  invFun q := match q with
    | .inl false => ⟨.r, trivial⟩
    | .inl true => ⟨.y, trivial⟩
    | .inr (.inl i) => ⟨.d i, trivial⟩
    | .inr (.inr (.inl i)) => ⟨.e i, trivial⟩
    | .inr (.inr (.inr l)) => ⟨.t l.val, l.property⟩
  left_inv p := by rcases p with ⟨_ | _ | _ | _ | _, _⟩ <;> rfl
  right_inv q := by rcases q with (_ | _) | i | i | l <;> rfl

/-- The number of points of `𝓕_S` is `10 + |S|`. -/
lemma s230sg_card_FPt (S : Finset s230_Lab) : Fintype.card (s230_FPt S) = 10 + S.card := by
  rw [Fintype.card_congr (s230sg_ptEquiv S)]
  simp [Fintype.card_sum]
  ring

/-- **The count of the book**: for every sign pattern `σ`, `𝓕_σ` has `1,026` points. -/
theorem s230sg_card_points {σ : s230sg_Pair → Bool} (hσ : s230sg_IsSign σ) :
    Fintype.card (s230_FPt (s230_bookS σ)) = 1026 := by
  rw [s230sg_card_FPt, s230sg_card_bookS hσ]

/-! ## The labels that occur -/

variable {n : ℕ} (D E0 : Finset (Fin n)) (r y : Fin n)

/-- The size of the class `i` of `Q`. -/
def s230sg_cls (Q : Finset (Fin n)) (π : Fin n → s230_P) (i : s230_P) : ℕ :=
  (Q.filter fun d => π d = i).card

/-- (Bal) every class differs from its mean by less than `sb`. -/
def s230sg_Bal (sb : ℝ) (π : Fin n → s230_P) : Prop :=
  ∀ i, |(s230sg_cls D π i : ℝ) - D.card / 4| < sb ∧ |(s230sg_cls E0 π i : ℝ) - E0.card / 4| < sb

/-- (N5) every point of `T` has a label with `s(M) ≤ s₀`. -/
def s230sg_N5P (s0 : ℕ) (π : Fin n → s230_P) (x : s230_St n) : Prop :=
  ∀ v ∈ s230_T D E0 r y, s230_sP D E0 π (s230_labP D E0 r y π x v).2.2.1
    (s230_labP D E0 r y π x v).2.2.2 ≤ s0

/-- (N6) every admissible label with `s(M) ≤ s₀` occurs. -/
def s230sg_N6P (s0 : ℕ) (π : Fin n → s230_P) (x : s230_St n) : Prop :=
  ∀ l : s230_Lab, s230_admL l → s230_sP D E0 π l.2.2.1 l.2.2.2 ≤ s0 →
    ∃ v ∈ s230_T D E0 r y, s230_labP D E0 r y π x v = l

/-- The sign pattern read off from the key: `σ(M) = [s(M) ≤ s₀]`. -/
def s230sg_sig (π : Fin n → s230_P) (s0 : ℕ) (M : s230sg_Pair) : Bool :=
  decide (s230_sP D E0 π M.1 M.2 ≤ s0)

variable {D E0 r y}

lemma s230sg_card_filter (Q : Finset (Fin n)) (π : Fin n → s230_P) (f : s230_P → Bool) :
    (Q.filter fun d => f (π d) = true).card =
      ∑ i, if f i = true then s230sg_cls Q π i else 0 := by
  rw [card_eq_sum_card_fiberwise (f := π) (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun i _ => ?_
  rw [filter_filter]
  split_ifs with h
  · unfold s230sg_cls
    congr 1
    refine filter_congr fun d _ => ?_
    constructor
    · exact fun h' => h'.2
    · intro h'; exact ⟨by rw [h']; exact h, h'⟩
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro d - ⟨h1, h2⟩
    exact h (h2 ▸ h1)

lemma s230sg_sum_bounds {c : s230_P → ℕ} {a b : ℕ} (h : ∀ i, a ≤ c i ∧ c i ≤ b)
    (f : s230_P → Bool) :
    s230_sz f * a ≤ ∑ i, (if f i = true then c i else 0) ∧
      ∑ i, (if f i = true then c i else 0) ≤ s230_sz f * b := by
  rw [← sum_filter]
  unfold s230_sz
  refine ⟨?_, ?_⟩
  · have := card_nsmul_le_sum (univ.filter fun i => f i = true) c a fun i _ => (h i).1
    simpa [smul_eq_mul] using this
  · have := sum_le_card_nsmul (univ.filter fun i => f i = true) c b fun i _ => (h i).2
    simpa [smul_eq_mul] using this

/-- `24 s(M)` lies between `(|M_D| + |M_E|)(5k + 1)` and `(|M_D| + |M_E|)(7k + 6l - 1)`. -/
lemma s230sg_sP_bounds {π : Fin n → s230_P} {k l : ℕ}
    (h : ∀ i, 5 * k + 1 ≤ 24 * s230sg_cls D π i ∧ 24 * s230sg_cls D π i ≤ 7 * k + 6 * l - 1 ∧
      5 * k + 1 ≤ 24 * s230sg_cls E0 π i ∧ 24 * s230sg_cls E0 π i ≤ 7 * k + 6 * l - 1)
    (mD mE : s230_P → Bool) :
    (s230_sz mD + s230_sz mE) * (5 * k + 1) ≤ 24 * s230_sP D E0 π mD mE ∧
      24 * s230_sP D E0 π mD mE ≤ (s230_sz mD + s230_sz mE) * (7 * k + 6 * l - 1) := by
  unfold s230_sP
  rw [s230sg_card_filter, s230sg_card_filter]
  have hD := s230sg_sum_bounds (c := fun i => 24 * s230sg_cls D π i)
    (fun i => ⟨(h i).1, (h i).2.1⟩) mD
  have hE := s230sg_sum_bounds (c := fun i => 24 * s230sg_cls E0 π i)
    (fun i => ⟨(h i).2.2.1, (h i).2.2.2⟩) mE
  have eD : ∑ i, (if mD i = true then 24 * s230sg_cls D π i else 0) =
      24 * ∑ i, (if mD i = true then s230sg_cls D π i else 0) := by
    rw [mul_sum]; refine sum_congr rfl fun i _ => ?_; split_ifs <;> simp
  have eE : ∑ i, (if mE i = true then 24 * s230sg_cls E0 π i else 0) =
      24 * ∑ i, (if mE i = true then s230sg_cls E0 π i else 0) := by
    rw [mul_sum]; refine sum_congr rfl fun i _ => ?_; split_ifs <;> simp
  rw [eD] at hD
  rw [eE] at hE
  constructor <;> nlinarith [hD.1, hD.2, hE.1, hE.2]

/-- (Bal) with `sb = k/24`, `|D| = k`, `|E₀| = k + l - 1`, in whole numbers. -/
lemma s230sg_bal_nat {π : Fin n → s230_P} {k l : ℕ} (hl : 1 ≤ l) (hD : D.card = k)
    (hE : E0.card = k + l - 1) (hB : s230sg_Bal D E0 ((k : ℝ) / 24) π) (i : s230_P) :
    5 * k + 1 ≤ 24 * s230sg_cls D π i ∧ 24 * s230sg_cls D π i ≤ 7 * k + 6 * l - 1 ∧
      5 * k + 1 ≤ 24 * s230sg_cls E0 π i ∧ 24 * s230sg_cls E0 π i ≤ 7 * k + 6 * l - 1 := by
  obtain ⟨h1, h2⟩ := hB i
  rw [hD] at h1
  rw [hE] at h2
  have hEr : ((k + l - 1 : ℕ) : ℝ) = k + l - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hEr] at h2
  obtain ⟨a1, a2⟩ := abs_lt.1 h1
  obtain ⟨b1, b2⟩ := abs_lt.1 h2
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have c1 : (5 * k : ℝ) < 24 * s230sg_cls D π i := by linarith
  have c2 : (24 * s230sg_cls D π i : ℝ) < 7 * k + 6 * l - 1 + 1 := by linarith
  have c3 : (5 * k : ℝ) < 24 * s230sg_cls E0 π i := by linarith
  have c4 : (24 * s230sg_cls E0 π i : ℝ) < 7 * k + 6 * l - 1 + 1 := by linarith
  have d1 : 5 * k < 24 * s230sg_cls D π i := by exact_mod_cast c1
  have d3 : 5 * k < 24 * s230sg_cls E0 π i := by exact_mod_cast c3
  have d2 : 24 * s230sg_cls D π i < 7 * k + 6 * l := by
    have : (24 * s230sg_cls D π i : ℝ) < 7 * k + 6 * l := by linarith
    exact_mod_cast this
  have d4 : 24 * s230sg_cls E0 π i < 7 * k + 6 * l := by
    have : (24 * s230sg_cls E0 π i : ℝ) < 7 * k + 6 * l := by linarith
    exact_mod_cast this
  omega

lemma s230sg_sz_le_iff (f : s230_P → Bool) : s230_sz f ≤ 3 ↔ ∃ i, f i = false := by
  constructor
  · exact s230_exists_false
  · rintro ⟨i, hi⟩
    unfold s230_sz
    have : (univ.filter fun j => f j = true) ⊂ univ :=
      ssubset_univ_iff.2 fun h => by
        have := (Finset.ext_iff.1 h i).2 (mem_univ _)
        simp [hi] at this
    have := card_lt_card this
    rw [show (univ : Finset s230_P).card = 4 by simp [Finset.card_univ]] at this
    omega

lemma s230sg_sP_cpl (π : Fin n → s230_P) (M : s230sg_Pair) :
    s230_sP D E0 π M.1 M.2 + s230_sP D E0 π (s230sg_cpl M).1 (s230sg_cpl M).2 =
      D.card + E0.card := by
  unfold s230_sP s230sg_cpl
  have h1 := card_filter_add_card_filter_not (s := D) (fun d => M.1 (π d) = true)
  have h2 := card_filter_add_card_filter_not (s := E0) (fun d => M.2 (π d) = true)
  have e1 : (D.filter fun d => (!M.1 (π d)) = true) = D.filter fun d => ¬ M.1 (π d) = true := by
    ext; simp
  have e2 : (E0.filter fun d => (!M.2 (π d)) = true) =
      E0.filter fun d => ¬ M.2 (π d) = true := by
    ext; simp
  simp only
  rw [e1, e2]
  omega

/-- **The labels that occur are those of a sign pattern** (the book's proof of (c)). -/
theorem s230sg_labs_eq {x : s230_St n} {k l : ℕ} (hl : 1 ≤ l) (hkl : 6 * l + 120 ≤ k)
    (hD : D.card = k) (hE : E0.card = k + l - 1) (hB : s230_Base D E0 r y x)
    (hKG : s230_KG D E0 (k - 15) (k + l + 17) (s230_pat r y x))
    (hBal : s230sg_Bal D E0 ((k : ℝ) / 24) (s230_pat r y x))
    (hN5 : s230sg_N5P D E0 r y (k - 15) (s230_pat r y x) x)
    (hN6 : s230sg_N6P D E0 r y (k - 15) (s230_pat r y x) x) :
    s230sg_IsSign (s230sg_sig D E0 (s230_pat r y x) (k - 15)) ∧
      s230_labs D E0 r y x = s230_bookS (s230sg_sig D E0 (s230_pat r y x) (k - 15)) := by
  classical
  set π := s230_pat r y x with hπ
  have hb := s230sg_sP_bounds (D := D) (E0 := E0) (π := π) (s230sg_bal_nat hl hD hE hBal)
  have htot : ∀ M : s230sg_Pair, s230_sP D E0 π M.1 M.2 +
      s230_sP D E0 π (s230sg_cpl M).1 (s230sg_cpl M).2 = 2 * k + l - 1 := by
    intro M; rw [s230sg_sP_cpl, hD, hE]; omega
  refine ⟨fun M hM => ?_, ?_⟩
  · -- the complement argument
    obtain ⟨h1, h2, h3⟩ := hM
    obtain ⟨c1, c2, c3⟩ := s230sg_border_cpl ⟨h1, h2, h3⟩
    have hK1 := hKG.2.2 M.1 M.2 ((s230sg_sz_le_iff _).1 h1) ((s230sg_sz_le_iff _).1 h2)
    have hK2 := hKG.2.2 (s230sg_cpl M).1 (s230sg_cpl M).2 ((s230sg_sz_le_iff _).1 c1)
      ((s230sg_sz_le_iff _).1 c2)
    have ht := htot M
    unfold s230sg_sig
    by_cases hs : s230_sP D E0 π M.1 M.2 ≤ k - 15
    · have : ¬ s230_sP D E0 π (s230sg_cpl M).1 (s230sg_cpl M).2 ≤ k - 15 := by omega
      simp [hs, this]
    · have : s230_sP D E0 π (s230sg_cpl M).1 (s230sg_cpl M).2 ≤ k - 15 := by omega
      simp [hs, this]
  · ext ⟨c, a, mD, mE⟩
    -- membership in `labs`
    have hmem : (c, a, mD, mE) ∈ s230_labs D E0 r y x ↔
        s230_admL (c, a, mD, mE) ∧ s230_sP D E0 π mD mE ≤ k - 15 := by
      constructor
      · intro h
        obtain ⟨v, hv, hlv⟩ := mem_image.1 h
        have hG : s230_Gd D E0 v x := ⟨hB.hitD v hv, hB.hitE v hv⟩
        have hadm := s230_lab_adm (r := r) (y := y) π hG
        have h5 := hN5 v hv
        change s230_labP D E0 r y π x v = _ at hlv
        rw [hlv] at hadm h5
        exact ⟨hadm, h5⟩
      · rintro ⟨h1, h2⟩
        obtain ⟨v, hv, hlv⟩ := hN6 _ h1 h2
        exact mem_image.2 ⟨v, hv, hlv⟩
    rw [hmem, s230_bookS, mem_filter]
    simp only [mem_univ, true_and, s230_admL, s230sg_sig]
    rw [← s230sg_sz_le_iff, ← s230sg_sz_le_iff]
    have hbd := hb mD mE
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, h2, ?_⟩
      by_cases h4 : s230_sz mD + s230_sz mE ≤ 3
      · exact Or.inl h4
      · right
        refine ⟨?_, by simpa using h3⟩
        by_contra h5
        have h6 : 5 ≤ s230_sz mD + s230_sz mE := by omega
        have := Nat.mul_le_mul_right (5 * k + 1) h6
        omega
    · rintro ⟨h1, h2, h3 | ⟨-, h4⟩⟩
      · refine ⟨⟨h1, h2⟩, ?_⟩
        have := Nat.mul_le_mul_right (7 * k + 6 * l - 1) h3
        omega
      · exact ⟨⟨h1, h2⟩, by simpa using h4⟩

end Modal.S230
