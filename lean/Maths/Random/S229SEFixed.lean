import Maths.Random.S229SECase1

/-!
# S229SE: case (i) of the book's Lemma 3 (Theorem 14.29) on one fixed set

Proves `s229se_Case1Set` of `S229SECase1.lean` (`s229se_case1Set`): for a fixed set `a`,
`r ≠ y` and `r' ≠ y'` in `a` with `(r', y') ≠ (r, y)`, and `m = |a|`,
`P(Q₀(a∖{r,y}) r y ∧ Q₀(a∖{r',y'}) r' y') ≤ c · f(m)`, with `c = 16 · 2^{-m}` if `r' = r` or
`y' = y` and `c = 64 · 4^{-m}` otherwise (`s229se_c1w`), at `p = 1/2` and every size `n`.
Together with `S229SECase1.lean` this proves `s229se_Piece1` (case (i), `C = 288`).

## Proof (the book's route, with explicit blocks)

`Q₀` on `a` says `r ↛ r`, `r → y`, `y` misses `a` (`s229sf_ymiss`), and for `v ∈ a∖{r,y}`:
`r ↛ v` or `v` misses `a` (`s229sf_rv`). The event of both triples implies a conjunction of
prescribed arrows (sets `F` absent, `T` present) and, for `v` in a set `V`, the block events
`s229sf_H a R y v`: `y ↛ v`, and no arrow from `R` to `v` or `v` misses `a`; these read disjoint
sets of arrows, so the probability is `2^{-|F|-|T|} h(|R|, m)^{|V|}` (`s229sf_pr_prod`), with
`h(1,m) = (1+2^{-m})/4` and `h(2,m) = (1+3·2^{-m})/8`.

* `r' = r` (`s229sf_caseA`): `F = {rr, yy, yr, yy'} ∪ {y'} × a`, `T = {ry, ry'}`,
  `V = a∖{r,y,y'}`, `R = {r}`: the probability is `2^{-m-6} h₁^{m-3} ≤ 16 · 2^{-m} f(m)`.
* `y' = y`, `r' ≠ r` (`s229sf_caseB`): `F = {rr, yy, yr, yr', r'r'}`, `T = {ry, r'y}`,
  `V = a∖{r,y,r'}`, `R = {r, r'}`: `2^{-7} h₂^{m-3} ≤ 16 · 2^{-m} f(m)`, using
  `h₂^j ≤ 4 (h₁/2)^j` for `j ≤ m` (`s229sf_rho`: `(1+2·2^{-m})^m ≤ e < 4`).
* `r, y, r', y'` distinct (`s229sf_caseC`): `F = {rr, yy, yr, yy', yr', r'r'} ∪ {y'} × a`,
  `T = {ry, r'y'}`, `V = a∖{r,y,r',y'}`, `R = {r, r'}`: `2^{-m-8} h₂^{m-4} ≤ 64 · 4^{-m} f(m)`.
* `r' = y` or `y' = r` (`s229sf_zero`): probability `0` (`y` resp. `y'` misses `a`).

The book's per-case constants (`2^{-m}`, `C 2^{-m}`, `C 4^{-m}`) are made explicit; the
sharper `r' ≠ r` bound of the book ("at most `1/2 + 2^{-m}` unless `r → v`") is replaced by the
block probability `h₂ = (1+3·2^{-m})/8 ≈ h₁/2`, which gives the same order.

## Not formalised

Nothing of `s229se_Case1Set` is left out.
-/

namespace Modal.S229S

open Finset Real Modal.Random Modal.S228

variable {n : ℕ}

/-! ## The blocks -/

/-- The block event at `v`: `y ↛ v`, and no arrow from `R` to `v` or `v` misses `a`. -/
def s229sf_H (a R : Finset (Fin n)) (y v : Fin n) (x : Fin n × Fin n → Bool) : Prop :=
  (∀ i ∈ ({(y, v)} : Finset (Fin n × Fin n)), x i = false) ∧
    ((∀ i ∈ R ×ˢ ({v} : Finset (Fin n)), x i = false) ∨
      ∀ i ∈ ({v} : Finset (Fin n)) ×ˢ a, x i = false)

/-- The arrows of the block at `v`. -/
def s229sf_K (a R : Finset (Fin n)) (y v : Fin n) : Finset (Fin n × Fin n) :=
  {(y, v)} ∪ (R ×ˢ ({v} : Finset (Fin n)) ∪ ({v} : Finset (Fin n)) ×ˢ a)

/-- The probability of one block: `(1 - (1 - 2^{-c})(1 - 2^{-m}))/2`. -/
noncomputable def s229sf_h (c m : ℕ) : ℝ :=
  (1 / 2 : ℝ) * (1 - (1 - (1 / 2 : ℝ) ^ c) * (1 - (1 / 2 : ℝ) ^ m))

lemma s229sf_dep_H (a R : Finset (Fin n)) (y v : Fin n) :
    Modal.Random.DependsOn (s229sf_H a R y v) ↑(s229sf_K a R y v) :=
  ((Modal.S217.dep_allEq _ false).and (s228_dep_or (Modal.S217.dep_allEq _ false)
    (Modal.S217.dep_allEq _ false))).mono (by
      intro i hi; simp only [s229sf_K, Finset.coe_union, Set.mem_union] at hi ⊢; tauto)

lemma s229sf_pr_H {a R : Finset (Fin n)} {y v : Fin n} (hyR : y ∉ R) (hvR : v ∉ R)
    (hvy : v ≠ y) : pr (1 / 2) (s229sf_H a R y v) = s229sf_h R.card a.card := by
  unfold s229sf_H
  rw [pr_and (Modal.S217.dep_allEq _ _) (s228_dep_or (Modal.S217.dep_allEq _ _)
    (Modal.S217.dep_allEq _ _)) (by
      rw [Set.disjoint_union_right]
      constructor
      · rw [Finset.disjoint_coe, Finset.disjoint_left]
        rintro ⟨u, w⟩ h1 h2
        simp only [Finset.mem_singleton, Finset.mem_product, Prod.mk.injEq] at h1 h2
        exact hyR (h1.1 ▸ h2.1)
      · rw [Finset.disjoint_coe, Finset.disjoint_left]
        rintro ⟨u, w⟩ h1 h2
        simp only [Finset.mem_singleton, Finset.mem_product, Prod.mk.injEq] at h1 h2
        exact hvy (h2.1.symm.trans h1.1))]
  rw [s228_pr_or (Modal.S217.dep_allEq _ _) (Modal.S217.dep_allEq _ _) (by
    rw [Finset.disjoint_coe, Finset.disjoint_left]
    rintro ⟨u, w⟩ h1 h2
    simp only [Finset.mem_singleton, Finset.mem_product] at h1 h2
    rw [h2.1] at h1
    exact hvR h1.1)]
  rw [pr_allFalse, pr_allFalse, pr_allFalse]
  simp only [Finset.card_singleton, Finset.card_product, mul_one, one_mul, S228.half_sub]
  unfold s229sf_h
  ring

/-- **The product of the blocks** with a base event on arrows outside the blocks. -/
lemma s229sf_pr_prod {a R V : Finset (Fin n)} {y : Fin n} {F T : Finset (Fin n × Fin n)}
    (hyR : y ∉ R) (hVR : ∀ v ∈ V, v ∉ R) (hVy : y ∉ V) (hFT : Disjoint F T)
    (hdis : ∀ i ∈ F ∪ T, ∀ v ∈ V, i ∉ s229sf_K a R y v) :
    pr (1 / 2) (fun x => ((∀ i ∈ F, x i = false) ∧ (∀ i ∈ T, x i = true)) ∧
      ∀ v ∈ V, s229sf_H a R y v x) =
      (1 / 2 : ℝ) ^ (F.card + T.card) * s229sf_h R.card a.card ^ V.card := by
  have hdV := DependsOn.forall_finset V (fun v => s229sf_H a R y v)
    (fun v => ↑(s229sf_K a R y v)) fun v _ => s229sf_dep_H a R y v
  rw [pr_and ((Modal.S217.dep_allEq F false).and (Modal.S217.dep_allEq T true)) hdV (by
    refine Set.disjoint_iUnion₂_right.2 fun v hv => ?_
    rw [Set.disjoint_left]
    intro i hi hi'
    refine hdis i ?_ v hv hi'
    rcases hi with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ h)]
  rw [pr_and (Modal.S217.dep_allEq F false) (Modal.S217.dep_allEq T true)
    (Finset.disjoint_coe.2 hFT), pr_allFalse, pr_allTrue]
  rw [pr_forall_finset V _ (fun v => ↑(s229sf_K a R y v)) (fun v _ => s229sf_dep_H a R y v) (by
    intro v hv v' hv' hvv'
    rw [Finset.disjoint_coe, Finset.disjoint_left]
    rintro ⟨u, w⟩ h1 h2
    have hvy : v ≠ y := fun h => hVy (h ▸ hv)
    have hv'y : v' ≠ y := fun h => hVy (h ▸ hv')
    simp only [s229sf_K, Finset.mem_union, Finset.mem_singleton, Finset.mem_product,
      Prod.mk.injEq] at h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨h3, rfl⟩ | ⟨rfl, -⟩ <;>
      rcases h2 with ⟨h4, h5⟩ | ⟨h4, h5⟩ | ⟨h4, -⟩
    all_goals simp_all)]
  rw [Finset.prod_congr rfl fun v hv => s229sf_pr_H hyR (hVR v hv) fun h => hVy (h ▸ hv),
    Finset.prod_const, S228.half_sub, pow_add]

/-- A base arrow outside every block. -/
lemma s229sf_notK {a R V P : Finset (Fin n)} {y : Fin n} (hVP : ∀ v ∈ V, v ∉ P)
    {i : Fin n × Fin n} (h1 : i.1 ∈ P) (h2 : i.2 ∈ P ∨ (i.1 ∉ R ∧ i.1 ≠ y)) :
    ∀ v ∈ V, i ∉ s229sf_K a R y v := by
  intro v hv hi
  obtain ⟨u, w⟩ := i
  simp only [s229sf_K, Finset.mem_union, Finset.mem_singleton, Finset.mem_product,
    Prod.mk.injEq] at hi h1 h2
  rcases hi with ⟨rfl, rfl⟩ | ⟨h3, rfl⟩ | ⟨rfl, -⟩
  · rcases h2 with h | h
    · exact hVP _ hv h
    · exact h.2 rfl
  · rcases h2 with h | h
    · exact hVP _ hv h
    · exact h.1 h3
  · exact hVP _ hv h1

/-! ## What `Q₀` on `a` says -/

section access

variable {a : Finset (Fin n)} {r y : Fin n} {x : Fin n × Fin n → Bool}

lemma s229sf_Sx (hr : r ∈ a) (hy : y ∈ a) : Sx (a \ {r, y}) r y = a := by
  ext v
  rw [mem_Sx]
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
  constructor
  · rintro (rfl | rfl | ⟨h, -⟩)
    · exact hr
    · exact hy
    · exact h
  · intro hv
    by_cases h1 : v = r
    · exact Or.inl h1
    by_cases h2 : v = y
    · exact Or.inr (Or.inl h2)
    exact Or.inr (Or.inr ⟨hv, h1, h2⟩)

lemma s229sf_rr (h : s229sa_Q0 (a \ {r, y}) r y x) : x (r, r) = false := h.1.1 _ (by simp)

lemma s229sf_ry (h : s229sa_Q0 (a \ {r, y}) r y x) : x (r, y) = true := h.1.2 _ (by simp)

/-- Under `Q₀`, `y` misses `a`. -/
lemma s229sf_ymiss (h : s229sa_Q0 (a \ {r, y}) r y x) : ∀ w ∈ a, x (y, w) = false := by
  intro w hw
  by_cases h1 : w = r
  · rw [h1]; exact h.1.1 _ (by simp)
  by_cases h2 : w = y
  · rw [h2]; exact h.1.1 _ (by simp)
  exact (h.2 w (by simp [hw, h1, h2])).1 _ (by simp)

/-- Under `Q₀`, for `v ∈ a \ {r, y}`: `r ↛ v` or `v` misses `a`. -/
lemma s229sf_rv (hr : r ∈ a) (hy : y ∈ a) (h : s229sa_Q0 (a \ {r, y}) r y x) {v : Fin n}
    (hv : v ∈ a) (hvr : v ≠ r) (hvy : v ≠ y) :
    x (r, v) = false ∨ ∀ w ∈ a, x (v, w) = false := by
  rcases (h.2 v (by simp [hv, hvr, hvy])).2 with h1 | h1
  · exact Or.inl (h1 _ (by simp))
  · right
    intro w hw
    rw [s229sf_Sx hr hy] at h1
    exact h1 _ (Finset.mem_product.2 ⟨Finset.mem_singleton_self v, hw⟩)

end access

/-! ## Arithmetic -/

lemma s229sf_h1 (m : ℕ) : s229sf_h 1 m = (1 + (1 / 2 : ℝ) ^ m) / 4 := by
  unfold s229sf_h; ring

lemma s229sf_h2 (m : ℕ) : s229sf_h 2 m = (1 + 3 * (1 / 2 : ℝ) ^ m) / 8 := by
  unfold s229sf_h; ring

lemma s229sf_two_mul_le (m : ℕ) : 2 * m ≤ 2 ^ m := by
  induction m with
  | zero => simp
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h; norm_num
    · have : 2 ≤ 2 ^ j := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) h
      rw [pow_succ]; omega

/-- `h₂^j ≤ 4 (h₁/2)^j` for `j ≤ m`. -/
lemma s229sf_rho {j m : ℕ} (hj : j ≤ m) :
    s229sf_h 2 m ^ j ≤ 4 * (s229sf_h 1 m / 2) ^ j := by
  rw [s229sf_h1, s229sf_h2]
  set e : ℝ := (1 / 2 : ℝ) ^ m with he
  have e0 : 0 ≤ e := by positivity
  have hle : (1 + 3 * e) / 8 ≤ ((1 + e) / 4 / 2) * (1 + 2 * e) := by nlinarith
  have hme : (m : ℝ) * e ≤ 1 / 2 := by
    have h2 : (2 * m : ℝ) ≤ 2 ^ m := by exact_mod_cast s229sf_two_mul_le m
    have : (2 : ℝ) ^ m * e = 1 := by rw [he, ← mul_pow]; norm_num
    nlinarith
  have hexp : (1 + 2 * e) ^ j ≤ 4 := by
    have h1 : 1 + 2 * e ≤ Real.exp (2 * e) := by
      have := Real.add_one_le_exp (2 * e); linarith
    calc (1 + 2 * e) ^ j ≤ Real.exp (2 * e) ^ j := pow_le_pow_left₀ (by positivity) h1 j
      _ = Real.exp (j * (2 * e)) := by rw [← Real.exp_natCast_mul]
      _ ≤ Real.exp 1 := by
          apply Real.exp_le_exp.2
          have : (j : ℝ) ≤ m := by exact_mod_cast hj
          nlinarith
      _ ≤ 4 := by have := Real.exp_one_lt_d9; linarith
  calc ((1 + 3 * e) / 8) ^ j ≤ (((1 + e) / 4 / 2) * (1 + 2 * e)) ^ j :=
        pow_le_pow_left₀ (by positivity) hle j
    _ = ((1 + e) / 4 / 2) ^ j * (1 + 2 * e) ^ j := mul_pow _ _ _
    _ ≤ ((1 + e) / 4 / 2) ^ j * 4 := by gcongr
    _ = 4 * ((1 + e) / 4 / 2) ^ j := by ring

lemma s229sf_h1_ge (m : ℕ) : 1 / 4 ≤ s229sf_h 1 m := by
  rw [s229sf_h1]; have : (0 : ℝ) ≤ (1 / 2) ^ m := by positivity
  linarith

lemma s229sf_f_eq (m : ℕ) : s229se_f m = (1 / 2 : ℝ) ^ 4 * s229sf_h 1 m ^ (m - 2) := by
  rw [s229sf_h1]; rfl

lemma s229sf_arA {h : ℝ} (hh : 1 / 4 ≤ h) (j : ℕ) :
    (1 / 2 : ℝ) ^ (j + 3 + 6) * h ^ j ≤
      16 * (1 / 2 : ℝ) ^ (j + 3) * ((1 / 2) ^ 4 * h ^ (j + 1)) := by
  have hX : 0 ≤ (1 / 2 : ℝ) ^ j * h ^ j := by
    have : 0 ≤ h := by linarith
    positivity
  rw [pow_succ h j, pow_add, pow_add (1 / 2 : ℝ) j 3]
  nlinarith

lemma s229sf_arB {h1 h2 : ℝ} (hh : 1 / 4 ≤ h1) (j : ℕ) (hr : h2 ^ j ≤ 4 * (h1 / 2) ^ j) :
    (1 / 2 : ℝ) ^ 7 * h2 ^ j ≤ 16 * (1 / 2 : ℝ) ^ (j + 3) * ((1 / 2) ^ 4 * h1 ^ (j + 1)) := by
  have hX : 0 ≤ (1 / 2 : ℝ) ^ j * h1 ^ j := by
    have : 0 ≤ h1 := by linarith
    positivity
  rw [div_pow, div_eq_mul_inv, ← inv_pow, ← one_div] at hr
  rw [pow_succ h1 j, pow_add (1 / 2 : ℝ) j 3]
  nlinarith

lemma s229sf_arC {h1 h2 : ℝ} (hh : 1 / 4 ≤ h1) (j : ℕ) (hr : h2 ^ j ≤ 4 * (h1 / 2) ^ j) :
    (1 / 2 : ℝ) ^ (6 + (j + 4) + 2) * h2 ^ j ≤
      64 * (1 / 4 : ℝ) ^ (j + 4) * ((1 / 2) ^ 4 * h1 ^ (j + 2)) := by
  have h0 : 0 ≤ h1 := by linarith
  have hX : 0 ≤ (1 / 2 : ℝ) ^ j * (1 / 2) ^ j * h1 ^ j := by positivity
  rw [div_pow, div_eq_mul_inv, ← inv_pow, ← one_div] at hr
  have e1 : (1 / 2 : ℝ) ^ (6 + (j + 4) + 2) = (1 / 2) ^ j * (1 / 2) ^ 12 := by
    rw [← pow_add]; ring_nf
  have e2 : (1 / 4 : ℝ) ^ (j + 4) = (1 / 2) ^ j * (1 / 2) ^ j * (1 / 4) ^ 4 := by
    rw [pow_add, show (1 / 4 : ℝ) = 1 / 2 * (1 / 2) by norm_num, mul_pow (1 / 2 : ℝ)]
  rw [e1, e2, pow_add h1 j 2]
  have hh2 : 1 / 16 ≤ h1 ^ 2 := by nlinarith
  have hY : 0 ≤ (1 / 2 : ℝ) ^ j := by positivity
  have := mul_le_mul_of_nonneg_left hr hY
  nlinarith [mul_le_mul_of_nonneg_left hh2 hX]

/-! ## The three cases -/

section cases

variable {a : Finset (Fin n)}

lemma s229sf_card3 {u v w : Fin n} (h1 : u ≠ v) (h2 : u ≠ w) (h3 : v ≠ w) :
    ({u, v, w} : Finset (Fin n)).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair h3]

lemma s229sf_card4 {u v w z : Fin n} (h1 : u ≠ v) (h2 : u ≠ w) (h3 : u ≠ z) (h4 : v ≠ w)
    (h5 : v ≠ z) (h6 : w ≠ z) : ({u, v, w, z} : Finset (Fin n)).card = 4 := by
  rw [Finset.card_insert_of_notMem (by simp [h1, h2, h3]), s229sf_card3 h4 h5 h6]

lemma s229sf_cardV {s : Finset (Fin n)} (hs : s ⊆ a) : (a \ s).card = a.card - s.card :=
  Finset.card_sdiff_of_subset hs

/-- **Case `r' = r`.** -/
lemma s229sf_caseA {r y y' : Fin n} (hr : r ∈ a) (hy : y ∈ a) (hy' : y' ∈ a) (hry : r ≠ y)
    (hy'r : y' ≠ r) (hy'y : y' ≠ y) :
    pr (1 / 2) (fun x => s229sa_Q0 (a \ {r, y}) r y x ∧ s229sa_Q0 (a \ {r, y'}) r y' x) ≤
      16 * (1 / 2 : ℝ) ^ a.card * s229se_f a.card := by
  set F : Finset (Fin n × Fin n) := {(r, r), (y, y), (y, r), (y, y')} ∪ ({y'} : Finset _) ×ˢ a
  set T : Finset (Fin n × Fin n) := {(r, y), (r, y')}
  set V := a \ {r, y, y'}
  have himp : ∀ x, s229sa_Q0 (a \ {r, y}) r y x ∧ s229sa_Q0 (a \ {r, y'}) r y' x →
      ((∀ i ∈ F, x i = false) ∧ (∀ i ∈ T, x i = true)) ∧
        ∀ v ∈ V, s229sf_H a {r} y v x := by
    rintro x ⟨h, h'⟩
    refine ⟨⟨fun i hi => ?_, fun i hi => ?_⟩, fun v hv => ?_⟩
    · simp only [F, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_product] at hi
      rcases hi with (rfl | rfl | rfl | rfl) | ⟨h1, h2⟩
      · exact s229sf_rr h
      · exact s229sf_ymiss h _ hy
      · exact s229sf_ymiss h _ hr
      · exact s229sf_ymiss h _ hy'
      · obtain ⟨u, w⟩ := i
        simp only at h1 h2
        rw [h1]; exact s229sf_ymiss h' _ h2
    · simp only [T, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact s229sf_ry h
      · exact s229sf_ry h'
    · simp only [V, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      obtain ⟨hva, hvr, hvy, -⟩ := hv
      refine ⟨fun i hi => ?_, ?_⟩
      · rw [Finset.mem_singleton] at hi; rw [hi]; exact s229sf_ymiss h _ hva
      · rcases s229sf_rv hr hy h hva hvr hvy with h1 | h1
        · left; intro i hi
          simp only [Finset.mem_product, Finset.mem_singleton] at hi
          obtain ⟨u, w⟩ := i
          simp only at hi
          rw [hi.1, hi.2]; exact h1
        · right; intro i hi
          obtain ⟨u, w⟩ := i
          simp only [Finset.mem_product, Finset.mem_singleton] at hi
          rw [hi.1]; exact h1 _ hi.2
  refine (pr_mono (by norm_num) (by norm_num) himp).trans ?_
  have hFT : Disjoint F T := by
    have := hry.symm; have := hy'r.symm; have := hy'y.symm
    rw [Finset.disjoint_left]
    rintro ⟨u, w⟩ h1 h2
    simp only [F, T, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_product, Prod.mk.injEq] at h1 h2
    rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
  have hP : ∀ v ∈ V, v ∉ ({r, y, y'} : Finset (Fin n)) := fun v hv =>
    (Finset.mem_sdiff.1 hv).2
  have hdis : ∀ i ∈ F ∪ T, ∀ v ∈ V, i ∉ s229sf_K a {r} y v := by
    intro i hi
    refine s229sf_notK hP ?_ ?_
    · obtain ⟨u, w⟩ := i
      simp only [F, T, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_product, Prod.mk.injEq] at hi ⊢
      rcases hi with ((h | h | h | h) | ⟨h, -⟩) | (h | h) <;> simp [h]
    · obtain ⟨u, w⟩ := i
      simp only [F, T, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_product, Prod.mk.injEq] at hi ⊢
      rcases hi with ((h | h | h | h) | ⟨h, -⟩) | (h | h)
      all_goals first
        | (left; obtain ⟨rfl, rfl⟩ := h; simp)
        | (right; rw [h]; exact ⟨hy'r, hy'y⟩)
  rw [s229sf_pr_prod (Finset.notMem_singleton.2 hry.symm) (fun v hv h => hP v hv (by
    rw [Finset.mem_singleton] at h; simp [h])) (fun h => hP y h (by simp)) hFT hdis]
  have hcF : F.card = 4 + a.card := by
    rw [Finset.card_union_of_disjoint, Finset.card_product, Finset.card_singleton, one_mul]
    · congr 1
      rw [Finset.card_insert_of_notMem (by simp [hry, hy'r.symm]),
        Finset.card_insert_of_notMem (by simp [hry.symm, hy'y.symm]),
        Finset.card_pair (by simp [hy'r.symm])]
    · rw [Finset.disjoint_left]
      rintro ⟨u, w⟩ h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_product,
        Prod.mk.injEq] at h1 h2
      rcases h1 with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp_all
  have hcT : T.card = 2 := Finset.card_pair (by simp [hy'y.symm])
  have h3 : ({r, y, y'} : Finset (Fin n)).card = 3 := s229sf_card3 hry hy'r.symm hy'y.symm
  have hsub : ({r, y, y'} : Finset (Fin n)) ⊆ a := by
    intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  have hcV : V.card = a.card - 3 := by rw [s229sf_cardV hsub, h3]
  have hm : 3 ≤ a.card := h3 ▸ Finset.card_le_card hsub
  rw [hcF, hcT, hcV, Finset.card_singleton, s229sf_f_eq]
  obtain ⟨j, hj⟩ : ∃ j, a.card = j + 3 := ⟨a.card - 3, by omega⟩
  rw [hj, show j + 3 - 3 = j by omega, show j + 3 - 2 = j + 1 by omega,
    show 4 + (j + 3) + 2 = j + 3 + 6 by omega]
  exact s229sf_arA (s229sf_h1_ge _) j

/-- The block at `v` with two roots, from `Q₀` for `(r, y)` and for `(r', y')`. -/
lemma s229sf_H2_of {r y r' y' v : Fin n} {x : Fin n × Fin n → Bool} (hr : r ∈ a) (hy : y ∈ a)
    (hr' : r' ∈ a) (hy' : y' ∈ a) (h : s229sa_Q0 (a \ {r, y}) r y x)
    (h' : s229sa_Q0 (a \ {r', y'}) r' y' x) (hva : v ∈ a) (hvr : v ≠ r) (hvy : v ≠ y)
    (hvr' : v ≠ r') (hvy' : v ≠ y') : s229sf_H a {r, r'} y v x := by
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [Finset.mem_singleton] at hi; rw [hi]; exact s229sf_ymiss h _ hva
  · rcases s229sf_rv hr hy h hva hvr hvy with h1 | h1
    · rcases s229sf_rv hr' hy' h' hva hvr' hvy' with h2 | h2
      · left; intro i hi
        obtain ⟨u, w⟩ := i
        simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_insert] at hi
        obtain ⟨rfl | rfl, rfl⟩ := hi
        · exact h1
        · exact h2
      · right; intro i hi
        obtain ⟨u, w⟩ := i
        simp only [Finset.mem_product, Finset.mem_singleton] at hi
        rw [hi.1]; exact h2 _ hi.2
    · right; intro i hi
      obtain ⟨u, w⟩ := i
      simp only [Finset.mem_product, Finset.mem_singleton] at hi
      rw [hi.1]; exact h1 _ hi.2

/-- **Case `y' = y`, `r' ≠ r`.** -/
lemma s229sf_caseB {r y r' : Fin n} (hr : r ∈ a) (hy : y ∈ a) (hr' : r' ∈ a) (hry : r ≠ y)
    (hr'r : r' ≠ r) (hr'y : r' ≠ y) :
    pr (1 / 2) (fun x => s229sa_Q0 (a \ {r, y}) r y x ∧ s229sa_Q0 (a \ {r', y}) r' y x) ≤
      16 * (1 / 2 : ℝ) ^ a.card * s229se_f a.card := by
  set F : Finset (Fin n × Fin n) := {(r, r), (y, y), (y, r), (y, r'), (r', r')}
  set T : Finset (Fin n × Fin n) := {(r, y), (r', y)}
  set V := a \ {r, y, r'}
  have himp : ∀ x, s229sa_Q0 (a \ {r, y}) r y x ∧ s229sa_Q0 (a \ {r', y}) r' y x →
      ((∀ i ∈ F, x i = false) ∧ (∀ i ∈ T, x i = true)) ∧
        ∀ v ∈ V, s229sf_H a {r, r'} y v x := by
    rintro x ⟨h, h'⟩
    refine ⟨⟨fun i hi => ?_, fun i hi => ?_⟩, fun v hv => ?_⟩
    · simp only [F, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl
      · exact s229sf_rr h
      · exact s229sf_ymiss h _ hy
      · exact s229sf_ymiss h _ hr
      · exact s229sf_ymiss h _ hr'
      · exact s229sf_rr h'
    · simp only [T, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact s229sf_ry h
      · exact s229sf_ry h'
    · simp only [V, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      obtain ⟨hva, hvr, hvy, hvr'⟩ := hv
      exact s229sf_H2_of hr hy hr' hy h h' hva hvr hvy hvr' hvy
  refine (pr_mono (by norm_num) (by norm_num) himp).trans ?_
  have := hry.symm; have := hr'r.symm; have := hr'y.symm
  have hFT : Disjoint F T := by
    rw [Finset.disjoint_left]
    rintro ⟨u, w⟩ h1 h2
    simp only [F, T, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h2
    rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
  have hP : ∀ v ∈ V, v ∉ ({r, y, r'} : Finset (Fin n)) := fun v hv =>
    (Finset.mem_sdiff.1 hv).2
  have hdis : ∀ i ∈ F ∪ T, ∀ v ∈ V, i ∉ s229sf_K a {r, r'} y v := by
    intro i hi
    refine s229sf_notK hP ?_ (Or.inl ?_)
    · obtain ⟨u, w⟩ := i
      simp only [F, T, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq] at hi ⊢
      rcases hi with (h | h | h | h | h) | (h | h) <;> simp [h]
    · obtain ⟨u, w⟩ := i
      simp only [F, T, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq] at hi ⊢
      rcases hi with (h | h | h | h | h) | (h | h) <;> simp [h]
  have hyR : y ∉ ({r, r'} : Finset (Fin n)) := by simp [hry.symm, hr'y.symm]
  rw [s229sf_pr_prod hyR (fun v hv h => hP v hv (by
    simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢; tauto))
    (fun h => hP y h (by simp)) hFT hdis]
  have hcF : F.card = 5 := by
    rw [Finset.card_insert_of_notMem (by simp [hry, hr'r.symm]),
      Finset.card_insert_of_notMem (by simp [hry.symm, hr'y.symm]),
      Finset.card_insert_of_notMem (by simp [hr'r.symm, hr'y.symm]),
      Finset.card_pair (by simp [hr'y.symm])]
  have hcT : T.card = 2 := Finset.card_pair (by simp [hr'r.symm])
  have hcR : ({r, r'} : Finset (Fin n)).card = 2 := Finset.card_pair hr'r.symm
  have h3 : ({r, y, r'} : Finset (Fin n)).card = 3 := s229sf_card3 hry hr'r.symm hr'y.symm
  have hsub : ({r, y, r'} : Finset (Fin n)) ⊆ a := by
    intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  have hcV : V.card = a.card - 3 := by rw [s229sf_cardV hsub, h3]
  have hm : 3 ≤ a.card := h3 ▸ Finset.card_le_card hsub
  have hrho := s229sf_rho (j := a.card - 3) (m := a.card) (by omega)
  rw [hcF, hcT, hcV, hcR, s229sf_f_eq]
  obtain ⟨j, hj⟩ : ∃ j, a.card = j + 3 := ⟨a.card - 3, by omega⟩
  rw [hj, show j + 3 - 3 = j by omega] at hrho
  rw [hj, show j + 3 - 3 = j by omega, show j + 3 - 2 = j + 1 by omega]
  exact s229sf_arB (s229sf_h1_ge _) j hrho

/-- **Case `r' ≠ r`, `y' ≠ y`, `r' ≠ y`, `y' ≠ r`.** -/
lemma s229sf_caseC {r y r' y' : Fin n} (hr : r ∈ a) (hy : y ∈ a) (hr' : r' ∈ a)
    (hy' : y' ∈ a)
    (hry : r ≠ y) (hr'y' : r' ≠ y') (hr'r : r' ≠ r) (hy'y : y' ≠ y) (hr'y : r' ≠ y)
    (hy'r : y' ≠ r) :
    pr (1 / 2) (fun x => s229sa_Q0 (a \ {r, y}) r y x ∧ s229sa_Q0 (a \ {r', y'}) r' y' x) ≤
      64 * (1 / 4 : ℝ) ^ a.card * s229se_f a.card := by
  set F : Finset (Fin n × Fin n) :=
    {(r, r), (y, y), (y, r), (y, y'), (y, r'), (r', r')} ∪ ({y'} : Finset _) ×ˢ a
  set T : Finset (Fin n × Fin n) := {(r, y), (r', y')}
  set V := a \ {r, y, r', y'}
  have himp : ∀ x, s229sa_Q0 (a \ {r, y}) r y x ∧ s229sa_Q0 (a \ {r', y'}) r' y' x →
      ((∀ i ∈ F, x i = false) ∧ (∀ i ∈ T, x i = true)) ∧
        ∀ v ∈ V, s229sf_H a {r, r'} y v x := by
    rintro x ⟨h, h'⟩
    refine ⟨⟨fun i hi => ?_, fun i hi => ?_⟩, fun v hv => ?_⟩
    · simp only [F, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_product] at hi
      rcases hi with (rfl | rfl | rfl | rfl | rfl | rfl) | ⟨h1, h2⟩
      · exact s229sf_rr h
      · exact s229sf_ymiss h _ hy
      · exact s229sf_ymiss h _ hr
      · exact s229sf_ymiss h _ hy'
      · exact s229sf_ymiss h _ hr'
      · exact s229sf_rr h'
      · obtain ⟨u, w⟩ := i
        simp only at h1 h2
        rw [h1]; exact s229sf_ymiss h' _ h2
    · simp only [T, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact s229sf_ry h
      · exact s229sf_ry h'
    · simp only [V, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      obtain ⟨hva, hvr, hvy, hvr', hvy'⟩ := hv
      exact s229sf_H2_of hr hy hr' hy' h h' hva hvr hvy hvr' hvy'
  refine (pr_mono (by norm_num) (by norm_num) himp).trans ?_
  have := hry.symm; have := hr'r.symm; have := hr'y.symm; have := hr'y'.symm
  have := hy'r.symm; have := hy'y.symm
  have hFT : Disjoint F T := by
    rw [Finset.disjoint_left]
    rintro ⟨u, w⟩ h1 h2
    simp only [F, T, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_product, Prod.mk.injEq] at h1 h2
    rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
  have hP : ∀ v ∈ V, v ∉ ({r, y, r', y'} : Finset (Fin n)) := fun v hv =>
    (Finset.mem_sdiff.1 hv).2
  have hdis : ∀ i ∈ F ∪ T, ∀ v ∈ V, i ∉ s229sf_K a {r, r'} y v := by
    intro i hi
    refine s229sf_notK hP ?_ ?_
    · obtain ⟨u, w⟩ := i
      simp only [F, T, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_product, Prod.mk.injEq] at hi ⊢
      rcases hi with ((h | h | h | h | h | h) | ⟨h, -⟩) | (h | h) <;> simp [h]
    · obtain ⟨u, w⟩ := i
      simp only [F, T, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_product, Prod.mk.injEq] at hi ⊢
      rcases hi with ((h | h | h | h | h | h) | ⟨h, -⟩) | (h | h)
      all_goals first
        | (left; obtain ⟨rfl, rfl⟩ := h; simp)
        | (right; rw [h]; exact ⟨by simp [hy'r, hr'y'.symm], hy'y⟩)
  have hyR : y ∉ ({r, r'} : Finset (Fin n)) := by simp [hry.symm, hr'y.symm]
  rw [s229sf_pr_prod hyR (fun v hv h => hP v hv (by
    simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢; tauto))
    (fun h => hP y h (by simp)) hFT hdis]
  have h4 : ({r, y, r', y'} : Finset (Fin n)).card = 4 :=
    s229sf_card4 hry hr'r.symm hy'r.symm hr'y.symm hy'y.symm hr'y'
  have hcF : F.card = 6 + a.card := by
    rw [Finset.card_union_of_disjoint, Finset.card_product, Finset.card_singleton, one_mul]
    · congr 1
      rw [Finset.card_insert_of_notMem (by simp [*]), Finset.card_insert_of_notMem (by simp [*]),
        Finset.card_insert_of_notMem (by simp [*]), Finset.card_insert_of_notMem (by simp [*]),
        Finset.card_pair (by simp [*])]
    · rw [Finset.disjoint_left]
      rintro ⟨u, w⟩ h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_product,
        Prod.mk.injEq] at h1 h2
      rcases h1 with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
        ⟨rfl, -⟩ <;> simp_all
  have hcT : T.card = 2 := Finset.card_pair (by simp [hr'r.symm])
  have hcR : ({r, r'} : Finset (Fin n)).card = 2 := Finset.card_pair hr'r.symm
  have hsub : ({r, y, r', y'} : Finset (Fin n)) ⊆ a := by
    intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> assumption
  have hcV : V.card = a.card - 4 := by rw [s229sf_cardV hsub, h4]
  have hm : 4 ≤ a.card := h4 ▸ Finset.card_le_card hsub
  have hrho := s229sf_rho (j := a.card - 4) (m := a.card) (by omega)
  rw [hcF, hcT, hcV, hcR, s229sf_f_eq]
  obtain ⟨j, hj⟩ : ∃ j, a.card = j + 4 := ⟨a.card - 4, by omega⟩
  rw [hj, show j + 4 - 4 = j by omega] at hrho
  rw [hj, show j + 4 - 4 = j by omega, show j + 4 - 2 = j + 2 by omega]
  exact s229sf_arC (s229sf_h1_ge _) j hrho

/-- **The cases `r' = y` or `y' = r`** have probability `0`. -/
lemma s229sf_zero {r y r' y' : Fin n} (hy : y ∈ a) (hy' : y' ∈ a) (h : r' = y ∨ y' = r) :
    pr (1 / 2) (fun x => s229sa_Q0 (a \ {r, y}) r y x ∧ s229sa_Q0 (a \ {r', y'}) r' y' x) =
      0 := by
  have hF : ∀ x, ¬ (s229sa_Q0 (a \ {r, y}) r y x ∧ s229sa_Q0 (a \ {r', y'}) r' y' x) := by
    rintro x ⟨h1, h2⟩
    rcases h with rfl | rfl
    · have := s229sf_ry h2
      rw [s229sf_ymiss h1 _ hy'] at this
      exact Bool.false_ne_true this
    · have := s229sf_ry h1
      rw [s229sf_ymiss h2 _ hy] at this
      exact Bool.false_ne_true this
  unfold pr
  exact Finset.sum_eq_zero fun x _ => ite_eq_right (hF x)

end cases

/-- **Case (i) on one set** (`s229se_Case1Set` of `S229SECase1.lean`). -/
theorem s229se_case1Set : s229se_Case1Set := by
  intro n a r y r' y' hr hy hry hr' hy' hr'y' hne
  unfold s229se_c1w
  by_cases h1 : r' = r
  · subst h1
    rw [ite_eq_left (Or.inl rfl)]
    have hy'y : y' ≠ y := fun h => hne (by rw [h])
    have := s229sf_caseA hr' hy hy' hry hr'y'.symm hy'y
    linarith
  by_cases h2 : y' = y
  · subst h2
    rw [ite_eq_left (Or.inr rfl)]
    have := s229sf_caseB hr hy' hr' hry h1 hr'y'
    linarith
  rw [ite_eq_right (by tauto)]
  by_cases h3 : r' = y ∨ y' = r
  · rw [s229sf_zero hy hy' h3]
    exact mul_nonneg (by positivity) (s229se_f_nonneg _)
  · push Not at h3
    have := s229sf_caseC hr hy hr' hy' hry hr'y' h1 h2 h3.1 h3.2
    linarith

end Modal.S229S
