import Maths.Statements.S006
import Maths.Random.S013Sum

/-!
# S13 (monograph Theorem 4.10, `thm:frame-20`): frame 20 is absent, with the book's bound

Monograph, chapter 4, section on cycle frames; statement file `013-frame-20-absent.md`. Frame 20
(`frame20 = s017codeFrame 3 20`) has the central point `x` (`none`) and `y₁, y₂, y₃`
(`some 0, some 1, some 2`); among the `y`'s the only arrows are `y₁ → y₃` and the loop at `y₂`.

**Theorem 13.** For every `0 < p < 1`, `q = 1 - p`, `L = log_{1/q} n`, and all sufficiently large
`n`, the expected number of frame-20-partitions of `𝒢_n` is at most

  `(3/2) L (2n)^{(3/2)L+1} e^{-p n^{1/4}} + 2^{1+(3/2)L} n^{1-(3/16)L}`,

which tends to `0` faster than any power of `n`. So frame 20 is absent.

## Statements

* `S013_bound`: the bound for every `n ≥ 2^16` with `(3/2)L + 1 ≤ n/2` (the book's two conditions
  "for `n` large enough"); `S013`: the bound for all sufficiently large `n`.
* `S013_fast`: `n^j E X_n → 0` for every `j` ("faster than any power of `n`").
* `S013_absent`, `S013_chi` (`χ_20 ∈ ML^as \ ML^r`).
* `S013_absent_via_S017`: frame 20 is one of the eighteen frames of S20, so S17 (the sparse-frame
  theorem, which supersedes S13 in the monograph) gives the absence too.

## Proof (the book's)

Step 1 (`s013_phi_le`): keep nine factors of `Φ`: `Φ ≤ q^{k₁²+k₃²+k₁k₃} (q^{2s})^{k₂} Y^a` with
`s = k₁ + k₃`, `Y = (1 - q^{k₁})(1 - q^{k₃})`, and `k₁² + k₃² + k₁k₃ ≥ (3/4)s²`. Step 2: the sum
over the cluster `P₂ ⊆ N` (`N` the complement of `P₁ ∪ P₃`) by the binomial theorem and the mean
value theorem, `(X+Y)^N - Y^N ≤ N X (X+Y)^{N-1}`, and `X + Y ≤ 1 - 2q^{s/2}(1 - q^{s/2})` by
AM-GM. Step 3: `P₁` is any subset of `S = P₁ ∪ P₃` (`2^s` choices). This gives
`E X_n ≤ ∑_{s=2}^{n-2} T_s` (`S013_count_le`), the book's (2); Steps 4 and 5 are
`s013_sum_le` (`Maths/Random/S013Sum.lean`). We sum over the maps `f` by `(S, P₁, P₂)` instead
of `(P₁, P₃, P₂)`, which is the same count.

## Not verified

The remark that frame 20 is an *axiom* frame (its only proper image is the one-point reflexive
frame) and the consequences for `ML^r` with the formulae of the frames that are not images; the
numerical table.
-/

namespace Modal

open Modal.Random Finset Filter Topology Real

/-- Frame 20: among `y₁, y₂, y₃` only `y₁ → y₃` and the loop at `y₂`. -/
def frame20 : Option (Fin 3) → Option (Fin 3) → Prop := s017codeFrame 3 20

instance : DecidableRel frame20 := inferInstanceAs (DecidableRel (s017codeFrame 3 20))

lemma frame20_central : IsCentral frame20 none := s017codeFrame_central 3 20

/-- The arrows among the `y`'s, explicitly. -/
lemma frame20_arrows (i j : Fin 3) :
    frame20 (some i) (some j) ↔ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 1) := by
  fin_cases i <;> fin_cases j <;> decide

variable {p : ℝ} {n : ℕ}

/-- `k₁² + k₃² + k₁k₃ ≥ (3/4)(k₁ + k₃)²`, so `q^{k₁²+k₃²+k₁k₃} ≤ e^{-(3/4)λs²}`. -/
lemma s013_quad_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k₁ k₃ : ℕ) :
    q ^ (k₁ * k₁ + k₃ * k₃ + k₃ * k₁) ≤
      Real.exp (-(Real.log (1 / q) * (3 / 4) * ((k₁ + k₃ : ℕ) : ℝ) ^ 2)) := by
  rw [s006_pow_eq hq0]
  apply Real.exp_le_exp.2
  have := s006_lam_pos hq0 hq1
  push_cast
  nlinarith [sq_nonneg ((k₁ : ℝ) - k₃)]

/-- **Step 1**: `Φ ≤ q^{k₁²+k₃²+k₁k₃} (q^{2s})^{k₂} ((1-q^{k₁})(1-q^{k₃}))^a`. -/
lemma s013_phi_le (hp : 0 ≤ p) (hp1 : p ≤ 1) (f : Fin n → Option (Fin 3)) :
    ∏ c, ∏ t, s006fac p frame20 f c t ≤
      (1 - p) ^ (s006cnt f (some 0) * s006cnt f (some 0) + s006cnt f (some 2) * s006cnt f (some 2)
        + s006cnt f (some 2) * s006cnt f (some 0)) *
      ((1 - p) ^ (2 * (s006cnt f (some 0) + s006cnt f (some 2)))) ^ s006cnt f (some 1) *
      ((1 - (1 - p) ^ s006cnt f (some 0)) * (1 - (1 - p) ^ s006cnt f (some 2))) ^
        s006cnt f none := by
  refine (s006_phi_le hp hp1 frame20 f
    {(some 0, some 0), (some 2, some 2), (some 2, some 0), (some 1, some 0), (some 1, some 2),
      (some 0, some 1), (some 2, some 1), (none, some 0), (none, some 2)}).trans (le_of_eq ?_)
  repeat rw [prod_insert (by decide)]
  rw [prod_singleton]
  have e1 : frame20 (some 0) (some 0) ↔ False := by decide
  have e2 : frame20 (some 2) (some 2) ↔ False := by decide
  have e3 : frame20 (some 2) (some 0) ↔ False := by decide
  have e4 : frame20 (some 1) (some 0) ↔ False := by decide
  have e5 : frame20 (some 1) (some 2) ↔ False := by decide
  have e6 : frame20 (some 0) (some 1) ↔ False := by decide
  have e7 : frame20 (some 2) (some 1) ↔ False := by decide
  have e8 : frame20 none (some 0) := rfl
  have e9 : frame20 none (some 2) := rfl
  simp only [s006fac, e1, e2, e3, e4, e5, e6, e7, e8, e9, ite_true, ite_false]
  simp only [← pow_mul, mul_pow, ← pow_add]
  ring_nf

/-- The mean value theorem for `z ↦ z^N`: `a^N - b^N ≤ N (a - b) a^{N-1}` for `0 ≤ b ≤ a`. -/
lemma s013_pow_sub_le {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) (N : ℕ) :
    a ^ N - b ^ N ≤ N * (a - b) * a ^ (N - 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have ha : 0 ≤ a := hb.trans hab
    have h1 : b ^ N ≤ a ^ N := pow_le_pow_left₀ hb hab N
    have h2 : a * (a ^ N - b ^ N) ≤ a * (N * (a - b) * a ^ (N - 1)) :=
      mul_le_mul_of_nonneg_left ih ha
    have h3 : a * a ^ (N - 1) * N = a ^ N * N := by
      rcases N with _ | N
      · simp
      · rw [Nat.add_sub_cancel, ← pow_succ']
    rw [Nat.add_sub_cancel]
    push_cast
    have : a ^ (N + 1) - b ^ (N + 1) = a * (a ^ N - b ^ N) + b ^ N * (a - b) := by ring
    rw [this]
    have h4 : b ^ N * (a - b) ≤ a ^ N * (a - b) := mul_le_mul_of_nonneg_right h1 (by linarith)
    nlinarith

/-- `X + Y ≤ 1 - 2w(1 - w)` with `X = q^{2s}`, `Y = (1-q^{k₁})(1-q^{k₃})`, `w = q^{s/2}`. -/
lemma s013_XY_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k₁ k₃ : ℕ) :
    q ^ (2 * (k₁ + k₃)) + (1 - q ^ k₁) * (1 - q ^ k₃) ≤
      1 - 2 * s013w q (k₁ + k₃) * (1 - s013w q (k₁ + k₃)) := by
  set a := √q ^ k₁
  set b := √q ^ k₃
  have hsq : √q ^ 2 = q := Real.sq_sqrt hq0.le
  have ha : q ^ k₁ = a ^ 2 := by rw [← pow_mul, mul_comm, pow_mul, hsq]
  have hb : q ^ k₃ = b ^ 2 := by rw [← pow_mul, mul_comm, pow_mul, hsq]
  have hw : s013w q (k₁ + k₃) = a * b := by unfold s013w; rw [pow_add]
  have hX : q ^ (2 * (k₁ + k₃)) = (a * b) ^ 4 := by
    rw [mul_comm 2, pow_mul, pow_add, ha, hb]; ring
  have hw0 : 0 ≤ a * b := by positivity
  have hw1 : a * b ≤ 1 := by
    have := s013_w_le_one (q := q) hq1 (k₁ + k₃); rwa [hw] at this
  rw [ha, hb, hX, hw]
  have hab : (a * b) ^ 4 ≤ (a * b) ^ 2 := pow_le_pow_of_le_one hw0 hw1 (by norm_num)
  nlinarith [sq_nonneg (a - b)]

/-- **Step 2**, the sum over the cluster of `y₂`. For `N = n - s ≥ 1`:
`∑_{∅ ≠ P₂ ⊆ N} X^{|P₂|} Y^{N-|P₂|} ≤ n q^{2s} e^{-2(n-s-1) w (1-w)}`. -/
lemma s013_inner_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k₁ k₃ : ℕ) (C : Finset (Fin n))
    (hC : C.card = n - (k₁ + k₃)) (hs : k₁ + k₃ + 2 ≤ n) :
    ∑ P ∈ C.powerset.filter (fun P => P.Nonempty),
        (q ^ (2 * (k₁ + k₃))) ^ P.card * ((1 - q ^ k₁) * (1 - q ^ k₃)) ^ (C.card - P.card) ≤
      n * q ^ (2 * (k₁ + k₃)) * Real.exp (-(2 * ((n : ℝ) - (k₁ + k₃ : ℕ) - 1) *
        s013w q (k₁ + k₃) * (1 - s013w q (k₁ + k₃)))) := by
  classical
  set X := q ^ (2 * (k₁ + k₃))
  set Y := (1 - q ^ k₁) * (1 - q ^ k₃)
  set w := s013w q (k₁ + k₃)
  have hX0 : 0 ≤ X := by positivity
  have hY0 : 0 ≤ Y := by
    have := pow_le_one₀ (n := k₁) hq0.le hq1.le
    have := pow_le_one₀ (n := k₃) hq0.le hq1.le
    exact mul_nonneg (by linarith) (by linarith)
  have hw0 := s013_w_nonneg (q := q) hq0 (k₁ + k₃)
  have hw1 := s013_w_le_one (q := q) hq1 (k₁ + k₃)
  -- the binomial theorem, minus the empty set
  have hbin : ∑ P ∈ C.powerset.filter (fun P => P.Nonempty), X ^ P.card * Y ^ (C.card - P.card) =
      (X + Y) ^ C.card - Y ^ C.card := by
    rw [← sum_pow_mul_eq_add_pow X Y C, ← sum_filter_add_sum_filter_not C.powerset
      (fun P => P.Nonempty)]
    have : C.powerset.filter (fun P => ¬ P.Nonempty) = {∅} := by
      ext P
      simp only [mem_filter, mem_powerset, not_nonempty_iff_eq_empty, mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ empty_subset _, h⟩⟩
    rw [this, sum_singleton, card_empty, pow_zero, one_mul, Nat.sub_zero]
    ring
  have hN : 2 ≤ C.card := by omega
  have hNr : ((C.card - 1 : ℕ) : ℝ) = (n : ℝ) - (k₁ + k₃ : ℕ) - 1 := by
    rw [Nat.cast_sub (by omega), hC, Nat.cast_sub (by omega)]; push_cast; ring
  have hXY := s013_XY_le hq0 hq1 k₁ k₃
  have hpow : (X + Y) ^ (C.card - 1) ≤
      Real.exp (-(2 * ((n : ℝ) - (k₁ + k₃ : ℕ) - 1) * w * (1 - w))) := by
    calc (X + Y) ^ (C.card - 1) ≤ (1 - 2 * w * (1 - w)) ^ (C.card - 1) :=
          pow_le_pow_left₀ (by positivity) hXY _
      _ ≤ Real.exp (-(2 * w * (1 - w))) ^ (C.card - 1) :=
          pow_le_pow_left₀ (by nlinarith) (Real.one_sub_le_exp_neg _) _
      _ = _ := by rw [← Real.exp_natCast_mul, hNr]; ring_nf
  rw [hbin]
  calc (X + Y) ^ C.card - Y ^ C.card ≤ C.card * (X + Y - Y) * (X + Y) ^ (C.card - 1) :=
        s013_pow_sub_le hY0 (by linarith) _
    _ = C.card * X * (X + Y) ^ (C.card - 1) := by ring
    _ ≤ n * X * Real.exp (-(2 * ((n : ℝ) - (k₁ + k₃ : ℕ) - 1) * w * (1 - w))) := by
        have hcard : (C.card : ℝ) ≤ n := by rw [hC]; exact_mod_cast Nat.sub_le _ _
        exact mul_le_mul (mul_le_mul_of_nonneg_right hcard hX0) hpow (by positivity)
          (by positivity)

/-- The cluster `S = P₁ ∪ P₃` of `y₁` and `y₃`. -/
def s013S (f : Fin n → Option (Fin 3)) : Finset (Fin n) :=
  univ.filter fun u => f u = some 0 ∨ f u = some 2

/-- The triple `(S, P₁, P₂)` of a map. -/
def s013trip (f : Fin n → Option (Fin 3)) : Σ _ : Finset (Fin n), Finset (Fin n) × Finset (Fin n) :=
  ⟨s013S f, (univ.filter fun u => f u = some 0, univ.filter fun u => f u = some 1)⟩

lemma s013trip_injective : Function.Injective (s013trip (n := n)) := by
  intro f f' h
  simp only [s013trip, Sigma.mk.inj_iff, heq_iff_eq, Prod.mk.injEq] at h
  obtain ⟨hS, h0, h1⟩ := h
  funext u
  have e0 : f u = some 0 ↔ f' u = some 0 := by
    have := congrArg (fun A => u ∈ A) h0; simpa using this
  have e1 : f u = some 1 ↔ f' u = some 1 := by
    have := congrArg (fun A => u ∈ A) h1; simpa using this
  have eS : (f u = some 0 ∨ f u = some 2) ↔ (f' u = some 0 ∨ f' u = some 2) := by
    have := congrArg (fun A => u ∈ A) hS; simpa [s013S] using this
  have e2 : f u = some 2 ↔ f' u = some 2 := by
    have hne : (some 2 : Option (Fin 3)) ≠ some 0 := by decide
    constructor
    · intro h
      rcases eS.1 (Or.inr h) with h' | h'
      · exact absurd (e0.2 h') (by rw [h]; exact hne)
      · exact h'
    · intro h
      rcases eS.2 (Or.inr h) with h' | h'
      · exact absurd (e0.1 h') (by rw [h]; exact hne)
      · exact h'
  have key : ∀ x y : Option (Fin 3), (x = some 0 ↔ y = some 0) → (x = some 1 ↔ y = some 1) →
      (x = some 2 ↔ y = some 2) → x = y := by decide
  exact key _ _ e0 e1 e2

lemma s013S_card (f : Fin n → Option (Fin 3)) :
    (s013S f).card = s006cnt f (some 0) + s006cnt f (some 2) := by
  unfold s013S s006cnt
  rw [filter_or, card_union_of_disjoint]
  rw [disjoint_filter]
  intro u _ h h'
  rw [h] at h'
  exact absurd h' (by decide)

/-- The bound of Step 1 as a function of `(|S|, |P₁|, |P₂|)`. -/
noncomputable def s013W (q : ℝ) (n s k₁ k₂ : ℕ) : ℝ :=
  Real.exp (-(Real.log (1 / q) * (3 / 4) * (s : ℝ) ^ 2)) *
    ((q ^ (2 * s)) ^ k₂ * ((1 - q ^ k₁) * (1 - q ^ (s - k₁))) ^ (n - s - k₂))

lemma s013W_nonneg {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (s k₁ k₂ : ℕ) :
    0 ≤ s013W q n s k₁ k₂ := by
  have := pow_le_one₀ (n := k₁) hq0.le hq1.le
  have := pow_le_one₀ (n := s - k₁) hq0.le hq1.le
  have : 0 ≤ (1 - q ^ k₁) * (1 - q ^ (s - k₁)) := mul_nonneg (by linarith) (by linarith)
  unfold s013W
  positivity

/-- Step 1 in terms of `(S, P₁, P₂)`. -/
lemma s013_step1 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (f : Fin n → Option (Fin 3)) :
    ∏ c, ∏ t, s006fac (1 - q) frame20 f c t ≤
      s013W q n (s013trip f).1.card (s013trip f).2.1.card (s013trip f).2.2.card := by
  have hsum := s006_sum_cnt f
  rw [Fintype.sum_option, Fin.sum_univ_three] at hsum
  have hcS := s013S_card f
  have hk3 : (s013S f).card - s006cnt f (some 0) = s006cnt f (some 2) := by omega
  have ha : s006cnt f none = n - (s013S f).card - s006cnt f (some 1) := by omega
  have h0 := s013_phi_le (p := 1 - q) (by linarith) (by linarith) f
  rw [sub_sub_cancel] at h0
  refine h0.trans ?_
  change _ ≤ s013W q n (s013S f).card (univ.filter fun u => f u = some 0).card
    (univ.filter fun u => f u = some 1).card
  change _ ≤ s013W q n (s013S f).card (s006cnt f (some 0)) (s006cnt f (some 1))
  unfold s013W
  rw [hk3, ← ha, hcS, mul_assoc]
  have h1 := s013_quad_le hq0 hq1 (s006cnt f (some 0)) (s006cnt f (some 2))
  have h2 : 0 ≤ (q ^ (2 * (s006cnt f (some 0) + s006cnt f (some 2)))) ^ s006cnt f (some 1) *
      ((1 - q ^ s006cnt f (some 0)) * (1 - q ^ s006cnt f (some 2))) ^ s006cnt f none := by
    have := pow_le_one₀ (n := s006cnt f (some 0)) hq0.le hq1.le
    have := pow_le_one₀ (n := s006cnt f (some 2)) hq0.le hq1.le
    have : 0 ≤ (1 - q ^ s006cnt f (some 0)) * (1 - q ^ s006cnt f (some 2)) :=
      mul_nonneg (by linarith) (by linarith)
    positivity
  exact mul_le_mul_of_nonneg_right h1 h2

/-- The sets `S` with `2 ≤ |S| ≤ n - 2`. -/
def s013Sset (n : ℕ) : Finset (Finset (Fin n)) :=
  (univ : Finset (Finset (Fin n))).filter (fun S => 2 ≤ S.card ∧ S.card ≤ n - 2)

/-- The admissible triples `(S, P₁, P₂)`: `P₁ ⊆ S`, `∅ ≠ P₂ ⊆ Sᶜ`. -/
def s013Trip (n : ℕ) : Finset (Σ _ : Finset (Fin n), Finset (Fin n) × Finset (Fin n)) :=
  (s013Sset n).sigma fun S => S.powerset ×ˢ (Sᶜ.powerset.filter fun P => P.Nonempty)

lemma s013_img :
    ((univ : Finset (Fin n → Option (Fin 3))).filter (fun f => Function.Surjective f)).image
      s013trip ⊆ s013Trip n := by
  intro x hx
  obtain ⟨f, hf, rfl⟩ := mem_image.1 hx
  have hs := (mem_filter.1 hf).2
  have hpos : ∀ t, 1 ≤ s006cnt f t := fun t => by
    obtain ⟨u, hu⟩ := hs t
    exact card_pos.2 ⟨u, by simp [hu]⟩
  have hsum := s006_sum_cnt f
  rw [Fintype.sum_option, Fin.sum_univ_three] at hsum
  have hcS := s013S_card f
  have := hpos none; have := hpos (some 0); have := hpos (some 1); have := hpos (some 2)
  simp only [s013Trip, s013Sset, s013trip, mem_sigma, mem_filter, mem_univ, true_and,
    mem_product, mem_powerset]
  refine ⟨⟨by omega, by omega⟩, ?_, ?_, ?_⟩
  · intro u hu
    simp only [s013S, mem_filter, mem_univ, true_and]
    simp only [mem_filter, mem_univ, true_and] at hu
    exact Or.inl hu
  · intro u hu
    simp only [s013S, mem_compl, mem_filter, mem_univ, true_and]
    simp only [mem_filter, mem_univ, true_and] at hu
    rw [hu]; decide
  · obtain ⟨u, hu⟩ := hs (some 1)
    exact ⟨u, by simp [hu]⟩

/-- Steps 2 and 3: the sum over the admissible triples. -/
lemma s013_trip_sum_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∑ x ∈ s013Trip n, s013W q n x.1.card x.2.1.card x.2.2.card ≤
      ∑ s ∈ Icc 2 (n - 2), s013T q n s := by
  classical
  rw [s013Trip, sum_sigma]
  calc ∑ S ∈ s013Sset n, ∑ x ∈ S.powerset ×ˢ (Sᶜ.powerset.filter fun P => P.Nonempty),
        s013W q n S.card x.1.card x.2.card
      ≤ ∑ S ∈ s013Sset n, ∑ _P1 ∈ S.powerset,
          Real.exp (-(Real.log (1 / q) * (3 / 4) * (S.card : ℝ) ^ 2)) *
          (n * q ^ (2 * S.card) * Real.exp (-(2 * ((n : ℝ) - S.card - 1) *
            s013w q S.card * (1 - s013w q S.card)))) := by
        refine sum_le_sum fun S hS => ?_
        rw [sum_product]
        refine sum_le_sum fun P1 hP1 => ?_
        have hSc := (mem_filter.1 hS).2
        have hP1S : P1.card ≤ S.card := card_le_card (mem_powerset.1 hP1)
        simp only [s013W]
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        have hC : Sᶜ.card = n - (P1.card + (S.card - P1.card)) := by
          rw [card_compl, Fintype.card_fin]; congr 1; omega
        have hk : P1.card + (S.card - P1.card) = S.card := by omega
        have := s013_inner_le hq0 hq1 P1.card (S.card - P1.card) Sᶜ hC (by omega)
        rw [hk] at this
        refine le_trans (le_of_eq (sum_congr rfl fun P2 _ => ?_)) this
        rw [card_compl, Fintype.card_fin, Nat.sub_sub]
    _ = ∑ S ∈ s013Sset n, (2 : ℝ) ^ S.card *
          (Real.exp (-(Real.log (1 / q) * (3 / 4) * (S.card : ℝ) ^ 2)) *
          (n * q ^ (2 * S.card) * Real.exp (-(2 * ((n : ℝ) - S.card - 1) *
            s013w q S.card * (1 - s013w q S.card))))) := by
        refine sum_congr rfl fun S _ => ?_
        rw [sum_const, card_powerset, nsmul_eq_mul]
        push_cast; ring
    _ = ∑ s ∈ Icc 2 (n - 2), s013T q n s := by
        rw [← sum_fiberwise_of_maps_to (g := Finset.card) (t := Icc 2 (n - 2)) (fun S hS => by
          simpa [s013Sset] using (mem_filter.1 hS).2)]
        refine sum_congr rfl fun s hs => ?_
        rw [sum_congr rfl fun S hS => by rw [(mem_filter.1 hS).2], sum_const, nsmul_eq_mul]
        have : (s013Sset n).filter (fun S => S.card = s) =
            powersetCard s (univ : Finset (Fin n)) := by
          ext S
          simp only [s013Sset, mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
          have := mem_Icc.1 hs
          constructor
          · exact fun h => h.2
          · intro h; exact ⟨⟨by omega, by omega⟩, h⟩
        rw [this, card_powersetCard, card_univ, Fintype.card_fin]
        unfold s013T
        ring

/-- **Steps 1 to 3**: `E X_n ≤ ∑_{s=2}^{n-2} T_s`, the book's (2). -/
theorem S013_count_le (hp0 : 0 < p) (hp1 : p < 1) :
    s006Count p frame20 n ≤ ∑ s ∈ Icc 2 (n - 2), s013T (1 - p) n s := by
  classical
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  rw [s006_count_eq, ← sum_filter]
  have hstep : ∀ f : Fin n → Option (Fin 3), ∏ c, ∏ t, s006fac p frame20 f c t ≤
      s013W (1 - p) n (s013trip f).1.card (s013trip f).2.1.card (s013trip f).2.2.card := by
    intro f
    have := s013_step1 hq0 hq1 f
    rwa [sub_sub_cancel] at this
  refine (sum_le_sum fun f _ => hstep f).trans ?_
  rw [← sum_image (f := fun x => s013W (1 - p) n x.1.card x.2.1.card x.2.2.card)
    (fun f _ f' _ h => s013trip_injective h)]
  refine le_trans ?_ (s013_trip_sum_le hq0 hq1)
  exact sum_le_sum_of_subset_of_nonneg s013_img fun x _ _ => s013W_nonneg hq0 hq1 _ _ _

/-- **S13** for every `n ≥ 2^16` with `(3/2)L + 1 ≤ n/2`: the book's bound. -/
theorem S013_bound (hp0 : 0 < p) (hp1 : p < 1) (hn : 2 ^ 16 ≤ n)
    (hcond : 3 / 2 * s002L (1 - p) n + 1 ≤ (n : ℝ) / 2) :
    s006Count p frame20 n ≤
      3 / 2 * s002L (1 - p) n * (2 * (n : ℝ)) ^ (3 / 2 * s002L (1 - p) n + 1) *
          Real.exp (-(p * (n : ℝ) ^ (1 / 4 : ℝ))) +
        (2 : ℝ) ^ (1 + 3 / 2 * s002L (1 - p) n) * (n : ℝ) ^ (1 - 3 / 16 * s002L (1 - p) n) := by
  have h := (S013_count_le hp0 hp1).trans (s013_sum_le (by linarith) (by linarith) hn hcond)
  unfold s013Bound at h
  rwa [sub_sub_cancel] at h

/-- The two conditions hold for all large `n`. -/
lemma s013_eventually_cond (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ᶠ n : ℕ in atTop, 2 ^ 16 ≤ n ∧ 3 / 2 * s002L (1 - p) n + 1 ≤ (n : ℝ) / 2 := by
  filter_upwards [eventually_ge_atTop (2 ^ 16),
    s006_eventually_8L (q := 1 - p) (by linarith) (by linarith)] with n hn h8
  refine ⟨hn, ?_⟩
  have hnr : (2 : ℝ) ^ 16 ≤ n := by exact_mod_cast hn
  have hsq : √(n : ℝ) ≤ n / 4 := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  linarith

/-- **S13** (monograph Theorem 4.10): for all sufficiently large `n`, the book's bound. -/
theorem S013 (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ᶠ n : ℕ in atTop, s006Count p frame20 n ≤
      3 / 2 * s002L (1 - p) n * (2 * (n : ℝ)) ^ (3 / 2 * s002L (1 - p) n + 1) *
          Real.exp (-(p * (n : ℝ) ^ (1 / 4 : ℝ))) +
        (2 : ℝ) ^ (1 + 3 / 2 * s002L (1 - p) n) * (n : ℝ) ^ (1 - 3 / 16 * s002L (1 - p) n) := by
  filter_upwards [s013_eventually_cond hp0 hp1] with n h
  exact S013_bound hp0 hp1 h.1 h.2

/-- "Faster than any power of `n`": `n^j E X_n → 0` for every `j`. -/
theorem S013_fast (hp0 : 0 < p) (hp1 : p < 1) (j : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ j * s006Count p frame20 n) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (s013_bound_tendsto (q := 1 - p) (by linarith) (by linarith) j)
    (Eventually.of_forall fun n => mul_nonneg (by positivity)
      (sum_nonneg fun _ _ => prob_nonneg hp0.le hp1.le _)) ?_
  filter_upwards [s013_eventually_cond hp0 hp1] with n h
  exact mul_le_mul_of_nonneg_left ((S013_count_le hp0 hp1).trans
    (s013_sum_le (by linarith) (by linarith) h.1 h.2)) (by positivity)

/-- Frame 20 is absent. -/
theorem S013_absent (hp0 : 0 < p) (hp1 : p < 1) : Absent p frame20 := by
  have h := S013_fast hp0 hp1 0
  simp only [pow_zero, one_mul] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => prob_nonneg hp0.le hp1.le _) fun _ => s006_prob_mapsOnto_le hp0.le hp1.le _

/-- `χ_20 ∈ ML^as \ ML^r`. -/
theorem S013_chi (hp0 : 0 < p) (hp1 : p < 1) :
    chi frame20 ∈ MLas p (Option (Fin 3)) ∧ chi frame20 ∉ MLr (Option (Fin 3)) :=
  ⟨(chi_mem_MLas_iff_absent hp0 hp1.le frame20).2 (S013_absent hp0 hp1),
    (chi_notMem_MLr_iff frame20).2 ⟨none, frame20_central⟩⟩

/-- The absence of frame 20 also follows from S17 (it is one of the eighteen frames of S20). -/
theorem S013_absent_via_S017 (hp0 : 0 < p) (hp1 : p < 1) : Absent p frame20 :=
  (S020 hp0 hp1 20 (by simp [s020codes])).1

end Modal
