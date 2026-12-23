import Maths.Random.S113Comb

/-!
# S113, part 2: the second-moment bound of Lemma 113, before any asymptotics

Abstract setting: the rows are `S ⊕ B` (the points of `M`, then those of `Q`), the columns `D`;
the coordinates `(S ⊕ B) × D` are independent with probability `p` (`pr`). Write `q = 1 - p`,
`θ = q^ρ`. A set `R ⊆ D` is *good* (`s113Good τ R`) if every row of `S` has an arrow into `R`
and exactly `τ` rows of `B` have none (`s113Miss`). `X` counts the good `ρ`-sets.

* `s113_pr_good`: `Pr(R good) = C(N,τ) (1-θ)^{|S|} θ^τ (1-θ)^{N-τ}` for `|R| = ρ`, `N = |B|`.
* `s113_pr_pair_le`: for `|R| = |R'| = ρ` and `u = q^{|R' \ R|}`:
  `Pr(R, R' good) ≤ Pr(R good)² (1-θ)^{-2τ} e^{(|S|+N) θ u/(1-θ)²} e^{(u/θ) τ²/N}`.
* `s113_bound`: with a cut-off `H` (`|R' \ R| < H`: near, else far),
  `Pr(X = 0) ≤ Near/E[X] + (1-θ)^{-2τ} e^{n θ q^H/(1-θ)²} e^{q^H τ²/(θ N)} - 1`,
  `Near = H (d+1)^H · H (ρ+1)^H`, `E[X] = C(d,ρ) Pr(R good)`.

The book divides the pairs at `i₀ = ⌊(1-β)L − 4 log_{1/q} L⌋` common points; here at
`|R' \ R| = H`, which is the same with `H = ρ − i₀`. For the far pairs the book computes the
probability `J` that both sets miss exactly `τ` rows of `Q` as a sum over `j` (rows missing both);
here the same terms are bounded row by row against `Pr(R good)²` and the sum over the pairs of
missing sets `T, T'` is bounded by `s113_sum_pow_inter_le`.
-/

namespace Modal.Random

open Finset

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ}

/-- Disjoint events: the probability of their union is the sum. -/
lemma s113_pr_exists_disj {κ : Type*} (F : Finset κ) (E : κ → (ι → Bool) → Prop)
    (hd : ∀ T ∈ F, ∀ T' ∈ F, ∀ x, E T x → E T' x → T = T') :
    pr p (fun x => ∃ T ∈ F, E T x) = ∑ T ∈ F, pr p (E T) := by
  classical
  unfold pr
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : ∃ T ∈ F, E T x
  · obtain ⟨T, hT, hE⟩ := h
    rw [if_pos ⟨T, hT, hE⟩, sum_eq_single_of_mem T hT]
    · rw [if_pos hE]
    · intro T' hT' hne
      rw [if_neg]
      intro hE'
      exact hne (hd T' hT' T hT x hE' hE)
  · rw [if_neg h]
    refine (sum_eq_zero fun T hT => ?_).symm
    rw [if_neg]
    exact fun hE => h ⟨T, hT, hE⟩

end General

variable {S B D : Type*} [Fintype S] [DecidableEq S] [Fintype B] [DecidableEq B] [Fintype D]
  [DecidableEq D] {p : ℝ}

/-- The rows of `B` (points of `Q`) that send no arrow into `R`. -/
def s113Miss (R : Finset D) (x : (S ⊕ B) × D → Bool) : Finset B :=
  univ.filter fun b => ∀ d ∈ R, x (Sum.inr b, d) = false

/-- `R` is good: every row of `S` has an arrow into `R`, exactly `τ` rows of `B` have none. -/
def s113Good (τ : ℕ) (R : Finset D) (x : (S ⊕ B) × D → Bool) : Prop :=
  (∀ s : S, ∃ d ∈ R, x (Sum.inl s, d) = true) ∧ (s113Miss R x).card = τ

open Classical in
/-- The number `X` of good `ρ`-sets. -/
noncomputable def s113X (ρ τ : ℕ) (x : (S ⊕ B) × D → Bool) : ℝ :=
  ∑ R ∈ (univ : Finset D).powersetCard ρ, if s113Good τ R x then 1 else 0

/-- The event of one row, for a prescribed set `T` of missing rows of `B`. -/
def s113Row (R : Finset D) (T : Finset B) :
    S ⊕ B → ((S ⊕ B) × D → Bool) → Prop
  | Sum.inl s, x => ∃ d ∈ R, x (Sum.inl s, d) = true
  | Sum.inr b, x => (b ∈ T ↔ ∀ d ∈ R, x (Sum.inr b, d) = false)

lemma s113_row_dep (R : Finset D) (T : Finset B) (r : S ⊕ B) :
    DependsOn (s113Row R T r) {i | i.1 = r} := by
  intro x y h
  have hxy : ∀ d, x (r, d) = y (r, d) := fun d => h (r, d) rfl
  cases r with
  | inl s => simp only [s113Row]; simp only [hxy]
  | inr b => simp only [s113Row]; simp only [hxy]

lemma s113_rows_iff (R : Finset D) (T : Finset B) (x : (S ⊕ B) × D → Bool) :
    (∀ r, s113Row R T r x) ↔
      (∀ s : S, ∃ d ∈ R, x (Sum.inl s, d) = true) ∧ s113Miss R x = T := by
  constructor
  · intro h
    refine ⟨fun s => h (Sum.inl s), ?_⟩
    ext b
    have := h (Sum.inr b)
    simp only [s113Row] at this
    simp only [s113Miss, mem_filter, mem_univ, true_and]
    exact this.symm
  · rintro ⟨h1, h2⟩ r
    cases r with
    | inl s => exact h1 s
    | inr b =>
      simp only [s113Row]
      rw [← h2]
      simp [s113Miss]

lemma s113_good_iff (τ : ℕ) (R : Finset D) (x : (S ⊕ B) × D → Bool) :
    s113Good τ R x ↔ ∃ T ∈ (univ : Finset B).powersetCard τ, ∀ r, s113Row R T r x := by
  simp only [s113_rows_iff, s113Good, mem_powersetCard, subset_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨_, h2, h1, rfl⟩
  · rintro ⟨T, hT, h1, rfl⟩; exact ⟨h1, hT⟩

/-! ## One row -/

lemma s113_pr_miss (r : S ⊕ B) (R : Finset D) :
    pr p (fun x : (S ⊕ B) × D → Bool => ∀ d ∈ R, x (r, d) = false) = (1 - p) ^ R.card := by
  have h1 := pr_add_not (p := p) (fun x : (S ⊕ B) × D → Bool => ∃ d ∈ R, x (r, d) = true)
  rw [pr_row_some] at h1
  have h2 : pr p (fun x : (S ⊕ B) × D → Bool => ¬ ∃ d ∈ R, x (r, d) = true) =
      pr p (fun x : (S ⊕ B) × D → Bool => ∀ d ∈ R, x (r, d) = false) :=
    pr_congr fun x => by simp
  rw [h2] at h1
  linarith

lemma s113_pr_row (R : Finset D) (T : Finset B) (r : S ⊕ B) :
    pr p (s113Row R T r) = match r with
      | Sum.inl _ => 1 - (1 - p) ^ R.card
      | Sum.inr b => if b ∈ T then (1 - p) ^ R.card else 1 - (1 - p) ^ R.card := by
  cases r with
  | inl s => exact pr_row_some (Sum.inl s) R
  | inr b =>
    simp only
    split_ifs with hb
    · rw [← s113_pr_miss (Sum.inr b : S ⊕ B) R]
      exact pr_congr fun x => by simp [s113Row, hb]
    · rw [← pr_row_some (Sum.inr b : S ⊕ B) R]
      exact pr_congr fun x => by simp [s113Row, hb]

/-- `∏_b (θ if b ∈ T else 1-θ) = θ^{|T|} (1-θ)^{N-|T|}`. -/
lemma s113_prod_ite (T : Finset B) (a c : ℝ) :
    ∏ b : B, (if b ∈ T then a else c) = a ^ T.card * c ^ (Fintype.card B - T.card) := by
  rw [prod_ite, prod_const, prod_const, filter_mem_eq_inter, univ_inter]
  congr 2
  rw [filter_not, filter_mem_eq_inter, univ_inter, card_sdiff_of_subset (subset_univ _),
    card_univ]

/-- **The probability that `R` is good.** -/
theorem s113_pr_good (τ : ℕ) (R : Finset D) :
    pr p (s113Good (S := S) (B := B) τ R) =
      ((Fintype.card B).choose τ : ℝ) * (1 - (1 - p) ^ R.card) ^ Fintype.card S *
        ((1 - p) ^ R.card) ^ τ * (1 - (1 - p) ^ R.card) ^ (Fintype.card B - τ) := by
  rw [pr_congr (s113_good_iff τ R), s113_pr_exists_disj]
  · have hT : ∀ T ∈ (univ : Finset B).powersetCard τ,
        pr p (fun x => ∀ r, s113Row (S := S) R T r x) =
          (1 - (1 - p) ^ R.card) ^ Fintype.card S *
            (((1 - p) ^ R.card) ^ τ * (1 - (1 - p) ^ R.card) ^ (Fintype.card B - τ)) := by
      intro T hT
      rw [pr_forall_rows _ fun r => s113_row_dep R T r, Fintype.prod_sum_type]
      simp only [s113_pr_row, prod_const, card_univ]
      rw [s113_prod_ite, (mem_powersetCard.1 hT).2]
    rw [sum_congr rfl hT, sum_const, card_powersetCard, card_univ, nsmul_eq_mul]
    ring
  · intro T _ T' _ x h h'
    rw [s113_rows_iff] at h h'
    exact h.2.symm.trans h'.2

/-! ## Two sets -/

/-- One row, two sets: the bound against the product of the single probabilities. -/
lemma s113_pr_row_pair_le (hp : 0 < p) (hp1 : p < 1) {ρ : ℕ} (R R' : Finset D)
    (hR : R.card = ρ) (hR' : R'.card = ρ) (T T' : Finset B) (r : S ⊕ B)
    (hθ : (1 - p) ^ ρ ≤ 1 / 2) :
    pr p (fun x => s113Row R T r x ∧ s113Row R' T' r x) ≤
      match r with
      | Sum.inl _ => (1 - (1 - p) ^ ρ) ^ 2 *
          Real.exp ((1 - p) ^ ρ * (1 - p) ^ (R' \ R).card / (1 - (1 - p) ^ ρ) ^ 2)
      | Sum.inr b =>
          (if b ∈ T then (1 - p) ^ ρ else 1 - (1 - p) ^ ρ) *
          (if b ∈ T' then (1 - p) ^ ρ else 1 - (1 - p) ^ ρ) *
          (if b ∈ T ∩ T' then (1 - p) ^ (R' \ R).card / (1 - p) ^ ρ else 1) *
          (if b ∈ T then (1 - (1 - p) ^ ρ)⁻¹ else 1) *
          (if b ∈ T' then (1 - (1 - p) ^ ρ)⁻¹ else 1) *
          Real.exp ((1 - p) ^ ρ * (1 - p) ^ (R' \ R).card / (1 - (1 - p) ^ ρ) ^ 2) := by
  set t := (1 - p) ^ ρ with ht
  set u := (1 - p) ^ (R' \ R).card with hu
  have hq0 : 0 < 1 - p := by linarith
  have ht0 : 0 < t := by positivity
  have h1t : 0 < 1 - t := by linarith
  have hu0 : 0 ≤ u := by positivity
  have hE : 1 ≤ Real.exp (t * u / (1 - t) ^ 2) := Real.one_le_exp (by positivity)
  have hunion : (1 - p) ^ (R ∪ R').card = t * u := by
    rw [card_union_eq, pow_add, hR]
  have hboth : 1 - 2 * t + t * u ≤ (1 - t) ^ 2 * Real.exp (t * u / (1 - t) ^ 2) := by
    have := pair_term_le (t := t) (u := u) (n := 1) 1 ht0.le hθ hu0 (by norm_num)
    simpa using this
  have hrowboth : ∀ r : S ⊕ B, pr p (fun x : (S ⊕ B) × D → Bool =>
      (∃ d ∈ R, x (r, d) = true) ∧ ∃ d ∈ R', x (r, d) = true) = 1 - 2 * t + t * u := by
    intro r
    rw [pr_row_both, hR, hR', hunion]; ring
  cases r with
  | inl s =>
    simp only
    rw [show (fun x => s113Row R T (Sum.inl s) x ∧ s113Row R' T' (Sum.inl s) x) =
      (fun x : (S ⊕ B) × D → Bool => (∃ d ∈ R, x (Sum.inl s, d) = true) ∧
        ∃ d ∈ R', x (Sum.inl s, d) = true) from rfl, hrowboth]
    exact hboth
  | inr b =>
    simp only
    have hmiss : ∀ Y : Finset D, pr p (fun x : (S ⊕ B) × D → Bool =>
        ∀ d ∈ Y, x (Sum.inr b, d) = false) = (1 - p) ^ Y.card :=
      fun Y => s113_pr_miss (Sum.inr b : S ⊕ B) Y
    by_cases hb : b ∈ T <;> by_cases hb' : b ∈ T'
    · -- miss both
      have e : pr p (fun x =>
          s113Row R T (Sum.inr b : S ⊕ B) x ∧ s113Row R' T' (Sum.inr b : S ⊕ B) x) = t * u := by
        rw [← hunion, ← hmiss]
        refine pr_congr fun x => ?_
        simp only [s113Row, hb, hb', true_iff, mem_union]
        constructor
        · rintro ⟨h1, h2⟩ d (hd | hd)
          · exact h1 d hd
          · exact h2 d hd
        · intro h; exact ⟨fun d hd => h d (Or.inl hd), fun d hd => h d (Or.inr hd)⟩
      rw [e]
      simp only [hb, hb', mem_inter, and_self, ↓reduceIte]
      have : t * t * (u / t) * (1 - t)⁻¹ * (1 - t)⁻¹ = t * u * ((1 - t)⁻¹) ^ 2 := by
        field_simp
      rw [this]
      have h2 : 1 ≤ ((1 - t)⁻¹) ^ 2 := one_le_pow₀ (one_le_inv₀ h1t |>.2 (by linarith))
      have : t * u ≤ t * u * ((1 - t)⁻¹) ^ 2 := le_mul_of_one_le_right (by positivity) h2
      nlinarith [mul_nonneg (mul_nonneg ht0.le hu0) (pow_nonneg (inv_nonneg.2 h1t.le) 2)]
    · -- miss `R`, hit `R'`
      have e : pr p (fun x =>
          s113Row R T (Sum.inr b : S ⊕ B) x ∧ s113Row R' T' (Sum.inr b : S ⊕ B) x) ≤ t := by
        refine (pr_mono hp.le hp1.le (B := fun x : (S ⊕ B) × D → Bool =>
          ∀ d ∈ R, x (Sum.inr b, d) = false) fun x hx => ?_).trans (by rw [hmiss, hR])
        simp only [s113Row, hb, true_iff] at hx; exact hx.1
      simp only [hb, hb', mem_inter, and_false, ↓reduceIte, mul_one]
      have : t * (1 - t) * (1 - t)⁻¹ = t := by field_simp
      rw [this]
      nlinarith
    · have e : pr p (fun x => s113Row R T (Sum.inr b : S ⊕ B) x ∧
          s113Row R' T' (Sum.inr b : S ⊕ B) x) ≤ t := by
        refine (pr_mono hp.le hp1.le (B := fun x : (S ⊕ B) × D → Bool =>
          ∀ d ∈ R', x (Sum.inr b, d) = false) fun x hx => ?_).trans (by rw [hmiss, hR'])
        simp only [s113Row, hb', true_iff] at hx; exact hx.2
      simp only [hb, hb', mem_inter, false_and, ↓reduceIte, mul_one, one_mul]
      have : (1 - t) * t * (1 - t)⁻¹ = t := by field_simp
      rw [this]
      nlinarith
    · -- hit both
      have e : pr p (fun x =>
          s113Row R T (Sum.inr b : S ⊕ B) x ∧ s113Row R' T' (Sum.inr b : S ⊕ B) x) =
          1 - 2 * t + t * u := by
        rw [← hrowboth (Sum.inr b)]
        refine pr_congr fun x => ?_
        simp only [s113Row, hb, hb', false_iff, not_forall, Bool.not_eq_false, exists_prop]
      rw [e]
      simp only [hb, hb', mem_inter, and_false, ↓reduceIte, mul_one]
      nlinarith

end Modal.Random
