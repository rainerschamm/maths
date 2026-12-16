import Maths.Random.S220Prob
import Maths.Random.S220Sum
import Maths.Random.AlmostSure
import Maths.Statements.S217.Structure

/-!
# S220 (monograph chapter 13, `thm:first-moment-types`): a first-moment criterion for 3-types

At `p = 1/2`. Types with one variable as in `Maths/Random/S220Types.lean` (`t3 R V u` is the
3-type of `u`, `f3 τ` the formula `τ̂` with `Sat (f3 τ) u ↔ t3 u = τ`); the data of the criterion
(`DForced`, `IsWitness`, `kk = k` (the book's `j`), `nu = κ` (the book's `ν`), `beta = β_{hb}`,
`lam = λ` (the book's `ω`)) as in `Maths/Random/S220Crit.lean`, exactly as in the book's definition.

`pn τ n` is `p_n(τ)`: the probability that some point of `𝒢_n` has the type `τ` under some
valuation.

## Verified

* `S220a`: if `τ` is `D`-forced, `Q` a witness set and `β₁₁ > 0`, then `p_n(τ) → 0`.
* `S220b`: if `τ` is `D`-forced, `Q` a witness set and `λ > 2^Δ`, `Δ = k - κ`, then `p_n(τ) → 0`.
* `S220ab`, `MLas_of_pn`: in either case `¬τ̂ ∈ ML^as` at `p = 1/2`.
* `S220_bound`: the first-moment bound `p_n(τ) ≤ ∑_{s=1}^n C(n,s) s n^k 2^{-s²-κs}
  (1 - a(s))^{n-s-k}` with `a(s) = λ 2^{-s}(1 - 2^{-s}) + (β₁₁/2)(1 - 2^{-s})²`, a lower bound for
  `Pr(B_v)` in both cases `r ∈ D` and `r ∉ D`; it is at least the book's `λ 2^{-s}(1-2^{-s})`.
* `tauDagger_criterion`, `tauDagger_MLas`, `phiDagger_MLas`: S217's type `τ† = (1, {A^e, B, C'})`
  satisfies the hypotheses of (b) with `Q = {B, C'}`: `k = 3`, `κ = 5`, `λ = 7/16 > 1/4 = 2^{-2}`
  (by `decide +kernel`; with `Q = {B}` alone `λ = 3/8`, `tauDagger_one_witness`, as in the book's
  remark); so `¬τ̂† ∈ ML^as`, and S217's formula `φ†` (`Modal.S217.phiDagger`) is
  in `ML^as`, re-derived from this criterion.

## Not verified

* The rates `e^{-εn}` of (a) and `n^{-(log λ - Δ) + o(1)}` of (b): only the limit `0`.
* (c) and (d), the classification of the 65,761 normal forms (a computation) and its
  consequences.
* The normal form is not assumed (the proof does not use it), and the types are not restricted to
  those of points with a successor; this makes the statements more general.
-/

namespace Modal.S220

open Finset Filter Topology Modal.Random

/-- `p_n(τ)`: the probability that some point has the type `τ` under some valuation. -/
noncomputable def pn (τ : T3) (n : ℕ) : ℝ :=
  prob (1 / 2) (fun E : Config n => ∃ V : ℕ → Set (Fin n), ∃ w, t3 (rel E) V w = τ)

variable {τ : T3} {Q : Finset T2}

open Classical in
/-- The number of admissible choices of the special points for a given `D`: at most `s n^k`. -/
lemma card_valid_le {n : ℕ} (D : Finset (Fin n)) (hD : D.Nonempty) :
    (univ.filter fun pt : Sl Q → Fin n => Valid τ Q D pt).card ≤ D.card * n ^ kk τ Q := by
  classical
  set A : Finset (Fin n) := if rho1 τ = d1 then D else univ
  have hmap : ∀ pt ∈ univ.filter (fun pt : Sl Q → Fin n => Valid τ Q D pt),
      (pt none, fun σ : Q => pt (some σ)) ∈ A ×ˢ (univ : Finset (Q → Fin n)) := by
    intro pt hpt
    simp only [mem_filter, mem_univ, true_and] at hpt
    simp only [mem_product, mem_univ, and_true, A]
    split_ifs with h
    · by_contra hn
      have := (hpt.2.2 none).1 hn
      simp [outS, h] at this
    · exact mem_univ _
  have hinj : Set.InjOn (fun pt : Sl Q → Fin n => (pt none, fun σ : Q => pt (some σ)))
      ↑(univ.filter fun pt : Sl Q → Fin n => Valid τ Q D pt) := by
    intro pt _ pt' _ h
    simp only [Prod.mk.injEq] at h
    funext j
    rcases j with _ | σ
    · exact h.1
    · exact congrFun h.2 σ
  refine (card_le_card_of_injOn _ hmap hinj).trans ?_
  rw [card_product, card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
  have hs : 1 ≤ D.card := card_pos.2 hD
  by_cases h : rho1 τ = d1
  · simp [A, h, kk]
  · simp only [A, h, ↓reduceIte, card_univ, Fintype.card_fin, kk, add_comm 1, pow_succ]
    calc n * n ^ Q.card ≤ D.card * (n * n ^ Q.card) := Nat.le_mul_of_pos_left _ hs
      _ = _ := by ring

open Classical in
/-- **The first-moment bound** (the union bound over `D` and the special points). -/
theorem S220_bound (hD : DForced τ) (hQ : IsWitness τ Q) (n : ℕ) :
    pn τ n ≤ ∑ s ∈ Icc 1 n, s220Term (kk τ Q) (nu τ Q) (aS τ Q) n s := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set g : ℕ → ℝ := fun s => (1 / 2 : ℝ) ^ (s ^ 2 + nu τ Q * s) *
    (1 - aS τ Q s) ^ (n - s - kk τ Q)
  have hg0 : ∀ s, 0 ≤ g s := fun s => by
    have := aS_le_one (τ := τ) (Q := Q) s
    have : 0 ≤ 1 - aS τ Q s := by linarith
    positivity
  set T : Finset (Finset (Fin n) × (Sl Q → Fin n)) := univ.filter fun t => Valid τ Q t.1 t.2
  calc pn τ n
      ≤ prob (1 / 2) (fun E : Config n => ∃ t ∈ T, Fev τ Q t.1 t.2 (fun e => E e.1 e.2)) := by
        refine prob_mono hp hp1 fun E ⟨V, w, hw⟩ => ?_
        obtain ⟨D, pt, hV, -, hF⟩ := realises_Fev hD hQ E V w hw
        exact ⟨(D, pt), by simp [T, hV], hF⟩
    _ ≤ ∑ t ∈ T, prob (1 / 2) (fun E : Config n => Fev τ Q t.1 t.2 (fun e => E e.1 e.2)) :=
        prob_exists_le hp hp1 _ _
    _ ≤ ∑ t ∈ T, g t.1.card := by
        refine sum_le_sum fun t ht => ?_
        simp only [T, mem_filter, mem_univ, true_and] at ht
        rw [prob_eq_pr]
        exact pr_Fev_le ht
    _ = ∑ D ∈ univ.filter (fun D : Finset (Fin n) => D.Nonempty),
          ((univ.filter fun pt : Sl Q → Fin n => Valid τ Q D pt).card : ℝ) * g D.card := by
        rw [sum_filter, sum_filter, Fintype.sum_prod_type]
        refine sum_congr rfl fun D _ => ?_
        by_cases hD : D.Nonempty
        · simp only [hD, ↓reduceIte]
          rw [← sum_filter, sum_const, nsmul_eq_mul]
        · have : ∀ pt, ¬ Valid τ Q D pt := fun pt h => hD h.1
          simp [hD, this]
    _ ≤ ∑ D ∈ univ.filter (fun D : Finset (Fin n) => D.Nonempty),
          ((D.card * n ^ kk τ Q : ℕ) : ℝ) * g D.card := by
        refine sum_le_sum fun D hD => ?_
        simp only [mem_filter, mem_univ, true_and] at hD
        gcongr
        · exact hg0 _
        · exact_mod_cast card_valid_le D hD
    _ = ∑ s ∈ Icc 1 n, s220Term (kk τ Q) (nu τ Q) (aS τ Q) n s := by
        rw [← sum_fiberwise_of_maps_to (g := fun D : Finset (Fin n) => D.card)
          (t := Icc 1 n) (fun D hD => by
            simp only [mem_filter, mem_univ, true_and] at hD
            simp only [mem_Icc]
            exact ⟨card_pos.2 hD, by simpa using card_le_univ D⟩)]
        refine sum_congr rfl fun s hs => ?_
        have hs1 : 1 ≤ s := (mem_Icc.1 hs).1
        have hfib : (univ.filter (fun D : Finset (Fin n) => D.Nonempty)).filter
            (fun D => D.card = s) = powersetCard s univ := by
          ext D
          simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
          exact ⟨fun h => h.2, fun h => ⟨card_pos.1 (by omega), h⟩⟩
        rw [hfib]
        have hterm : ∀ D ∈ powersetCard s (univ : Finset (Fin n)),
            ((D.card * n ^ kk τ Q : ℕ) : ℝ) * g D.card =
              (s : ℝ) * (n : ℝ) ^ kk τ Q * g s := by
          intro D hD
          rw [(mem_powersetCard.1 hD).2]
          push_cast; ring
        rw [sum_congr rfl hterm, sum_const, card_powersetCard, card_univ, Fintype.card_fin,
          nsmul_eq_mul, s220Term]
        simp only [g]
        ring

/-! ## The bounds on `a(s)` -/

lemma aS_lt_one (s : ℕ) : aS τ Q s < 1 := by
  have hx1 : (1 / 2 : ℝ) ^ s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hx0 : (0 : ℝ) ≤ (1 / 2) ^ s := by positivity
  have h1 := (Rat.cast_nonneg (K := ℝ)).2 (lam_nonneg (τ := τ) (Q := Q))
  have h2 := (Rat.cast_nonneg (K := ℝ)).2 (beta_nonneg (τ := τ) (Q := Q) true true)
  have h1' : (lam τ Q : ℝ) ≤ 1 := by exact_mod_cast lam_le_one
  have h2' : (beta τ Q true true : ℝ) ≤ 1 := by exact_mod_cast beta_le_one true true
  unfold aS
  set x := (1 / 2 : ℝ) ^ s
  have e1 : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
  have e2 : (1 - x) ^ 2 ≤ 1 := by nlinarith
  have e3 : 0 ≤ x * (1 - x) := by nlinarith
  nlinarith

lemma half_pow_le {s : ℕ} (hs : 1 ≤ s) : (1 / 2 : ℝ) ^ s ≤ 1 / 2 := by
  calc (1 / 2 : ℝ) ^ s ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hs
    _ = 1 / 2 := by norm_num

/-- `2^Δ < λ` with `Δ = k - κ ∈ ℤ`, as `2^k < λ 2^κ`. -/
lemma zpow_lt_iff (k κ : ℕ) (l : ℝ) : (2 : ℝ) ^ ((k : ℤ) - κ) < l ↔ (2 : ℝ) ^ k < l * 2 ^ κ := by
  rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast, div_lt_iff₀ (by positivity)]

/-! ## The theorem -/

/-- **S220(b)** (limit only): if `λ > 2^Δ`, then `p_n(τ) → 0`. -/
theorem S220b (hD : DForced τ) (hQ : IsWitness τ Q)
    (hlam : (2 : ℝ) ^ ((kk τ Q : ℤ) - nu τ Q) < lam τ Q) :
    Tendsto (pn τ) atTop (𝓝 0) := by
  rw [zpow_lt_iff] at hlam
  set l : ℝ := (lam τ Q : ℝ)
  set q : ℝ := (2 : ℝ) ^ kk τ Q / 2 ^ nu τ Q
  have h2 : (0 : ℝ) < 2 ^ nu τ Q := by positivity
  have hql : q < l := by rw [div_lt_iff₀ h2]; exact hlam
  have hq0 : 0 < q := by positivity
  have hl0 : 0 < l := hq0.trans hql
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = (q + l) / 2 := ⟨_, rfl⟩
  have hc : 0 < c := by rw [hcdef]; positivity
  have hcl : c < l := by rw [hcdef]; linarith
  have hck : (2 : ℝ) ^ kk τ Q < c * 2 ^ nu τ Q := by
    have : q < c := by rw [hcdef]; linarith
    exact (div_lt_iff₀ h2).1 this
  obtain ⟨s₀, hs₀⟩ := exists_pow_lt_of_lt_one (show 0 < (l - c) / l by
    exact div_pos (by linarith) hl0) (show (1 / 2 : ℝ) < 1 by norm_num)
  have hb := (Rat.cast_nonneg (K := ℝ)).2 (beta_nonneg (τ := τ) (Q := Q) true true)
  have hge : ∀ s, s₀ ≤ s → c * (1 / 2) ^ s ≤ aS τ Q s := by
    intro s hs
    have hx : (1 / 2 : ℝ) ^ s ≤ (l - c) / l :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hs).trans hs₀.le
    rw [le_div_iff₀ hl0] at hx
    have hx0 : (0 : ℝ) ≤ (1 / 2) ^ s := by positivity
    unfold aS
    have : 0 ≤ (beta τ Q true true : ℝ) / 2 * (1 - (1 / 2 : ℝ) ^ s) ^ 2 := by positivity
    nlinarith
  have hpos : ∀ s, 1 ≤ s → 0 < aS τ Q s := by
    intro s hs
    have hx := half_pow_le hs
    have hx0 : (0 : ℝ) < (1 / 2) ^ s := by positivity
    unfold aS
    have : 0 ≤ (beta τ Q true true : ℝ) / 2 * (1 - (1 / 2 : ℝ) ^ s) ^ 2 := by positivity
    have : 0 < l * ((1 / 2 : ℝ) ^ s * (1 - (1 / 2) ^ s)) :=
      mul_pos hl0 (mul_pos hx0 (by linarith))
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (s220_sum_tendsto_zero aS_lt_one hpos hc hck hge) (fun n => ?_) (S220_bound hD hQ)
  exact prob_nonneg (by norm_num) (by norm_num) _

/-- **S220(a)** (limit only): if `β₁₁ > 0`, then `p_n(τ) → 0`. -/
theorem S220a (hD : DForced τ) (hQ : IsWitness τ Q) (hbeta : 0 < beta τ Q true true) :
    Tendsto (pn τ) atTop (𝓝 0) := by
  have hb : (0 : ℝ) < (beta τ Q true true : ℝ) := by exact_mod_cast hbeta
  set b : ℝ := (beta τ Q true true : ℝ)
  set c : ℝ := 2 * (2 : ℝ) ^ kk τ Q / 2 ^ nu τ Q
  have h2 : (0 : ℝ) < 2 ^ nu τ Q := by positivity
  have hc : 0 < c := by positivity
  have hck : (2 : ℝ) ^ kk τ Q < c * 2 ^ nu τ Q := by
    rw [div_mul_cancel₀ _ h2.ne']
    have : (0 : ℝ) < 2 ^ kk τ Q := by positivity
    linarith
  obtain ⟨s₀, hs₀⟩ := exists_pow_lt_of_lt_one (show 0 < b / (8 * c) by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  have hl := (Rat.cast_nonneg (K := ℝ)).2 (lam_nonneg (τ := τ) (Q := Q))
  have hlow : ∀ s, 1 ≤ s → b / 8 ≤ aS τ Q s := by
    intro s hs
    have hx := half_pow_le hs
    have hx0 : (0 : ℝ) < (1 / 2) ^ s := by positivity
    unfold aS
    have : 0 ≤ (lam τ Q : ℝ) * ((1 / 2 : ℝ) ^ s * (1 - (1 / 2) ^ s)) :=
      mul_nonneg hl (mul_nonneg hx0.le (by linarith))
    have : (1 / 4 : ℝ) ≤ (1 - (1 / 2 : ℝ) ^ s) ^ 2 := by nlinarith
    nlinarith
  have hge : ∀ s, max s₀ 1 ≤ s → c * (1 / 2) ^ s ≤ aS τ Q s := by
    intro s hs
    have hx : (1 / 2 : ℝ) ^ s ≤ b / (8 * c) :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_of_max_le_left hs)).trans hs₀.le
    rw [le_div_iff₀ (by positivity)] at hx
    have := hlow s (le_of_max_le_right hs)
    nlinarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (s220_sum_tendsto_zero aS_lt_one (fun s hs => by linarith [hlow s hs]) hc hck hge)
    (fun n => ?_) (S220_bound hD hQ)
  exact prob_nonneg (by norm_num) (by norm_num) _

/-- `p_n(τ) → 0` gives `¬τ̂ ∈ ML^as` at `p = 1/2`. -/
theorem MLas_of_pn (h : Tendsto (pn τ) atTop (𝓝 0)) :
    Formula.neg (f3 τ) ∈ MLas (1 / 2) ℕ := by
  refine mem_MLas_of_lower (by norm_num) (by norm_num) (fun n => 1 - pn τ n) ?_ fun n => ?_
  · simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h
  · have hsplit := prob_add_not (p := (1 / 2 : ℝ))
      (fun E : Config n => ∃ V : ℕ → Set (Fin n), ∃ w, t3 (rel E) V w = τ)
    have heq : Pn (1 / 2) n (Formula.neg (f3 τ)) = prob (1 / 2) (fun E : Config n =>
        ¬ ∃ V : ℕ → Set (Fin n), ∃ w, t3 (rel E) V w = τ) := by
      unfold Pn
      congr 1
      funext E
      simp [ValidOn, sat_f3]
    rw [heq]
    unfold pn
    linarith

/-- **S220(a), (b)** and the consequence for `ML^as`. -/
theorem S220ab (hD : DForced τ) (hQ : IsWitness τ Q)
    (h : 0 < beta τ Q true true ∨ (2 : ℝ) ^ ((kk τ Q : ℤ) - nu τ Q) < lam τ Q) :
    Tendsto (pn τ) atTop (𝓝 0) ∧ Formula.neg (f3 τ) ∈ MLas (1 / 2) ℕ := by
  have ht : Tendsto (pn τ) atTop (𝓝 0) := h.elim (S220a hD hQ) (S220b hD hQ)
  exact ⟨ht, MLas_of_pn ht⟩

/-! ## The type `τ†` of S217 -/

/-- `A^e = (0, {g₀, g₁, d₁, e₀})`, `B = (1, {g₀, g₁})`, `C' = (0, {g₀})`. -/
def Ae : T2 := (false, {g0, g1, d1, e0})
def Bt : T2 := (true, {g0, g1})
def Cp : T2 := (false, {g0})
/-- `τ† = (1, {A^e, B, C'})`. -/
def tauDagger : T3 := (true, {Ae, Bt, Cp})
/-- The witness set `{B, C'}` of the book's remark. -/
def QDagger : Finset T2 := {Bt, Cp}

theorem tauDagger_criterion :
    DForced tauDagger ∧ IsWitness tauDagger QDagger ∧ kk tauDagger QDagger = 3 ∧
      nu tauDagger QDagger = 5 ∧ lam tauDagger QDagger = 7 / 16 ∧
      beta tauDagger QDagger true true = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The book's remark: with the witness of type `B` alone, `k = 2`, `κ = 4`, `λ = 3/8` (the
constant of S217(b)). -/
theorem tauDagger_one_witness :
    IsWitness tauDagger {Bt} ∧ kk tauDagger {Bt} = 2 ∧ nu tauDagger {Bt} = 4 ∧
      lam tauDagger {Bt} = 3 / 8 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem tauDagger_MLas : Formula.neg (f3 tauDagger) ∈ MLas (1 / 2) ℕ := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := tauDagger_criterion
  refine (S220ab h1 h2 (Or.inr ?_)).2
  rw [h3, h4, h5]
  norm_num

/-! ## Re-deriving `φ† ∈ ML^as` (S217(b)) from the criterion -/

section dagger

variable {W : Type*} {R : W → W → Prop} {V : ℕ → Set W}

lemma t1_eq_of {u : W} (c : Bool) (K : Finset Bool) (hc : colB V u = c)
    (h : ∀ b, b ∈ K ↔ ∃ v, R u v ∧ colB V v = b) : t1 R V u = (c, K) := by
  ext1
  · exact hc
  · ext b; rw [mem_t1, h]

lemma t2_eq_of {u : W} (c : Bool) (S : Finset T1) (hc : colB V u = c)
    (h : ∀ t, t ∈ S ↔ ∃ v, R u v ∧ t1 R V v = t) : t2 R V u = (c, S) := by
  ext1
  · exact hc
  · ext t; rw [mem_t2, h]

lemma t3_eq_of {u : W} (c : Bool) (T : Finset T2) (hc : colB V u = c)
    (h : ∀ σ, σ ∈ T ↔ ∃ v, R u v ∧ t2 R V v = σ) : t3 R V u = (c, T) := by
  ext1
  · exact hc
  · ext σ; rw [mem_t3, h]

lemma colB_true {u : W} : colB V u = true ↔ Modal.S217.col V u := by
  classical
  simp [colB, Modal.S217.col]

lemma colB_false {u : W} : colB V u = false ↔ ¬ Modal.S217.col V u := by
  classical
  simp [colB, Modal.S217.col]

lemma g0_of {u : W} (h : Sat R V Modal.S217.gG0 u) : t1 R V u = g0 := by
  obtain ⟨h1, ⟨v1, r1, c1⟩, ⟨v2, r2, c2⟩⟩ := (Modal.S217.sat_gG0 u).1 h
  refine t1_eq_of _ _ (colB_false.2 h1) fun b => ?_
  cases b
  · simpa using ⟨v2, r2, colB_false.2 c2⟩
  · simpa using ⟨v1, r1, colB_true.2 c1⟩

lemma g1_of {u : W} (h : Sat R V Modal.S217.gG1 u) : t1 R V u = g1 := by
  obtain ⟨h1, ⟨v1, r1, c1⟩, ⟨v2, r2, c2⟩⟩ := (Modal.S217.sat_gG1 u).1 h
  refine t1_eq_of _ _ (colB_true.2 h1) fun b => ?_
  cases b
  · simpa using ⟨v2, r2, colB_false.2 c2⟩
  · simpa using ⟨v1, r1, colB_true.2 c1⟩

lemma d1_of {u : W} (h : Sat R V Modal.S217.gD1 u) : t1 R V u = d1 := by
  obtain ⟨h1, ⟨v2, r2, c2⟩, hall⟩ := (Modal.S217.sat_gD1 u).1 h
  refine t1_eq_of _ _ (colB_true.2 h1) fun b => ?_
  cases b
  · simpa using ⟨v2, r2, colB_false.2 c2⟩
  · simp only [mem_singleton, Bool.true_eq_false, false_iff, not_exists, not_and]
    exact fun v r c => hall v r (colB_true.1 c)

lemma e0_of {u : W} (h : Sat R V Modal.S217.gE0 u) : t1 R V u = e0 := by
  obtain ⟨h1, ⟨v2, r2, c2⟩, hall⟩ := (Modal.S217.sat_gE0 u).1 h
  refine t1_eq_of _ _ (colB_false.2 h1) fun b => ?_
  cases b
  · simpa using ⟨v2, r2, colB_false.2 c2⟩
  · simp only [mem_singleton, Bool.true_eq_false, false_iff, not_exists, not_and]
    exact fun v r c => hall v r (colB_true.1 c)

lemma Ae_of {u : W} (h : Sat R V Modal.S217.alpha u) : t2 R V u = Ae := by
  obtain ⟨h1, ⟨v1, r1, s1⟩, ⟨v2, r2, s2⟩, ⟨v3, r3, s3⟩, ⟨v4, r4, s4⟩, hall⟩ :=
    (Modal.S217.sat_alpha u).1 h
  refine t2_eq_of _ _ (colB_false.2 h1) fun t => ?_
  simp only [mem_insert, mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    exacts [⟨v1, r1, g0_of s1⟩, ⟨v2, r2, g1_of s2⟩, ⟨v3, r3, d1_of s3⟩, ⟨v4, r4, e0_of s4⟩]
  · rintro ⟨v, r, rfl⟩
    rcases hall v r with h | h | h | h
    exacts [Or.inl (g0_of h), Or.inr (Or.inl (g1_of h)), Or.inr (Or.inr (Or.inl (d1_of h))),
      Or.inr (Or.inr (Or.inr (e0_of h)))]

lemma Bt_of {u : W} (h : Sat R V Modal.S217.beta u) : t2 R V u = Bt := by
  obtain ⟨h1, ⟨v1, r1, s1⟩, ⟨v2, r2, s2⟩, hall⟩ := (Modal.S217.sat_beta u).1 h
  refine t2_eq_of _ _ (colB_true.2 h1) fun t => ?_
  simp only [mem_insert, mem_singleton]
  constructor
  · rintro (rfl | rfl)
    exacts [⟨v1, r1, g0_of s1⟩, ⟨v2, r2, g1_of s2⟩]
  · rintro ⟨v, r, rfl⟩
    rcases hall v r with h | h
    exacts [Or.inl (g0_of h), Or.inr (g1_of h)]

lemma Cp_of {u : W} (h : Sat R V Modal.S217.zeta u) : t2 R V u = Cp := by
  obtain ⟨h1, ⟨v1, r1, s1⟩, hall⟩ := (Modal.S217.sat_zeta u).1 h
  refine t2_eq_of _ _ (colB_false.2 h1) fun t => ?_
  simp only [mem_singleton]
  constructor
  · rintro rfl
    exact ⟨v1, r1, g0_of s1⟩
  · rintro ⟨v, r, rfl⟩
    exact g0_of (hall v r)

/-- A point that satisfies S217's formula `τ̂†` has the 3-type `τ†`. -/
lemma tauDagger_of {u : W} (h : Sat R V Modal.S217.tauHat u) : t3 R V u = tauDagger := by
  obtain ⟨h1, ⟨v1, r1, s1⟩, ⟨v2, r2, s2⟩, ⟨v3, r3, s3⟩, hall⟩ := (Modal.S217.sat_tauHat u).1 h
  refine t3_eq_of _ _ (colB_true.2 h1) fun σ => ?_
  simp only [mem_insert, mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl)
    exacts [⟨v1, r1, Ae_of s1⟩, ⟨v2, r2, Bt_of s2⟩, ⟨v3, r3, Cp_of s3⟩]
  · rintro ⟨v, r, rfl⟩
    rcases hall v r with h | h | h
    exacts [Or.inl (Ae_of h), Or.inr (Or.inl (Bt_of h)), Or.inr (Or.inr (Cp_of h))]

end dagger

/-- **S217(b) re-derived**: `φ† ∈ ML^as` at `p = 1/2`, from S220(b) for `τ†` with `Q = {B, C'}`. -/
theorem phiDagger_MLas : Modal.S217.phiDagger ∈ MLas (1 / 2) ℕ := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := tauDagger_criterion
  have ht : Tendsto (pn tauDagger) atTop (𝓝 0) := by
    refine S220b h1 h2 ?_
    rw [h3, h4, h5]
    norm_num
  refine mem_MLas_of_lower (by norm_num) (by norm_num) (fun n => 1 - pn tauDagger n) ?_
    fun n => ?_
  · simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ht
  · have hsplit := prob_add_not (p := (1 / 2 : ℝ))
      (fun E : Config n => ∃ V : ℕ → Set (Fin n), ∃ w, t3 (rel E) V w = tauDagger)
    have hle : prob (1 / 2) (fun E : Config n =>
          ¬ ∃ V : ℕ → Set (Fin n), ∃ w, t3 (rel E) V w = tauDagger) ≤
        Pn (1 / 2) n Modal.S217.phiDagger := by
      unfold Pn
      refine prob_mono (by norm_num) (by norm_num) fun E hE V w hw => ?_
      exact hE ⟨V, w, tauDagger_of hw⟩
    unfold pn
    linarith

end Modal.S220
