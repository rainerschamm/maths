import Maths.Random.S121Cells
import Maths.Statements.S122

/-!
# S123, part 1: the forbidden pairs, determination and the cost of the close pairs

Theorem 123 (book: appendix A1): configurations `(X, Y, W, T) = (ω 0, ω 1, ω 2, ω 3)` with the
forbidden pairs `Y → X`, `W → X`, `W → Y`, `T → J` (`s123P j = s122P j`, `J = ω j`, `j = 2, 1, 0`
in the cases A, B, C). The setting of `S121Gen`/`S121Close`/`S121Cells` is reused.

* `s123_card_A`: `|A| = s₁s₀ + s₂s₀ + s₂s₁ + s₃s_j`.
* `s123_Z`, `s123_det`: on `G_ω` a point has no arrow into `J` iff it lies in `N_J`, so
  `T = Z(J) \ (X ∪ Y ∪ W)` is determined by the core (the book: "`X, Y, W` determine `T`").
* `s123_ineq`: a second configuration `ω'` is *close* if `|C_i ∩ C'_i| > ⅞M` for `i = 0, 1, 2`;
  then the number of cost arrows (the core arrows `C'_1 → C'_0`, `C'_2 → C'_0`, `C'_2 → C'_1`
  that are not forbidden for `ω`, counted exactly by cells) is at least
  `(7/4) M A + (7/8) M B`, `A` the new points outside `ω`, `B` those in `ω`: the book's free
  families, each term `(new cell) · (old diagonal cell) ≥ (new cell) · ⅞M`.
* `s123_cost`: hence the hypothesis `hcost` of `s121_close_sum` with `β_a = 2^{-(7/4)M}`,
  `β_u = 2^{-(7/8)M}`.
-/

namespace Modal.Random

open Finset

variable {n : ℕ}

/-- The forbidden pairs of Theorem 123 with `J = ω j`. -/
def s123P (j : Fin 3) : Fin 4 → Fin 4 × Fin 4 := s122P j.castSucc

/-- The forbidden core pairs `C'_1 → C'_0`, `C'_2 → C'_0`, `C'_2 → C'_1`. -/
def s123Pc : Fin 3 → Fin 3 × Fin 3 := ![(1, 0), (2, 0), (2, 1)]

/-- The identity matching of the core sets. -/
def s123σ : Fin 3 → Fin 4 := Fin.castSucc

/-- The allowed pairs `(a, b)` of cells: not a forbidden pair of `ω`. -/
def s123tab (j : Fin 3) : Fin 5 → Fin 5 → Bool := fun a b =>
  !((a == 1 && b == 0) || (a == 2 && b == 0) || (a == 2 && b == 1) ||
    (a == 3 && b == j.castSucc.castSucc))

/-- The number of forbidden arrows. -/
def s123α (s : Fin 4 → ℕ) (j : Fin 3) : ℕ :=
  s 1 * s 0 + s 2 * s 0 + s 2 * s 1 + s 3 * s j.castSucc

lemma s123_tab_iff (j : Fin 3) : ∀ a b, s123tab j a b = true ↔
    ¬ ∃ e, (s123P j e).1.castSucc = a ∧ (s123P j e).2.castSucc = b := by
  fin_cases j <;> decide

lemma s123_Pc_inj : Function.Injective s123Pc := by decide

lemma s123_P_ne3 (j : Fin 3) : ∀ e, (s123P j e).2 ≠ 3 := by
  fin_cases j <;> decide

lemma s123_Pc_P (j : Fin 3) : ∀ e : Fin 3, ((s123Pc e).1.castSucc, (s123Pc e).2.castSucc) =
    s123P j e.castSucc := by
  fin_cases j <;> decide

/-- **`|A|`.** -/
theorem s123_card_A (j : Fin 3) {s : Fin 4 → ℕ} {ω : Fin 4 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n s) : (s120Forb (s123P j) ω).card = s123α s j := by
  have hd := (s062_mem_cfg.1 hω).2
  have hc := (s062_mem_cfg.1 hω).1
  have h := s120_card_forb_inter (s122P_inj j.castSucc) (ω := ω) (ω' := ω) hd hd
  rw [inter_self] at h
  unfold s123P
  rw [h]
  have hcell : ∀ i k, s120Cell ω ω i k = if i = k then s i else 0 := fun i k => by
    unfold s120Cell
    split_ifs with hik
    · subst hik; rw [inter_self, hc]
    · rw [Finset.disjoint_iff_inter_eq_empty.1 (hd i k hik), card_empty]
  simp only [s120Lam, Fin.sum_univ_four, hcell]
  fin_cases j <;> simp [s122P, s123α]

/-! ## Determination -/

section Det

variable {j : Fin 3} {ω : Fin 4 → Finset (Fin n)} {x : Fin n × Fin n → Bool}

/-- On `G_ω`, a point has no arrow into `J` iff it lies in `N_J`. -/
lemma s123_Z (hG : s121Good (s123P j) ω x) (u : Fin n) :
    (∀ v ∈ ω j.castSucc, x (u, v) = false) ↔ u ∈ s121N (s123P j) ω j.castSucc := by
  constructor
  · intro h
    by_contra hu
    obtain ⟨v, hv, hx⟩ := s121_hit hG j hu
    rw [h v hv] at hx
    exact Bool.false_ne_true hx
  · intro hu v hv
    obtain ⟨e, he, hue⟩ := s121_mem_N.1 hu
    exact s121_forb hG (s121_mem_forb.2 ⟨e, hue, he ▸ hv⟩)

/-- The forbidden core pairs of `ω'` are forbidden pairs of `ω'`. -/
lemma s123_K (hG : s121Good (s123P j) ω x) :
    ∀ i ∈ s120Forb s123Pc (s121core ω), x i = false := by
  rintro ⟨u, v⟩ h
  simp only [s120Forb, mem_biUnion, mem_univ, true_and, mem_product] at h
  obtain ⟨e, h1, h2⟩ := h
  have he := s123_Pc_P j e
  simp only [s121core] at h1 h2
  refine s121_forb hG (s121_mem_forb.2 ⟨e.castSucc, ?_, ?_⟩)
  · rw [← he]; exact h1
  · rw [← he]; exact h2

/-- `T ⊆ N_J`, and `N_J` lies in `T` and the core. -/
lemma s123_T_N (u : Fin n) (hu : u ∈ ω 3) : u ∈ s121N (s123P j) ω j.castSucc :=
  s121_mem_N.2 ⟨3, by fin_cases j <;> rfl, by fin_cases j <;> exact hu⟩

lemma s123_N_core {u : Fin n} (hu : u ∈ s121N (s123P j) ω j.castSucc) :
    u ∈ ω 3 ∨ ∃ i : Fin 3, u ∈ ω i.castSucc := by
  obtain ⟨e, -, hue⟩ := s121_mem_N.1 hu
  have : ∀ e : Fin 4, (s123P j e).1 = 3 ∨ ∃ i : Fin 3, (s123P j e).1 = i.castSucc := by
    fin_cases j <;> decide
  rcases this e with h | ⟨i, h⟩
  · exact Or.inl (h ▸ hue)
  · exact Or.inr ⟨i, h ▸ hue⟩

/-- **The core determines the configuration.** -/
theorem s123_det {s : Fin 4 → ℕ} {ω' ω'' : Fin 4 → Finset (Fin n)} (hω' : ω' ∈ s062Cfg n s)
    (hω'' : ω'' ∈ s062Cfg n s) (hG' : s121Good (s123P j) ω' x)
    (hG'' : s121Good (s123P j) ω'' x) (hc : s121core ω' = s121core ω'') : ω' = ω'' := by
  have e : ∀ i : Fin 3, ω' i.castSucc = ω'' i.castSucc := fun i => congrFun hc i
  have d' := (s062_mem_cfg.1 hω').2
  have d'' := (s062_mem_cfg.1 hω'').2
  have hT : ∀ (a b : Fin 4 → Finset (Fin n)), (∀ i j, i ≠ j → Disjoint (a i) (a j)) →
      (∀ i : Fin 3, a i.castSucc = b i.castSucc) → s121Good (s123P j) a x →
      s121Good (s123P j) b x → ∀ u ∈ a 3, u ∈ b 3 := by
    intro a b da hab hGa hGb u hu
    have h1 := (s123_Z hGa u).2 (s123_T_N u hu)
    rw [hab j] at h1
    rcases s123_N_core ((s123_Z hGb u).1 h1) with h | ⟨i, h⟩
    · exact h
    · rw [← hab i] at h
      exact absurd hu (Finset.disjoint_left.1 (da i.castSucc 3 (by
        intro h'; have := congrArg Fin.val h'; simp at this; omega)) h)
  have e3 : ω' 3 = ω'' 3 := by
    ext u
    exact ⟨hT ω' ω'' d' e hG' hG'' u, hT ω'' ω' d'' (fun i => (e i).symm) hG'' hG' u⟩
  funext i
  fin_cases i
  exacts [e 0, e 1, e 2, e3]

end Det

/-! ## The cost of the close pairs -/

/-- The far pairs: some diagonal cell is at most `⅞M`. -/
def s123far (M : ℕ) {n : ℕ} (ω ω' : Fin 4 → Finset (Fin n)) : Prop :=
  8 * (ω 0 ∩ ω' 0).card ≤ 7 * M ∨ 8 * (ω 1 ∩ ω' 1).card ≤ 7 * M ∨
    8 * (ω 2 ∩ ω' 2).card ≤ 7 * M

instance (M n : ℕ) : DecidableRel (@s123far M n) := fun _ _ => by
  unfold s123far; infer_instance

set_option maxHeartbeats 4000000 in -- one `linarith` with 87 product hints per case
/-- **The cost inequality**, by cells. -/
theorem s123_ineq (j : Fin 3) (y : Fin 5 → Fin 3 → ℝ) (M : ℝ) (h0 : ∀ a i, 0 ≤ y a i)
    (d0 : 7 / 8 * M ≤ y 0 0) (d1 : 7 / 8 * M ≤ y 1 1) (d2 : 7 / 8 * M ≤ y 2 2) :
    7 / 4 * M * ∑ i, y 4 i +
      7 / 8 * M * ∑ i, ∑ a : Fin 4, (if a = s123σ i then 0 else y a.castSucc i) ≤
    ∑ e, ∑ a, ∑ b, (if s123tab j a b then y a (s123Pc e).1 * y b (s123Pc e).2 else 0) := by
  fin_cases j <;>
  · simp only [Fin.sum_univ_three, Fin.sum_univ_five, Fin.sum_univ_four]
    simp (config := {decide := true}) only [s123Pc, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ite_true,
      ite_false, Fin.isValue]
    simp only [show (Fin.castSucc (0 : Fin 4) : Fin 5) = 0 from rfl,
      show (Fin.castSucc (1 : Fin 4) : Fin 5) = 1 from rfl,
      show (Fin.castSucc (2 : Fin 4) : Fin 5) = 2 from rfl,
      show (Fin.castSucc (3 : Fin 4) : Fin 5) = 3 from rfl]
    linarith [mul_le_mul_of_nonneg_left d1 (h0 1 0), mul_le_mul_of_nonneg_left d1 (h0 2 0),
      mul_le_mul_of_nonneg_left d1 (h0 3 0), mul_le_mul_of_nonneg_left d1 (h0 4 0),
      mul_le_mul_of_nonneg_left d2 (h0 4 0), mul_le_mul_of_nonneg_left d2 (h0 2 1),
      mul_le_mul_of_nonneg_left d2 (h0 3 1), mul_le_mul_of_nonneg_left d2 (h0 4 1),
      mul_le_mul_of_nonneg_left d0 (h0 0 1), mul_le_mul_of_nonneg_left d0 (h0 4 1),
      mul_le_mul_of_nonneg_left d0 (h0 0 2), mul_le_mul_of_nonneg_left d1 (h0 1 2),
      mul_le_mul_of_nonneg_left d1 (h0 3 2), mul_le_mul_of_nonneg_left d0 (h0 3 2),
      mul_le_mul_of_nonneg_left d0 (h0 4 2), mul_le_mul_of_nonneg_left d1 (h0 4 2),
      mul_nonneg (h0 0 1) (h0 0 0), mul_nonneg (h0 0 1) (h0 1 0), mul_nonneg (h0 0 1) (h0 2 0),
      mul_nonneg (h0 0 1) (h0 3 0), mul_nonneg (h0 0 1) (h0 4 0), mul_nonneg (h0 1 1) (h0 0 0),
      mul_nonneg (h0 1 1) (h0 1 0), mul_nonneg (h0 1 1) (h0 2 0), mul_nonneg (h0 1 1) (h0 3 0),
      mul_nonneg (h0 1 1) (h0 4 0), mul_nonneg (h0 2 1) (h0 0 0), mul_nonneg (h0 2 1) (h0 1 0),
      mul_nonneg (h0 2 1) (h0 2 0), mul_nonneg (h0 2 1) (h0 3 0), mul_nonneg (h0 2 1) (h0 4 0),
      mul_nonneg (h0 3 1) (h0 0 0), mul_nonneg (h0 3 1) (h0 1 0), mul_nonneg (h0 3 1) (h0 2 0),
      mul_nonneg (h0 3 1) (h0 3 0), mul_nonneg (h0 3 1) (h0 4 0), mul_nonneg (h0 4 1) (h0 0 0),
      mul_nonneg (h0 4 1) (h0 1 0), mul_nonneg (h0 4 1) (h0 2 0), mul_nonneg (h0 4 1) (h0 3 0),
      mul_nonneg (h0 4 1) (h0 4 0), mul_nonneg (h0 0 2) (h0 0 0), mul_nonneg (h0 0 2) (h0 1 0),
      mul_nonneg (h0 0 2) (h0 2 0), mul_nonneg (h0 0 2) (h0 3 0), mul_nonneg (h0 0 2) (h0 4 0),
      mul_nonneg (h0 1 2) (h0 0 0), mul_nonneg (h0 1 2) (h0 1 0), mul_nonneg (h0 1 2) (h0 2 0),
      mul_nonneg (h0 1 2) (h0 3 0), mul_nonneg (h0 1 2) (h0 4 0), mul_nonneg (h0 2 2) (h0 0 0),
      mul_nonneg (h0 2 2) (h0 1 0), mul_nonneg (h0 2 2) (h0 2 0), mul_nonneg (h0 2 2) (h0 3 0),
      mul_nonneg (h0 2 2) (h0 4 0), mul_nonneg (h0 3 2) (h0 0 0), mul_nonneg (h0 3 2) (h0 1 0),
      mul_nonneg (h0 3 2) (h0 2 0), mul_nonneg (h0 3 2) (h0 3 0), mul_nonneg (h0 3 2) (h0 4 0),
      mul_nonneg (h0 4 2) (h0 0 0), mul_nonneg (h0 4 2) (h0 1 0), mul_nonneg (h0 4 2) (h0 2 0),
      mul_nonneg (h0 4 2) (h0 3 0), mul_nonneg (h0 4 2) (h0 4 0), mul_nonneg (h0 0 2) (h0 0 1),
      mul_nonneg (h0 0 2) (h0 1 1), mul_nonneg (h0 0 2) (h0 2 1), mul_nonneg (h0 0 2) (h0 3 1),
      mul_nonneg (h0 0 2) (h0 4 1), mul_nonneg (h0 1 2) (h0 0 1), mul_nonneg (h0 1 2) (h0 1 1),
      mul_nonneg (h0 1 2) (h0 2 1), mul_nonneg (h0 1 2) (h0 3 1), mul_nonneg (h0 1 2) (h0 4 1),
      mul_nonneg (h0 2 2) (h0 0 1), mul_nonneg (h0 2 2) (h0 1 1), mul_nonneg (h0 2 2) (h0 2 1),
      mul_nonneg (h0 2 2) (h0 3 1), mul_nonneg (h0 2 2) (h0 4 1), mul_nonneg (h0 3 2) (h0 0 1),
      mul_nonneg (h0 3 2) (h0 1 1), mul_nonneg (h0 3 2) (h0 2 1), mul_nonneg (h0 3 2) (h0 3 1),
      mul_nonneg (h0 3 2) (h0 4 1), mul_nonneg (h0 4 2) (h0 0 1), mul_nonneg (h0 4 2) (h0 1 1),
      mul_nonneg (h0 4 2) (h0 2 1), mul_nonneg (h0 4 2) (h0 3 1), mul_nonneg (h0 4 2) (h0 4 1)]

/-- **The cost of a close pair**: the hypothesis `hcost` of `s121_close_sum`. -/
theorem s123_cost (j : Fin 3) {s : Fin 4 → ℕ} {M : ℕ} {ω ω' : Fin 4 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n s) (hω' : ω' ∈ s062Cfg n s) (hcl : ¬ s123far M ω ω') :
    (1 - 1 / 2 : ℝ) ^ (s120Forb s123Pc (s121core ω') \ s120Forb (s123P j) ω).card ≤
      s121Wt ω s123σ (s121core ω') ((1 / 2 : ℝ) ^ (7 / 4 * (M : ℝ)))
        ((1 / 2 : ℝ) ^ (7 / 8 * (M : ℝ))) := by
  have hd := (s062_mem_cfg.1 hω).2
  have hd' := (s062_mem_cfg.1 hω').2
  set c := s121core ω' with hcdef
  have hdc : ∀ i j : Fin 3, i ≠ j → Disjoint (c i) (c j) := fun i j h =>
    hd' _ _ (fun h' => h (Fin.castSucc_injective _ h'))
  set y : Fin 5 → Fin 3 → ℝ := fun a i => (s121y ω c a i : ℝ) with hy
  have hcard := s121_card_cost (s123P j) s123Pc s123_Pc_inj hd hdc (s123tab j) (s123_tab_iff j)
  simp only [s123far, not_or, not_le] at hcl
  obtain ⟨c0, c1, c2⟩ := hcl
  have hdiag : ∀ i : Fin 3, y i.castSucc.castSucc i = ((ω i.castSucc ∩ ω' i.castSucc).card : ℝ) :=
    fun i => by simp only [y, s121y, s121_hat_cs, c, s121core]
  have d0 : 7 / 8 * (M : ℝ) ≤ y 0 0 := by
    have e : y 0 0 = ((ω 0 ∩ ω' 0).card : ℝ) := hdiag 0
    have : (7 * M : ℝ) < 8 * ((ω 0 ∩ ω' 0).card : ℝ) := by exact_mod_cast c0
    rw [e]; linarith
  have d1 : 7 / 8 * (M : ℝ) ≤ y 1 1 := by
    have e : y 1 1 = ((ω 1 ∩ ω' 1).card : ℝ) := hdiag 1
    have : (7 * M : ℝ) < 8 * ((ω 1 ∩ ω' 1).card : ℝ) := by exact_mod_cast c1
    rw [e]; linarith
  have d2 : 7 / 8 * (M : ℝ) ≤ y 2 2 := by
    have e : y 2 2 = ((ω 2 ∩ ω' 2).card : ℝ) := hdiag 2
    have : (7 * M : ℝ) < 8 * ((ω 2 ∩ ω' 2).card : ℝ) := by exact_mod_cast c2
    rw [e]; linarith
  have hineq := s123_ineq j y M (fun a i => by positivity) d0 d1 d2
  have hin : ∀ i, ∑ a : Fin 4, (if a = s123σ i then 0 else y a.castSucc i) =
      (((s121New ω s123σ c i).filter (fun z => z ∈ s062U ω)).card : ℝ) :=
    fun i => (s121_new_in hd s123σ c i).symm
  simp_rw [hin] at hineq
  rw [← hcard] at hineq
  set aa : ℝ := 7 / 4 * (M : ℝ)
  set au : ℝ := 7 / 8 * (M : ℝ)
  set A : Fin 3 → ℕ := fun i => s121y ω c 4 i
  set B : Fin 3 → ℕ := fun i => ((s121New ω s123σ c i).filter (fun z => z ∈ s062U ω)).card
  have hy4 : ∀ i, y 4 i = (A i : ℝ) := fun i => rfl
  simp_rw [hy4] at hineq
  rw [s121_Wt_eq]
  have h2 : (0 : ℝ) < 1 / 2 := by norm_num
  have hprod : ∏ i, (((1 / 2 : ℝ) ^ au) ^ B i * ((1 / 2 : ℝ) ^ aa) ^ A i) =
      (1 / 2 : ℝ) ^ (aa * ∑ i, (A i : ℝ) + au * ∑ i, (B i : ℝ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Real.rpow_sum_of_pos h2]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Real.rpow_add h2, ← Real.rpow_mul_natCast h2.le, ← Real.rpow_mul_natCast h2.le]
    ring
  change (1 - 1 / 2 : ℝ) ^ _ ≤ ∏ i, (((1 / 2 : ℝ) ^ au) ^ B i * ((1 / 2 : ℝ) ^ aa) ^ A i)
  rw [hprod, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge h2 (by norm_num) hineq

end Modal.Random
