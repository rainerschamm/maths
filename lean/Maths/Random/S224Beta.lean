import Maths.Random.S224Lemma

/-!
# S224: the bound `β(y) ≤ Bexpr` from the sizes of the key

`E z = exp(-z log 2)` (so `2^{-m} = E m`); `c₀ = 4^{-s} 2^{-2·2^s}`.
-/

set_option linter.unusedSectionVars false

namespace Modal.S224

open Modal.S223 Modal.Random Modal.S236 Finset
open Modal.S207 (Rx)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : Dat ι} {n : ℕ}
variable {S : Finset (Fin n)} {ρ : ι → Fin n} {k : ℕ}

/-- `E z = 2^{-z}`. -/
noncomputable def E2 (z : ℝ) : ℝ := Real.exp (-(z * Real.log 2))

lemma half_pow_eq (m : ℕ) : (1 / 2 : ℝ) ^ m = E2 m := by
  unfold E2
  rw [show -((m : ℝ) * Real.log 2) = m * (-Real.log 2) by ring, Real.exp_natCast_mul,
    Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

lemma E2_mono {a b : ℝ} (h : a ≤ b) : E2 b ≤ E2 a := by
  unfold E2
  have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  exact Real.exp_le_exp.2 (by nlinarith)

lemma E2_pos (a : ℝ) : 0 < E2 a := Real.exp_pos _

lemma half_pow_le {m : ℕ} {z : ℝ} (h : z ≤ m) : (1 / 2 : ℝ) ^ m ≤ E2 z := by
  rw [half_pow_eq]; exact E2_mono h

lemma half_pow_ge {m : ℕ} {z : ℝ} (h : (m : ℝ) ≤ z) : E2 z ≤ (1 / 2 : ℝ) ^ m := by
  rw [half_pow_eq]; exact E2_mono h

lemma one_sub_pow_le {c c' m' : ℝ} {m : ℕ} (hc' : 0 ≤ c') (hcc : c' ≤ c) (hc1 : c ≤ 1)
    (hm : m' ≤ m) : (1 - c) ^ m ≤ Real.exp (-(c' * m')) := by
  have h1 : 1 - c ≤ Real.exp (-c) := by have := Real.add_one_le_exp (-c); linarith
  have h2 : (1 - c) ^ m ≤ Real.exp (-c) ^ m := pow_le_pow_left₀ (by linarith) h1 m
  rw [← Real.exp_natCast_mul] at h2
  refine h2.trans (Real.exp_le_exp.2 ?_)
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have : c' * m' ≤ c * m := by
    calc c' * m' ≤ c' * m := mul_le_mul_of_nonneg_left hm hc'
      _ ≤ c * m := mul_le_mul_of_nonneg_right hcc hm0
  linarith

/-- `c₀ = 4^{-s} 2^{-2·2^s}`. -/
noncomputable def c0 (ι : Type*) [Fintype ι] : ℝ :=
  (1 / 4 : ℝ) ^ Fintype.card ι * (1 / 2) ^ (2 * 2 ^ Fintype.card ι)

lemma c0_pos : 0 < c0 ι := by unfold c0; positivity

lemma card_fs_le (K : Finset (ι → Bool)) : K.card ≤ 2 ^ Fintype.card ι := by
  have := card_le_univ K
  rwa [Fintype.card_fun, Fintype.card_bool] at this

lemma c5_ge {y : KeyT ι n} {t : Finset (ι → Bool) × (ι → Bool) × Finset (ι → Bool)} {L₁ : ℝ}
    (h : ((SA S y t.1).card + (NB S ρ y t.2.2).card : ℝ) ≤ L₁) :
    c0 ι * E2 L₁ ≤ c5 d S ρ y t := by
  unfold c5 c0
  have h1 : (1 / 2 : ℝ) ^ (2 * 2 ^ Fintype.card ι) ≤ (1 / 2) ^ (t.1.card + (Pi d \ t.2.2).card) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by
      have := card_fs_le t.1; have := card_fs_le (Pi d \ t.2.2); omega)
  have h2 : E2 L₁ ≤ (1 / 2 : ℝ) ^ ((SA S y t.1).card + (NB S ρ y t.2.2).card) :=
    half_pow_ge (by push_cast; exact h)
  have h3 := E2_pos L₁
  calc (1 / 4 : ℝ) ^ Fintype.card ι * (1 / 2) ^ (2 * 2 ^ Fintype.card ι) * E2 L₁
      = (1 / 4 : ℝ) ^ Fintype.card ι * ((1 / 2) ^ (2 * 2 ^ Fintype.card ι) * E2 L₁) := by ring
    _ ≤ _ := by gcongr

lemma c5_le_one (y : KeyT ι n) (t : Finset (ι → Bool) × (ι → Bool) × Finset (ι → Bool)) :
    c5 d S ρ y t ≤ 1 := by
  unfold c5
  have h1 : (1 / 4 : ℝ) ^ Fintype.card ι ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h2 : (1 / 2 : ℝ) ^ (t.1.card + (Pi d \ t.2.2).card) ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  have h3 : (1 / 2 : ℝ) ^ ((SA S y t.1).card + (NB S ρ y t.2.2).card) ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  calc _ ≤ (1 : ℝ) * (1 * 1) := by gcongr
    _ = 1 := by ring

variable (d) in
/-- The bound. -/
noncomputable def Bexpr (θ : ℝ) (n k : ℕ) (c₁ B L₁ L₂ : ℝ) : ℝ :=
  (k * (Pi d).card + B * (Pi d).card + Fintype.card ι * (parts d).card) * E2 (c₁ * k) +
  (Tri d θ).card * Real.exp (-(c0 ι * E2 L₁ * ((n - (k + Fintype.card ι) : ℕ) - B))) +
  n * (Tri d θ).card * Real.exp (-(c0 ι * E2 L₁ / 2 * ((n - (k + Fintype.card ι) : ℕ) - B - 1))) +
  (n - (k + Fintype.card ι) : ℕ) * (BadP d θ).card * (2 * E2 L₂)

lemma card_Ub_Nb (y : KeyT ι n) : (Ub S ρ y).card + (Nb S ρ y).card = (Zs S ρ)ᶜ.card := by
  classical
  have := Finset.card_filter_add_card_filter_not (s := (Zs S ρ)ᶜ) (p := fun v => y.1 v = none)
  unfold Ub Nb
  convert this using 3

/-- **`β(y) ≤ Bexpr`.** -/
theorem beta_le (hv : Valid S ρ k) {θ : ℝ} {y : KeyT ι n} {c₁ B L₁ L₂ : ℝ}
    (h1 : ∀ I ∈ parts d, c₁ * k ≤ (S0 S y I).card)
    (h2 : ∀ π ∈ Pi d, c₁ * k ≤ (N0 S ρ y π).card) (h3 : ((Nb S ρ y).card : ℝ) ≤ B)
    (h4 : ∀ t ∈ Tri d θ, ((SA S y t.1).card + (NB S ρ y t.2.2).card : ℝ) ≤ L₁)
    (h5 : ∀ KM ∈ BadP d θ, L₂ ≤ ((SA S y KM.1).card + (NB S ρ y KM.2).card : ℝ)) :
    beta d S ρ θ y ≤ Bexpr d θ n k c₁ B L₁ L₂ := by
  classical
  have hE := E2_pos (c₁ * k)
  have hO : ((Zs S ρ)ᶜ.card : ℝ) = ((n - (k + Fintype.card ι) : ℕ) : ℝ) := by
    rw [card_O hv]
  have hUb : ((n - (k + Fintype.card ι) : ℕ) : ℝ) - B ≤ (Ub S ρ y).card := by
    have := card_Ub_Nb (S := S) (ρ := ρ) y
    have e : ((Ub S ρ y).card : ℝ) + (Nb S ρ y).card = (Zs S ρ)ᶜ.card := by exact_mod_cast this
    linarith
  -- (P3), (P4)
  have b1 : ∑ a ∈ S, ∑ π ∈ Pi d, (1 / 2 : ℝ) ^ (N0 S ρ y π).card ≤
      k * (Pi d).card * E2 (c₁ * k) := by
    calc _ ≤ ∑ _a ∈ S, ∑ _π ∈ Pi d, E2 (c₁ * k) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun π hπ => half_pow_le (h2 π hπ)
      _ = _ := by rw [sum_const, sum_const, hv.1]; simp; ring
  have b2 : ∑ u ∈ Nb S ρ y, ∑ π ∈ Pi d, (1 / 2 : ℝ) ^ (N0 S ρ y π).card ≤
      B * (Pi d).card * E2 (c₁ * k) := by
    calc _ ≤ ∑ _u ∈ Nb S ρ y, ∑ _π ∈ Pi d, E2 (c₁ * k) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun π hπ => half_pow_le (h2 π hπ)
      _ = (Nb S ρ y).card * (Pi d).card * E2 (c₁ * k) := by
          rw [sum_const, sum_const]; simp; ring
      _ ≤ _ := by gcongr
  have b3 : ∑ j ∈ univ.filter (fun j => d.cout j = false), ∑ I ∈ parts d,
      (1 / 2 : ℝ) ^ (S0 S y I).card ≤ Fintype.card ι * (parts d).card * E2 (c₁ * k) := by
    calc _ ≤ ∑ _j ∈ univ.filter (fun j => d.cout j = false), ∑ _I ∈ parts d, E2 (c₁ * k) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun I hI => half_pow_le (h1 I hI)
      _ = (univ.filter (fun j => d.cout j = false)).card * (parts d).card * E2 (c₁ * k) := by
          rw [sum_const, sum_const]; simp; ring
      _ ≤ _ := by
          gcongr
          exact_mod_cast card_le_univ _
  -- (P5), (P6)
  have hc0 := c0_pos (ι := ι)
  have b4 : ∑ t ∈ Tri d θ, (1 - c5 d S ρ y t) ^ (Ub S ρ y).card ≤ (Tri d θ).card *
      Real.exp (-(c0 ι * E2 L₁ * ((n - (k + Fintype.card ι) : ℕ) - B))) := by
    calc _ ≤ ∑ _t ∈ Tri d θ,
          Real.exp (-(c0 ι * E2 L₁ * ((n - (k + Fintype.card ι) : ℕ) - B))) :=
          Finset.sum_le_sum fun t ht => one_sub_pow_le (by have := E2_pos L₁; positivity)
            (c5_ge (h4 t ht)) (c5_le_one y t) hUb
      _ = _ := by rw [sum_const]; simp
  have b5 : ∑ w ∈ univ.filter (fun w => w ∉ univ.image ρ), ∑ t ∈ Tri d θ,
      (1 - c5 d S ρ y t / 2) ^ ((Ub S ρ y).card - 1) ≤ n * (Tri d θ).card *
      Real.exp (-(c0 ι * E2 L₁ / 2 * ((n - (k + Fintype.card ι) : ℕ) - B - 1))) := by
    have hU1 : ((n - (k + Fintype.card ι) : ℕ) : ℝ) - B - 1 ≤ (((Ub S ρ y).card - 1 : ℕ) : ℝ) := by
      have : ((Ub S ρ y).card : ℝ) - 1 ≤ (((Ub S ρ y).card - 1 : ℕ) : ℝ) := by
        rcases Nat.eq_zero_or_pos (Ub S ρ y).card with h | h
        · rw [h]; simp
        · rw [Nat.cast_sub h]; simp
      linarith
    calc _ ≤ ∑ _w ∈ univ.filter (fun w => w ∉ univ.image ρ), ∑ _t ∈ Tri d θ,
          Real.exp (-(c0 ι * E2 L₁ / 2 * ((n - (k + Fintype.card ι) : ℕ) - B - 1))) :=
          Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun t ht => one_sub_pow_le
            (by have := E2_pos L₁; positivity) (by linarith [c5_ge (d := d) (h4 t ht)])
            (by have := c5_le_one (d := d) (S := S) (ρ := ρ) y t; linarith) hU1
      _ = (univ.filter (fun w => w ∉ univ.image ρ)).card * (Tri d θ).card *
          Real.exp (-(c0 ι * E2 L₁ / 2 * ((n - (k + Fintype.card ι) : ℕ) - B - 1))) := by
          rw [sum_const, sum_const]; simp; ring
      _ ≤ _ := by
          gcongr
          have := card_le_univ (univ.filter (fun w : Fin n => w ∉ univ.image ρ))
          rw [Fintype.card_fin] at this
          exact_mod_cast this
  -- the labels with `δ ≥ 1`
  have b6 : ∑ v ∈ (Zs S ρ)ᶜ, ∑ KM ∈ BadP d θ,
      2 * (1 / 2 : ℝ) ^ ((SA S y KM.1).card + (NB S ρ y KM.2).card) ≤
      (n - (k + Fintype.card ι) : ℕ) * (BadP d θ).card * (2 * E2 L₂) := by
    calc _ ≤ ∑ _v ∈ (Zs S ρ)ᶜ, ∑ _KM ∈ BadP d θ, 2 * E2 L₂ :=
          Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun KM hKM => by
            have := half_pow_le (m := (SA S y KM.1).card + (NB S ρ y KM.2).card)
              (z := L₂) (by push_cast; exact h5 KM hKM)
            linarith
      _ = _ := by rw [sum_const, sum_const, card_O hv]; simp; ring
  unfold beta Bexpr
  linarith

end Modal.S224
