import Maths.Random.S212LimR2

/-!
# S212: the failure parameters along `n_k`

`parK k`: `κ = ⌊23k/50⌋`, `L = ⌊11k/20⌋`, `L_m = ⌊3k/4⌋ + 1`, `M_b = 2^{⌊109k/200⌋}`,
`T(1,1) = ⌊N/256⌋`, `T(else) = ⌊N 2^{-(k-κ)}/128⌋`, `Λ = 2k`, `s₁ = k/2 - κ`, `s₂ = k/20`,
`μ₀ = N 2^{-(k-κ)}/64`, `N = n_k - k - 2`.

`parOk_eventually`: the hypotheses `ParOk` hold for large `k`;
`eps_eventually`: `ε ≤ 1/16` for large `k`.
-/

namespace Modal.S212

open Finset Modal.Random Real Filter Topology

local notation "β" => Modal.S207.beta

/-- `N = n_k - k - 2`. -/
noncomputable def Nk (k : ℕ) : ℕ := nk k - k - 2

/-- `κ`. -/
def κk (k : ℕ) : ℕ := 23 * k / 50

/-- The candidate counts. -/
noncomputable def Tk (k : ℕ) : Bool → Bool → ℕ := fun h1 h0 =>
  if h1 && h0 then ⌊(Nk k : ℝ) / 256⌋₊ else ⌊(Nk k : ℝ) * (1 / 2) ^ (k - κk k) / 128⌋₊

/-- The parameters. -/
noncomputable def parK (k : ℕ) : Par where
  κ := κk k
  L := 11 * k / 20
  Lm := 3 * k / 4 + 1
  Mb := 2 ^ (109 * k / 200)
  T := Tk k
  Λ := 2 * k
  s1 := (k : ℝ) / 2 - κk k
  s2 := (k : ℝ) / 20
  μ0 := (Nk k : ℝ) / 64 * (1 / 2) ^ (k - κk k)

lemma half_pow_anti {a b : ℕ} (h : a ≤ b) : (1 / 2 : ℝ) ^ b ≤ (1 / 2) ^ a :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

lemma two_pow_half_pow {a b : ℕ} (h : b ≤ a) : (2 : ℝ) ^ b * (1 / 2) ^ a = (1 / 2) ^ (a - b) := by
  rw [show a = (a - b) + b by omega, pow_add, ← mul_assoc, mul_comm _ ((1 / 2 : ℝ) ^ (a - b)),
    mul_assoc, two_pow_mul_half, mul_one, Nat.add_sub_cancel]

lemma κk_le (k : ℕ) : (κk k : ℝ) ≤ 23 * k / 50 := by
  unfold κk
  have := Nat.div_mul_le_self (23 * k) 50
  have : ((23 * k / 50 : ℕ) : ℝ) * 50 ≤ 23 * k := by exact_mod_cast this
  linarith

/-- Basic facts on `N`. -/
lemma Nk_facts {k : ℕ} (hk : 2 ≤ k) :
    (Nk k : ℝ) ≤ nk k ∧ (26 / 5 : ℝ) * k - 3 ≤ Nk k * (1 / 2) ^ k ∧
      (Nk k : ℝ) * (1 / 2) ^ k ≤ 26 / 5 * k + 1 ∧ 4 * (k : ℝ) * 2 ^ k ≤ Nk k := by
  obtain ⟨hn, hnt1, hnt2, hkt⟩ := nk_facts (by omega : 1 ≤ k)
  have hN : ((Nk k : ℕ) : ℝ) = nk k - k - 2 := by
    unfold Nk; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have ht0 : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
  have ht1 : (1 / 2 : ℝ) ^ k ≤ 1 := t_le_one k
  refine ⟨by rw [hN]; linarith, by rw [hN]; nlinarith, by rw [hN]; nlinarith, ?_⟩
  have h5 := nk_ge_nat k
  have : 4 * k * 2 ^ k ≤ nk k - k - 2 := by
    have h2 : 4 ≤ 2 ^ k := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    have h3 : k + 2 ≤ k * 2 ^ k := by nlinarith
    have h4 : 5 * (k * 2 ^ k) ≤ nk k := by rw [← mul_assoc]; exact h5
    rw [show 4 * k * 2 ^ k = 4 * (k * 2 ^ k) by ring]
    omega
  unfold Nk
  exact_mod_cast this

lemma ev_quarter : ∀ᶠ k : ℕ in atTop, (1 / 2 : ℝ) ^ (k / 4) ≤ 1 / 4096 := by
  have h := tend_pow_half_div 0 4 (by norm_num)
  simp only [pow_zero, one_mul] at h
  exact h.eventually (ge_mem_nhds (by norm_num))

lemma pk_ge {L Lm : ℕ} (hL : 4 ≤ L) (κ' : Kd) :
    (1 / 4) * (match κ'.miss with | none => (1 : ℝ) | some _ => (1 / 2) ^ Lm) ≤ pk L Lm κ' := by
  unfold pk
  have hx : (1 / 2 : ℝ) ^ L ≤ 1 / 16 := by
    calc (1 / 2 : ℝ) ^ L ≤ (1 / 2) ^ 4 := half_pow_anti hL
      _ = 1 / 16 := by norm_num
  have hb : (1 / 2 : ℝ) ≤ (1 - (1 / 2) ^ L) ^ 8 := by
    have := one_add_mul_le_pow (a := -((1 / 2 : ℝ) ^ L))
      (by linarith [show (0:ℝ) ≤ (1/2)^L by positivity]) 8
    push_cast at this
    linarith
  have hLm : (0 : ℝ) ≤ (1 / 2) ^ Lm := by positivity
  rcases hm : κ'.miss with _ | m <;> simp only
  · nlinarith
  · nlinarith [mul_le_mul_of_nonneg_left hb hLm]

lemma hp_true_ge {m : ℕ} (hm : 1 ≤ m) : 1 / 2 ≤ hp m true := by
  unfold hp; simp only [if_true]
  have : (1 / 2 : ℝ) ^ m ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ m ≤ (1 / 2) ^ 1 := half_pow_anti hm
      _ = 1 / 2 := by norm_num
  linarith

lemma hp_false_ge {m M : ℕ} (hm : m ≤ M) : (1 / 2 : ℝ) ^ M ≤ hp m false := by
  unfold hp; simp only [Bool.false_eq_true, if_false]; exact half_pow_anti hm

/-- The product `hp A h₁ · hp (k-A) h₀`. -/
lemma hpP_ge {k κ A : ℕ} (hκ : 1 ≤ κ) (hA1 : κ ≤ A) (hA2 : κ ≤ k - A) (hAk : A ≤ k)
    (h1 h0 : Bool) (hh : h1 = true ∨ h0 = true) :
    (if h1 && h0 then (1 / 4 : ℝ) else 1 / 2 * (1 / 2) ^ (k - κ)) ≤ hp A h1 * hp (k - A) h0 := by
  have ha : 1 ≤ A := le_trans hκ hA1
  have hb : 1 ≤ k - A := le_trans hκ hA2
  have hc : A ≤ k - κ := by omega
  have hd : k - A ≤ k - κ := by omega
  rcases h1 <;> rcases h0
  · simp at hh
  · simp only [Bool.false_and, Bool.false_eq_true, if_false]
    have e1 := hp_false_ge (M := k - κ) hc
    have e2 := hp_true_ge hb
    have : (0 : ℝ) ≤ (1 / 2) ^ (k - κ) := by positivity
    nlinarith
  · simp only [Bool.and_false, Bool.false_eq_true, if_false]
    have e1 := hp_true_ge ha
    have e2 := hp_false_ge (M := k - κ) hd
    have : (0 : ℝ) ≤ (1 / 2) ^ (k - κ) := by positivity
    nlinarith
  · simp only [Bool.and_self, if_true]
    have e1 := hp_true_ge ha
    have e2 := hp_true_ge hb
    nlinarith

/-- Facts used by the three parameter lemmas. -/
lemma par_facts {k : ℕ} (hk : 40 ≤ k) :
    (4 * (k : ℝ) * 2 ^ k ≤ Nk k) ∧ (4 * (k : ℝ) * 2 ^ κk k ≤ Nk k * (1 / 2) ^ (k - κk k)) ∧
      18 ≤ κk k ∧ κk k ≤ k ∧ (2 : ℝ) ^ 18 ≤ 2 ^ κk k ∧ (2 : ℝ) ^ 40 ≤ 2 ^ k := by
  obtain ⟨-, -, -, hN4⟩ := Nk_facts (by omega : 2 ≤ k)
  have hκk : κk k ≤ k := by unfold κk; omega
  have hκ3 : 18 ≤ κk k := by unfold κk; omega
  refine ⟨hN4, ?_, hκ3, hκk, pow_le_pow_right₀ (by norm_num) hκ3,
    pow_le_pow_right₀ (by norm_num) hk⟩
  have e : (2 : ℝ) ^ k * (1 / 2) ^ (k - κk k) = 2 ^ κk k := by
    calc (2 : ℝ) ^ k * (1 / 2) ^ (k - κk k)
        = 2 ^ (k - κk k) * 2 ^ κk k * (1 / 2) ^ (k - κk k) := by
          rw [← pow_add, Nat.sub_add_cancel hκk]
      _ = 2 ^ κk k * (2 ^ (k - κk k) * (1 / 2) ^ (k - κk k)) := by ring
      _ = 2 ^ κk k := by rw [two_pow_mul_half, mul_one]
  have := mul_le_mul_of_nonneg_right hN4 (show (0 : ℝ) ≤ (1 / 2) ^ (k - κk k) by positivity)
  calc 4 * (k : ℝ) * 2 ^ κk k = 4 * k * 2 ^ k * (1 / 2) ^ (k - κk k) := by
        rw [mul_assoc _ ((2:ℝ)^k), e]
    _ ≤ _ := this

lemma parOk_hμ {k : ℕ} (hk : 40 ≤ k) : ∀ A : ℕ, κk k ≤ A → κk k ≤ k - A → A ≤ k →
    ∀ h1 h0 : Bool, (h1 = true ∨ h0 = true) →
    (Nk k : ℝ) / 64 * (1 / 2) ^ (k - κk k) ≤
      Nk k * ((1 / 2) ^ 3 * hp A h1 * hp (k - A) h0 * (1 / 2) ^ 1 / β k) := by
  intro A hA1 hA2 hAk h1 h0 hh
  obtain ⟨-, -, hκ3, -, -, -⟩ := par_facts hk
  have hβ := beta_pos' k
  have hβ1 := beta_le_one' k
  have hP := hpP_ge (k := k) (κ := κk k) (A := A) (by omega) hA1 hA2 hAk h1 h0 hh
  have hP' : 1 / 4 * (1 / 2 : ℝ) ^ (k - κk k) ≤ hp A h1 * hp (k - A) h0 := by
    refine le_trans ?_ hP
    have h4 : (1 / 2 : ℝ) ^ (k - κk k) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h5 : (0 : ℝ) ≤ (1 / 2) ^ (k - κk k) := by positivity
    split_ifs <;> nlinarith
  have hN0 : (0 : ℝ) ≤ Nk k := Nat.cast_nonneg _
  have ha := hp_nonneg A h1
  have hb := hp_nonneg (k - A) h0
  have e : (1 / 2 : ℝ) ^ 3 * hp A h1 * hp (k - A) h0 * (1 / 2) ^ 1 / β k =
      (hp A h1 * hp (k - A) h0) / 16 / β k := by ring
  rw [e]
  have hd : (hp A h1 * hp (k - A) h0) / 16 ≤ (hp A h1 * hp (k - A) h0) / 16 / β k :=
    le_div_self (by positivity) hβ hβ1
  calc (Nk k : ℝ) / 64 * (1 / 2) ^ (k - κk k) = Nk k * (1 / 4 * (1 / 2) ^ (k - κk k) / 16) := by
        ring
    _ ≤ Nk k * ((hp A h1 * hp (k - A) h0) / 16) :=
        mul_le_mul_of_nonneg_left (by linarith) hN0
    _ ≤ _ := mul_le_mul_of_nonneg_left hd hN0

lemma parOk_hT {k : ℕ} (hk : 40 ≤ k) : ∀ A : ℕ, κk k ≤ A → κk k ≤ k - A → A ≤ k →
    ∀ h1 h0 : Bool, (h1 = true ∨ h0 = true) →
    (Tk k h1 h0 : ℝ) + 1 ≤
      Nk k * ((1 / 2) ^ 3 * hp A h1 * hp (k - A) h0 * (1 / 2) ^ 1 / β k) / 2 := by
  intro A hA1 hA2 hAk h1 h0 hh
  obtain ⟨hN4, hNκ, hκ3, -, h2κ, h2k40⟩ := par_facts hk
  have hβ := beta_pos' k
  have hβ1 := beta_le_one' k
  have hP := hpP_ge (k := k) (κ := κk k) (A := A) (by omega) hA1 hA2 hAk h1 h0 hh
  have hN0 : (0 : ℝ) ≤ Nk k := Nat.cast_nonneg _
  have ha := hp_nonneg A h1
  have hb := hp_nonneg (k - A) h0
  have hR : (Nk k : ℝ) * (hp A h1 * hp (k - A) h0) / 32 ≤
      Nk k * ((1 / 2) ^ 3 * hp A h1 * hp (k - A) h0 * (1 / 2) ^ 1 / β k) / 2 := by
    have e : (1 / 2 : ℝ) ^ 3 * hp A h1 * hp (k - A) h0 * (1 / 2) ^ 1 / β k =
        (hp A h1 * hp (k - A) h0) / 16 / β k := by ring
    rw [e]
    have hd : (hp A h1 * hp (k - A) h0) / 16 ≤ (hp A h1 * hp (k - A) h0) / 16 / β k :=
      le_div_self (by positivity) hβ hβ1
    have := mul_le_mul_of_nonneg_left hd hN0
    linarith
  refine le_trans ?_ hR
  have hk0 : (40 : ℝ) ≤ k := by exact_mod_cast hk
  unfold Tk
  split_ifs at hP ⊢ with hc
  · have hfl := Nat.floor_le (show (0 : ℝ) ≤ (Nk k : ℝ) / 256 by positivity)
    have : (256 : ℝ) ≤ Nk k := by nlinarith
    have := mul_le_mul_of_nonneg_left hP hN0
    nlinarith
  · have hX : (0 : ℝ) ≤ (Nk k : ℝ) * (1 / 2) ^ (k - κk k) / 128 := by positivity
    have hfl := Nat.floor_le hX
    have : (128 : ℝ) ≤ Nk k * (1 / 2) ^ (k - κk k) := by nlinarith
    have := mul_le_mul_of_nonneg_left hP hN0
    nlinarith

lemma parOk_hΛ {k : ℕ} (hk : 40 ≤ k) (hq : (1 / 2 : ℝ) ^ (k / 4) ≤ 1 / 4096) :
    ∀ κ' : Kd, 2 * (k : ℝ) ≤ pk (11 * k / 20) (3 * k / 4 + 1) κ' * (Tk k κ'.h1 κ'.h0 : ℝ) := by
  intro κ'
  obtain ⟨hN4, hNκ, hκ3, -, h2κ, h2k40⟩ := par_facts hk
  have hk0 : (40 : ℝ) ≤ k := by exact_mod_cast hk
  have hpk := pk_ge (L := 11 * k / 20) (Lm := 3 * k / 4 + 1) (by omega) κ'
  have hT11 : (Nk k : ℝ) / 256 - 1 ≤ ⌊(Nk k : ℝ) / 256⌋₊ := by
    have := Nat.lt_floor_add_one ((Nk k : ℝ) / 256); linarith
  have hT10 : (Nk k : ℝ) * (1 / 2) ^ (k - κk k) / 128 - 1 ≤
      ⌊(Nk k : ℝ) * (1 / 2) ^ (k - κk k) / 128⌋₊ := by
    have := Nat.lt_floor_add_one ((Nk k : ℝ) * (1 / 2) ^ (k - κk k) / 128); linarith
  have hpk0 := pk_nonneg (11 * k / 20) (3 * k / 4 + 1) κ'
  push_cast
  rcases κ' with _ | _ | m
  · simp only [Kd.miss] at hpk
    simp only [Tk, Kd.h1, Kd.h0, Bool.and_false, Bool.false_eq_true, if_false]
    have : (2 * k : ℝ) ≤ 1 / 4 * ((Nk k : ℝ) * (1 / 2) ^ (k - κk k) / 128 - 1) := by nlinarith
    have h0 : (0 : ℝ) ≤ (Nk k : ℝ) * (1 / 2) ^ (k - κk k) / 128 - 1 := by nlinarith
    nlinarith
  · simp only [Kd.miss] at hpk
    simp only [Tk, Kd.h1, Kd.h0, Bool.false_and, Bool.false_eq_true, if_false]
    have : (2 * k : ℝ) ≤ 1 / 4 * ((Nk k : ℝ) * (1 / 2) ^ (k - κk k) / 128 - 1) := by nlinarith
    have h0 : (0 : ℝ) ≤ (Nk k : ℝ) * (1 / 2) ^ (k - κk k) / 128 - 1 := by nlinarith
    nlinarith
  · simp only [Tk, Kd.h1, Kd.h0, Bool.and_self, if_true]
    have h0 : (0 : ℝ) ≤ (Nk k : ℝ) / 256 - 1 := by nlinarith
    rcases m with _ | m
    · simp only [Kd.miss] at hpk
      have : (2 * k : ℝ) ≤ 1 / 4 * ((Nk k : ℝ) / 256 - 1) := by nlinarith
      nlinarith
    · simp only [Kd.miss] at hpk
      have hq' : (4096 : ℝ) ≤ 2 ^ (k / 4) := by
        have h := two_pow_mul_half (k / 4)
        have : (0 : ℝ) < (1 / 2) ^ (k / 4) := by positivity
        nlinarith
      have h2 : (2 : ℝ) ^ (3 * k / 4 + 1) * 2 ^ (k / 4) ≤ 2 ^ k * 2 := by
        rw [← pow_add, ← pow_succ]; exact pow_le_pow_right₀ (by norm_num) (by omega)
      have hc : (1 / 2 : ℝ) ^ (3 * k / 4 + 1) * 2 ^ (3 * k / 4 + 1) = 1 := by
        rw [← mul_pow]; norm_num
      have hpos : (0 : ℝ) ≤ (1 / 2) ^ (3 * k / 4 + 1) := by positivity
      have hX : 8192 * (k : ℝ) ≤ (1 / 2) ^ (3 * k / 4 + 1) * Nk k := by
        have h1 : 4 * (k : ℝ) * 2 ^ k * (1 / 2) ^ (3 * k / 4 + 1) ≤
            Nk k * (1 / 2) ^ (3 * k / 4 + 1) := mul_le_mul_of_nonneg_right hN4 hpos
        have h3 : 2048 * ((1 / 2 : ℝ) ^ (3 * k / 4 + 1) * 2 ^ (3 * k / 4 + 1)) ≤
            2 ^ k * (1 / 2) ^ (3 * k / 4 + 1) := by
          have := mul_le_mul_of_nonneg_right h2 hpos
          nlinarith
        rw [hc] at h3
        nlinarith
      have h1 : (1 / 2 : ℝ) ^ (3 * k / 4 + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have : (2 * k : ℝ) ≤ 1 / 4 * (1 / 2) ^ (3 * k / 4 + 1) * ((Nk k : ℝ) / 256 - 1) := by
        nlinarith
      nlinarith

lemma par_hL {k : ℕ} (hk : 40 ≤ k) :
    ((11 * k / 20 : ℕ) : ℝ) + k / 20 ≤
      Nk k * ((1 / 2) ^ (k + 3) * (1 - (1 / 2) ^ k) / β k) := by
  obtain ⟨-, hN2, -, -⟩ := Nk_facts (by omega : 2 ≤ k)
  have hk0 : (40 : ℝ) ≤ k := by exact_mod_cast hk
  have hβ := beta_pos' k
  have hβ1 := beta_le_one' k
  have ht1000 : (1 / 2 : ℝ) ^ k ≤ 1 / 1000 := by
    calc (1 / 2 : ℝ) ^ k ≤ (1 / 2) ^ 10 := half_pow_anti (by omega)
      _ ≤ 1 / 1000 := by norm_num
  have ht0 : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
  have hL : ((11 * k / 20 : ℕ) : ℝ) ≤ 11 * k / 20 := by
    have := Nat.div_mul_le_self (11 * k) 20
    have : ((11 * k / 20 : ℕ) : ℝ) * 20 ≤ 11 * k := by exact_mod_cast this
    linarith
  have e : (1 / 2 : ℝ) ^ (k + 3) = (1 / 2) ^ k / 8 := by rw [pow_add]; ring
  rw [e]
  have h1t : 0 ≤ (1 / 2 : ℝ) ^ k / 8 * (1 - (1 / 2) ^ k) := by nlinarith
  have hdiv : (Nk k : ℝ) * ((1 / 2) ^ k / 8 * (1 - (1 / 2) ^ k)) ≤
      Nk k * ((1 / 2) ^ k / 8 * (1 - (1 / 2) ^ k) / β k) :=
    mul_le_mul_of_nonneg_left (le_div_self h1t hβ hβ1) (Nat.cast_nonneg _)
  have : (Nk k : ℝ) * ((1 / 2) ^ k / 8 * (1 - (1 / 2) ^ k)) =
      (Nk k * (1 / 2) ^ k) * (1 - (1 / 2) ^ k) / 8 := by ring
  rw [this] at hdiv
  nlinarith

lemma par_hLm {k : ℕ} (hk : 40 ≤ k) :
    (Nk k : ℝ) * ((1 / 2) ^ (k + 3) / β k) + k / 20 ≤ ((3 * k / 4 + 1 : ℕ) : ℝ) := by
  obtain ⟨-, -, hN3, -⟩ := Nk_facts (by omega : 2 ≤ k)
  have hk0 : (40 : ℝ) ≤ k := by exact_mod_cast hk
  have hβ := beta_pos' k
  have ht1000 : (1 / 2 : ℝ) ^ k ≤ 1 / 1000 := by
    calc (1 / 2 : ℝ) ^ k ≤ (1 / 2) ^ 10 := half_pow_anti (by omega)
      _ ≤ 1 / 1000 := by norm_num
  have ht0 : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
  have hLm : (3 * k / 4 : ℝ) - 3 / 4 ≤ ((3 * k / 4 : ℕ) : ℝ) := by
    have : 3 * k ≤ 4 * (3 * k / 4) + 3 := by omega
    have : (3 * k : ℝ) ≤ 4 * ((3 * k / 4 : ℕ) : ℝ) + 3 := by exact_mod_cast this
    linarith
  have e : (1 / 2 : ℝ) ^ (k + 3) = (1 / 2) ^ k / 8 := by rw [pow_add]; ring
  rw [e]
  have hβt : 1 - (1 / 2 : ℝ) ^ k / 2 ≤ β k := by rw [beta_eq]
  have hinv : 1 / β k ≤ 1 + (1 / 2) ^ k := by
    rw [div_le_iff₀ hβ]; nlinarith
  have hX : (Nk k : ℝ) * ((1 / 2) ^ k / 8 / β k) ≤ (26 / 5 * k + 1) / 8 * (1 + (1 / 2) ^ k) := by
    have : (Nk k : ℝ) * ((1 / 2) ^ k / 8 / β k) = Nk k * (1 / 2) ^ k / 8 * (1 / β k) := by ring
    rw [this]
    have h0 : (0 : ℝ) ≤ Nk k * (1 / 2) ^ k / 8 := by positivity
    calc (Nk k : ℝ) * (1 / 2) ^ k / 8 * (1 / β k) ≤ Nk k * (1 / 2) ^ k / 8 * (1 + (1 / 2) ^ k) := by
          gcongr
      _ ≤ _ := by gcongr
  have hkt : (26 / 5 * (k : ℝ) + 1) * (1 / 2) ^ k ≤ (26 / 5 * k + 1) * (1 / 1000) :=
    mul_le_mul_of_nonneg_left ht1000 (by positivity)
  push_cast
  linarith

/-- **The hypotheses on the parameters** hold for large `k`. -/
theorem parOk_eventually : ∀ᶠ k : ℕ in atTop, ParOk (nk k) k (Nk k) (parK k) := by
  filter_upwards [eventually_ge_atTop 40, ev_quarter] with k hk hq
  have hk0 : (40 : ℝ) ≤ k := by exact_mod_cast hk
  have hκ1 := κk_le k
  obtain ⟨hN4, -, -, -, -, -⟩ := par_facts hk
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (0 : ℝ) < k / 2 - κk k; linarith
  · show (κk k : ℝ) + ((k : ℝ) / 2 - κk k) ≤ k / 2; linarith
  · show (0 : ℝ) < k / 20; linarith
  · exact par_hL hk
  · exact par_hLm hk
  · show 0 < 2 ^ (109 * k / 200); positivity
  · show (0 : ℝ) < Nk k / 64 * (1 / 2) ^ (k - κk k)
    have : (0 : ℝ) < Nk k := lt_of_lt_of_le (by positivity) hN4
    positivity
  · exact parOk_hμ hk
  · exact parOk_hT hk
  · exact parOk_hΛ hk hq

end Modal.S212
