import Maths.Random.S073Asym
import Maths.Random.S147Part

/-!
# S147, part 3: the second moment of Theorem 73 with another failure event

`s147_reduction` and `s147_det` are `s073_reduction` and `s073_det`
(`Maths/Random/S073Sum.lean`, `Maths/Random/S073Asym.lean`) with the failure event `s073Fail`
replaced by any event `F` whose probability given `Q_ω` is at most `ε` (the proofs are copied;
only the treatment of the failure event changes). The second moment of Theorem 73 is used
unchanged (`s073_second_moment`, `s073_EY_ge`): at one `n` in the window,
`Pr(no good configuration) ≤ (1 + 7δ/5)/(1 - ε)² - 1`.
-/

namespace Modal.Random

open Finset

section Reduction

variable {n : ℕ} {W : Finset ℕ} {k : ℕ} {b ℓ : Bool}

open Classical in
/-- **The second-moment reduction** (`s073_reduction` with any failure event `F`). -/
theorem s147_reduction
    (F : Finset (Fin n) → Finset (Fin n) → Fin n → (Fin n × Fin n → Bool) → Prop)
    (M : (Fin n × Fin n → Bool) → Prop)
    (hM : ∀ x S D v, s073Valid W k S D v → s073Q b ℓ S D v x → ¬ F S D v x → M x)
    {ε : ℝ} (hε : ε < 1)
    (hbad : ∀ (S D : Finset (Fin n)) (v : Fin n), s073Valid W k S D v →
      pr (1 / 2 : ℝ) (fun x => s073Q b ℓ S D v x ∧ F S D v x) ≤
        ε * pr (1 / 2 : ℝ) (s073Q b ℓ S D v))
    (hpos : 0 < s073EY b ℓ W n k) :
    pr (1 / 2 : ℝ) (fun x => ¬ M x) ≤
      s073EY2 b ℓ W n k / ((1 - ε) ^ 2 * s073EY b ℓ W n k ^ 2) - 1 := by
  set EY := s073EY b ℓ W n k with hEYdef
  let Z : (Fin n × Fin n → Bool) → ℝ := fun x =>
    s073Sum (n := n) W k (fun S D v =>
      if (s073Q b ℓ S D v x ∧ ¬ F S D v x) then (1 : ℝ) else 0)
  let Y : (Fin n × Fin n → Bool) → ℝ := fun x =>
    s073Sum (n := n) W k (fun S D v => if s073Q b ℓ S D v x then (1 : ℝ) else 0)
  have hZ0 : ∀ x, 0 ≤ Z x := fun x => s073Sum_nonneg fun S D v _ => by
    split_ifs <;> norm_num
  have hZY : ∀ x, Z x ≤ Y x := fun x => s073Sum_le fun S D v _ => by
    by_cases h1 : s073Q b ℓ S D v x <;> by_cases h2 : F S D v x <;> simp [h1, h2]
  have hEZ : ex (1 / 2 : ℝ) Z = s073Sum (n := n) W k (fun S D v =>
      pr (1 / 2 : ℝ) (fun x => s073Q b ℓ S D v x ∧ ¬ F S D v x)) := by
    simp only [Z]; rw [s073_ex_sum]
    simp only [s055_ex_ind]
  have hEZ' : (1 - ε) * EY ≤ ex (1 / 2 : ℝ) Z := by
    rw [hEZ, hEYdef, s073EY, s073Sum_mul_left]
    refine s073Sum_le fun S D v hv => ?_
    have h1 := pr_and_add_or (p := (1 / 2 : ℝ))
      (fun x => s073Q b ℓ S D v x ∧ ¬ F S D v x)
      (fun x => s073Q b ℓ S D v x ∧ F S D v x)
    have h2 : pr (1 / 2 : ℝ) (fun x => (s073Q b ℓ S D v x ∧ ¬ F S D v x) ∧
        s073Q b ℓ S D v x ∧ F S D v x) = 0 :=
      (pr_congr fun x => by tauto).trans pr_false
    have h3 : pr (1 / 2 : ℝ) (fun x => (s073Q b ℓ S D v x ∧ ¬ F S D v x) ∨
        s073Q b ℓ S D v x ∧ F S D v x) = pr (1 / 2 : ℝ) (s073Q b ℓ S D v) :=
      pr_congr fun x => by by_cases h : F S D v x <;> simp [h]
    have := hbad S D v hv
    linarith
  have hEY2 : ex (1 / 2 : ℝ) (fun x => Y x ^ 2) = s073EY2 b ℓ W n k := by
    have : ∀ x, Y x ^ 2 = s073Sum (n := n) W k (fun S D v => s073Sum (n := n) W k (fun S' D' v' =>
        if (s073Q b ℓ S D v x ∧ s073Q b ℓ S' D' v' x) then (1 : ℝ) else 0)) := by
      intro x
      simp only [Y, sq]
      rw [s073Sum_mul_right]
      congr 1; funext S D v
      rw [s073Sum_mul_left]
      congr 1; funext S' D' v'
      by_cases h1 : s073Q b ℓ S D v x <;> by_cases h2 : s073Q b ℓ S' D' v' x <;> simp [h1, h2]
    simp only [this]
    rw [s073_ex_sum]
    unfold s073EY2
    congr 1; funext S D v
    rw [s073_ex_sum]
    simp only [s055_ex_ind]
  have hW2 : ex (1 / 2 : ℝ) (fun x => Z x ^ 2) ≤ ex (1 / 2 : ℝ) (fun x => Y x ^ 2) :=
    s055_ex_mono (by norm_num) (by norm_num) fun x => pow_le_pow_left₀ (hZ0 x) (hZY x) 2
  have h1ε : 0 < 1 - ε := by linarith
  have hEZpos : 0 < ex (1 / 2 : ℝ) Z := lt_of_lt_of_le (mul_pos h1ε hpos) hEZ'
  have hmain := pr_eq_zero_le (by norm_num) (by norm_num) Z hEZpos
  have hsub : pr (1 / 2 : ℝ) (fun x => ¬ M x) ≤ pr (1 / 2 : ℝ) (fun x => Z x = 0) := by
    refine pr_mono (by norm_num) (by norm_num) fun x hx => ?_
    refine le_antisymm ?_ (hZ0 x)
    simp only [Z, s073Sum]
    refine le_of_eq (Finset.sum_eq_zero fun d hd => Finset.sum_eq_zero fun S hS =>
      Finset.sum_eq_zero fun D hD => Finset.sum_eq_zero fun v hv => ?_)
    split_ifs with h
    · exact absurd (hM x S D v (s073_valid_of hd hS hD hv) h.1 h.2) hx
    · rfl
  refine hsub.trans (hmain.trans ?_)
  rw [← hEY2]
  have hden : ((1 - ε) * EY) ^ 2 ≤ ex (1 / 2 : ℝ) Z ^ 2 :=
    pow_le_pow_left₀ (by positivity) hEZ' 2
  have hnum0 : 0 ≤ ex (1 / 2 : ℝ) (fun x => Z x ^ 2) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (wt_nonneg (by norm_num) (by norm_num) x)
      (sq_nonneg _)
  have : ex (1 / 2 : ℝ) (fun x => Z x ^ 2) / ex (1 / 2 : ℝ) Z ^ 2 ≤
      ex (1 / 2 : ℝ) (fun x => Y x ^ 2) / ((1 - ε) ^ 2 * EY ^ 2) := by
    rw [← mul_pow]
    exact div_le_div₀ (hnum0.trans hW2) hW2 (by positivity) hden
  linarith

end Reduction

end Modal.Random

namespace Modal.Random

open Finset Real

/-- The last real inequality, with `ε`. -/
lemma s147_final_ineq {EY EY2 P B δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 10) (hε : ε < 1)
    (hEY : 2 / δ ≤ EY) (h2m : EY2 ≤ EY * (P * EY + B)) (hP : P ≤ 1 + 2 * δ / 5) (hB : B ≤ 2) :
    EY2 / ((1 - ε) ^ 2 * EY ^ 2) - 1 ≤ (1 + 7 * δ / 5) / (1 - ε) ^ 2 - 1 := by
  have hEY0 : 0 < EY := lt_of_lt_of_le (by positivity) hEY
  have hδEY : 2 ≤ δ * EY := by
    rw [div_le_iff₀ hδ0] at hEY; linarith
  have hBEY : B * EY ≤ δ * EY ^ 2 := by nlinarith
  have hnum : EY2 ≤ (1 + 7 * δ / 5) * EY ^ 2 := by nlinarith
  have h1 : 0 < (1 - ε) ^ 2 := by have : 0 < 1 - ε := by linarith
                                  positivity
  have hE2 : 0 < EY ^ 2 := by positivity
  rw [sub_le_sub_iff_right, div_le_div_iff₀ (by positivity) h1]
  have : EY2 * (1 - ε) ^ 2 ≤ (1 + 7 * δ / 5) * EY ^ 2 * (1 - ε) ^ 2 :=
    mul_le_mul_of_nonneg_right hnum h1.le
  nlinarith

-- a long proof with many abbreviations needs more than the default heartbeats
set_option maxHeartbeats 2000000 in
/-- **The estimate at one `n`** (`s073_det` with any failure event `F` of relative probability
at most `ε`). -/
theorem s147_det {n k : ℕ} {K δ : ℝ} (hK : 0 < K) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 10)
    (hn : 1 ≤ n) (hL64 : 64 ≤ s059L n) (hLK : K ^ 2 ≤ s059L n)
    (hlog : Real.logb 2 (3 * s059L n) ≤ Real.sqrt (s059L n) / 2)
    (hσ : s059L n ^ 4 / Real.sqrt n ≤ δ / 1000)
    (hexp : s059L n * Real.exp (-(s059L n / 4)) ≤ δ / 4)
    (hg2 : 2 / δ ≤ (s073g n : ℝ) * Real.exp (-(2 * (K + 3) ^ 2 + 5)))
    (hk : |(n : ℝ) / 2 ^ k - 2 * s059L n| ≤ K * Real.sqrt (s059L n))
    (b ℓ : Bool)
    (F : Finset (Fin n) → Finset (Fin n) → Fin n → (Fin n × Fin n → Bool) → Prop)
    (Mo : (Fin n × Fin n → Bool) → Prop)
    (hM : ∀ x S D v, s073Valid (s073W n) k S D v → s073Q b ℓ S D v x → ¬ F S D v x → Mo x)
    {ε : ℝ} (hε : ε < 1)
    (hbad : ∀ (S D : Finset (Fin n)) (v : Fin n), s073Valid (s073W n) k S D v →
      pr (1 / 2 : ℝ) (fun x => s073Q b ℓ S D v x ∧ F S D v x) ≤
        ε * pr (1 / 2 : ℝ) (s073Q b ℓ S D v)) :
    pr (1 / 2 : ℝ) (fun x => ¬ Mo x) ≤ (1 + 7 * δ / 5) / (1 - ε) ^ 2 - 1 := by
  obtain ⟨hLU, hU3, hkL, hkL2, hk1, ht⟩ := s073_kfacts hn hK hL64 hLK hlog hk
  set L := s059L n with hLdef
  set U := (n : ℝ) / 2 ^ k with hUdef
  set σ := δ / 1000 with hσdef
  have hL1 : 1 ≤ L := by linarith
  obtain ⟨hσa, hσb, hσc⟩ := s073_L2_le hn hL1 hσ
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : Real.sqrt L ^ 2 = L := Real.sq_sqrt (by linarith)
  have hsL : 8 ≤ Real.sqrt L := by
    rw [show (8 : ℝ) = Real.sqrt 64 by rw [show (64 : ℝ) = 8 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hL64
  have hsL2 : Real.sqrt L ≤ L / 8 := by nlinarith
  have hLn : L ^ 2 / n ≤ 1 / 100 := by
    have : σ ≤ 1 / 10000 := by rw [hσdef]; linarith
    linarith
  have hLn' : L ≤ n / 100 := by
    have h : L ^ 2 ≤ n / 100 := by rw [div_le_iff₀ hn0] at hLn; linarith
    nlinarith
  -- the window
  set g := s073g n with hgdef
  set a := s073a n with hadef
  have hg0 : 1 ≤ g := by
    by_contra h0
    have : g = 0 := by omega
    rw [this] at hg2
    simp at hg2
    have : 0 < 2 / δ := by positivity
    linarith
  have hgL : (g : ℝ) ≤ Real.sqrt L / 2 := Nat.floor_le (by positivity)
  have ha1 : L + g + 1 ≤ (a : ℝ) := by
    rw [hadef, s073a]; push_cast
    have := Nat.le_ceil L
    linarith
  have ha2 : (a : ℝ) ≤ L + g + 2 := by
    rw [hadef, s073a]; push_cast
    have := Nat.ceil_lt_add_one (show 0 ≤ L by linarith)
    linarith
  have hWd : ∀ d ∈ s073W n, L + 1 ≤ d ∧ (d : ℝ) ≤ L + Real.sqrt L + 2 := by
    intro d hd
    rw [s073W, Finset.mem_Ico] at hd
    have h1 : (a : ℝ) ≤ d := by exact_mod_cast hd.1
    have h2 : (d : ℝ) + 1 ≤ a + g := by exact_mod_cast hd.2
    constructor <;> linarith
  have hWcard : (s073W n).card = g := by rw [s073W, Nat.card_Ico]; omega
  set M := s073M n k with hMdef
  have hM3 : (M : ℝ) ≤ 3 * L := by
    rw [hMdef, s073M]; push_cast; linarith
  have h2M : 2 * M ≤ n := by
    have : ((2 * M : ℕ) : ℝ) ≤ n := by push_cast; linarith
    exact_mod_cast this
  have hWM : ∀ d ∈ s073W n, k + d ≤ M := by
    intro d hd
    rw [s073W, Finset.mem_Ico] at hd
    rw [hMdef, s073M]; omega
  set i₀ := k / 2 with hi₀def
  have hi₀a : 2 * i₀ ≤ k := by omega
  have hi₀b : k ≤ 2 * i₀ + 1 := by omega
  -- `2^k ≤ n`
  have h2k : (2 : ℝ) ^ k ≤ n := by
    have : (2 : ℝ) ^ k = n / U := by rw [hUdef]; field_simp
    rw [this, div_le_iff₀ (by linarith)]
    nlinarith
  have hρ := s073_rho_le hn hi₀a h2k
  have hsn1 : 1 ≤ Real.sqrt n := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hsn0 : 0 < Real.sqrt n := by linarith
  -- `Γ_K`
  have hkn : k ≤ n := by
    have : (k : ℝ) ≤ n := by linarith
    exact_mod_cast this
  set ΓK := (((n : ℝ) + 2 ^ (i₀ + 2) * M) / ((n + 1 - k : ℕ) : ℝ)) ^ k with hΓK
  have hΓKc : ((n : ℝ) + 2 ^ (i₀ + 2) * M) ^ k / (k.factorial : ℝ) ≤ ΓK * (n.choose k : ℝ) :=
    s073_choose_ratio hkn (by positivity)
  have hYK : ((n + 1 - k : ℕ) : ℝ) = n + 1 - k := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hΓKb : ΓK ≤ 1 + 2 * (26 * σ) := by
    refine s073_gamma hkn ?_ ?_ (by linarith only [hσdef, hδ1])
    · rw [hYK]; have : (0 : ℝ) ≤ 2 ^ (i₀ + 2) * M := by positivity
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      linarith
    · rw [hYK]
      have hY : (n : ℝ) / 2 ≤ n + 1 - k := by linarith
      have hY0 : 0 < (n : ℝ) + 1 - k := by linarith
      have hX : (n : ℝ) + 2 ^ (i₀ + 2) * M - (n + 1 - k) ≤ 12 * L * Real.sqrt n + L := by
        have : (2 : ℝ) ^ (i₀ + 2) * M ≤ 4 * Real.sqrt n * (3 * L) := by
          have : (0 : ℝ) ≤ M := Nat.cast_nonneg _
          gcongr
        linarith
      have hX0 : 0 ≤ (n : ℝ) + 2 ^ (i₀ + 2) * M - (n + 1 - k) := by
        have : (0 : ℝ) ≤ 2 ^ (i₀ + 2) * M := by positivity
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
        linarith
      calc (k : ℝ) * (((n : ℝ) + 2 ^ (i₀ + 2) * M - (n + 1 - k)) / (n + 1 - k))
          ≤ L * ((12 * L * Real.sqrt n + L) / (n / 2)) := by
            have : 0 ≤ ((n : ℝ) + 2 ^ (i₀ + 2) * M - (n + 1 - k)) / (n + 1 - k) := by positivity
            gcongr
          _ = 24 * (L ^ 2 * (Real.sqrt n / n)) + 2 * (L ^ 2 / n) := by field_simp; ring
          _ = 24 * (L ^ 2 / Real.sqrt n) + 2 * (L ^ 2 / n) := by
            rw [show Real.sqrt n / n = 1 / Real.sqrt n by
              rw [div_eq_div_iff hn0.ne' hsn0.ne', one_mul, Real.mul_self_sqrt hn0.le]]
            ring
          _ ≤ 26 * σ := by linarith
  -- `Γ_D`
  set dm := a + g with hdm
  have hdmL : (dm : ℝ) ≤ 2 * L := by rw [hdm]; push_cast; linarith
  have hdmn : dm ≤ n - k := by
    have : ((dm + k : ℕ) : ℝ) ≤ n := by push_cast; linarith
    have : dm + k ≤ n := by exact_mod_cast this
    omega
  set ΓD := ((((n - k : ℕ) : ℝ) + 2 ^ (i₀ + 2) * M) / ((n - k + 1 - dm : ℕ) : ℝ)) ^ dm
    with hΓD
  have hYD : ((n - k + 1 - dm : ℕ) : ℝ) = n - k + 1 - dm := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_sub hkn]; push_cast; ring
  have hNk : (((n - k : ℕ) : ℝ)) = n - k := Nat.cast_sub hkn
  have hXD : ((n - k + 1 - dm : ℕ) : ℝ) ≤ ((n - k : ℕ) : ℝ) + 2 ^ (i₀ + 2) * M := by
    rw [hYD, hNk]
    have h4 : (4 : ℝ) ≤ 2 ^ (i₀ + 2) := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (i₀ + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hM1 : (1 : ℝ) ≤ M := by
      have : 1 ≤ M := by rw [hMdef, s073M]; omega
      exact_mod_cast this
    have h4M : (4 : ℝ) * 1 ≤ 2 ^ (i₀ + 2) * M := mul_le_mul h4 hM1 (by norm_num) (by positivity)
    have : (0 : ℝ) ≤ dm := Nat.cast_nonneg _
    linarith only [h4M, this]
  have hΓDc : ∀ d ∈ s073W n, (((n - k : ℕ) : ℝ) + 2 ^ (i₀ + 2) * M) ^ d / (d.factorial : ℝ) ≤
      ΓD * ((n - k).choose d : ℝ) := by
    intro d hd
    have hddm : d ≤ dm := by rw [s073W, Finset.mem_Ico] at hd; omega
    refine (s073_choose_ratio (hddm.trans hdmn) (by positivity)).trans ?_
    exact mul_le_mul_of_nonneg_right (s073_gamma_mono hddm hdmn hXD) (by positivity)
  have hΓD0 : 0 ≤ ΓD := by
    rw [hΓD]
    have : (0 : ℝ) < ((n - k + 1 - dm : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - k + 1 - dm)
    positivity
  have hΓDb : ΓD ≤ 1 + 2 * (56 * σ) := by
    refine s073_gamma hdmn hXD ?_ (by linarith only [hσdef, hδ1])
    rw [hYD, hNk]
    have hY : (n : ℝ) / 2 ≤ n - k + 1 - dm := by linarith
    have hY0 : 0 < (n : ℝ) - k + 1 - dm := by linarith
    have hX : (n : ℝ) - k + 2 ^ (i₀ + 2) * M - (n - k + 1 - dm) ≤ 12 * L * Real.sqrt n + 2 * L := by
      have : (2 : ℝ) ^ (i₀ + 2) * M ≤ 4 * Real.sqrt n * (3 * L) := by
        have : (0 : ℝ) ≤ M := Nat.cast_nonneg _
        gcongr
      linarith
    have hX0 : 0 ≤ (n : ℝ) - k + 2 ^ (i₀ + 2) * M - (n - k + 1 - dm) := by
      rw [hYD, hNk] at hXD; linarith
    calc (dm : ℝ) * (((n : ℝ) - k + 2 ^ (i₀ + 2) * M - (n - k + 1 - dm)) / (n - k + 1 - dm))
        ≤ (2 * L) * ((12 * L * Real.sqrt n + 2 * L) / (n / 2)) := by
          have : 0 ≤ ((n : ℝ) - k + 2 ^ (i₀ + 2) * M - (n - k + 1 - dm)) /
            (n - k + 1 - dm) := by positivity
          gcongr
      _ = 48 * (L ^ 2 * (Real.sqrt n / n)) + 8 * (L ^ 2 / n) := by field_simp; ring
      _ = 48 * (L ^ 2 / Real.sqrt n) + 8 * (L ^ 2 / n) := by
          rw [show Real.sqrt n / n = 1 / Real.sqrt n by
            rw [div_eq_div_iff hn0.ne' hsn0.ne', one_mul, Real.mul_self_sqrt hn0.le]]
          ring
      _ ≤ 56 * σ := by linarith
  -- `A`, `B`, `r`
  have hA := s073_boundA hn ht (by linarith) hU3 hL1 hM3 hi₀a hσ
    (by linarith only [hσdef, hδ1]) hk1
  obtain ⟨hr, hB⟩ := s073_boundB hn ht hLU hU3 hL1 hkL hk1 hM3 h2M hi₀b hσ
  have hr' : s073r n k M i₀ ≤ 1 / 2 := by linarith only [hr, hσdef, hδ1]
  have hB2 : s073B n k M i₀ ≤ 2 := by linarith only [hB, hσdef, hδ1, hexp]
  -- the second moment
  have h2m := s073_second_moment b ℓ (W := s073W n) hk1 (by omega) hWM hΓKc hΓDc hΓD0 hr'
  -- the expectation
  have hEY := s073_EY_ge b ℓ (W := s073W n) hK hn ht hLU hU3 hk1 hkL hkL2 hL64 hk hLn
    (by linarith) hWd
  rw [hWcard] at hEY
  have hEY2 : 2 / δ ≤ s073EY b ℓ (s073W n) n k := hg2.trans hEY
  have hEYpos : 0 < s073EY b ℓ (s073W n) n k := lt_of_lt_of_le (by positivity) hEY2
  have hred := s147_reduction (W := s073W n) (k := k) (b := b) (ℓ := ℓ) F Mo hM hε
    hbad hEYpos
  refine hred.trans (s147_final_ineq hδ0 hδ1 hε hEY2 h2m ?_ hB2)
  -- `A Γ_K Γ_D ≤ 1 + 2δ/5`
  have hA0 : 0 ≤ s073A n k M i₀ := by
    unfold s073A
    have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have : (0 : ℝ) ≤ (1 - (1 / 2 : ℝ) ^ k)⁻¹ := inv_nonneg.2 (by linarith)
    positivity
  have hΓK0 : 0 ≤ ΓK := by
    rw [hΓK]
    have : (0 : ℝ) < ((n + 1 - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + 1 - k)
    positivity
  have hσ0 : 0 ≤ σ := by rw [hσdef]; positivity
  calc s073A n k M i₀ * ΓK * ΓD ≤ (1 + 144 * σ) * (1 + 2 * (26 * σ)) * (1 + 2 * (56 * σ)) := by
        gcongr
    _ ≤ 1 + 2 * δ / 5 := by
        rw [hσdef]
        nlinarith [mul_pos hδ0 hδ0, mul_le_mul_of_nonneg_left hδ1 hδ0.le]

end Modal.Random
