import Maths.Random.S222Lim

/-!
# S222(a): random frames realise `t₀`

`k = kA n` is the largest `k` with `5k2^k ≤ 2n`, so `5/2 · k2^k ≤ n < 5(k+1)2^k`. With
`m = k + ⌊k/16⌋` and `M = ⌊N/2⌋` (`N = n - k - 1`) the bad-event bound of `pr_badA_le` is at most
`epsA n k = 256(k+1)/k² + 5(k+1) 2^{-⌊k/16⌋} + n 2^{-⌊n/4⌋} + (2/3)^{⌊n/2⌋}` (`epsA_ok`).
`s222a_tendsto`: `P(no point of 𝒢_n has the type t₀ under any valuation) → 0`.
-/

namespace Modal.S222

open Modal.Random Modal.S236 Modal.S207 Modal.S208 Finset Real Filter Topology

/-! ## The parameter -/

/-- The largest `k ≤ n` with `5k2^k ≤ 2n`. -/
def kA (n : ℕ) : ℕ := Nat.findGreatest (fun k => 5 * k * 2 ^ k ≤ 2 * n) n

lemma kA_spec (n : ℕ) : 5 * kA n * 2 ^ kA n ≤ 2 * n :=
  Nat.findGreatest_spec (P := fun k => 5 * k * 2 ^ k ≤ 2 * n) (Nat.zero_le n) (by simp)

lemma kA_succ (n : ℕ) : 2 * n < 5 * (kA n + 1) * 2 ^ (kA n + 1) := by
  by_contra h
  push Not at h
  have h1 : kA n + 1 ≤ n := by
    have : 1 ≤ 2 ^ (kA n + 1) := Nat.one_le_two_pow
    nlinarith
  have := Nat.le_findGreatest (P := fun k => 5 * k * 2 ^ k ≤ 2 * n) h1 h
  unfold kA at this
  omega

lemma kA_ge {K n : ℕ} (h : 5 * K * 2 ^ K ≤ 2 * n) : K ≤ kA n := by
  have hK : K ≤ n := by
    have : 1 ≤ 2 ^ K := Nat.one_le_two_pow
    nlinarith
  exact Nat.le_findGreatest hK h

lemma kA_tendsto : Tendsto kA atTop atTop :=
  tendsto_atTop_atTop.2 fun K => ⟨5 * K * 2 ^ K, fun n hn => kA_ge (by omega)⟩

lemma window_of {n k : ℕ} (hlow : 5 * k * 2 ^ k ≤ 2 * n) (hup : 2 * n < 5 * (k + 1) * 2 ^ (k + 1)) :
    5 / 2 * (k : ℝ) * 2 ^ k ≤ n ∧ (n : ℝ) < 5 * (k + 1) * 2 ^ k := by
  constructor
  · have : ((5 * k * 2 ^ k : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast hlow
    push_cast at this; linarith
  · have : ((2 * n : ℕ) : ℝ) < ((5 * (k + 1) * 2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast hup
    push_cast at this; rw [pow_succ] at this; linarith

/-! ## `ε` -/

/-- The bound for `ε` in (a). -/
noncomputable def epsA (n k : ℕ) : ℝ :=
  256 * ((k : ℝ) + 1) / (k : ℝ) ^ 2 + 5 * ((k : ℝ) + 1) * (1 / 2) ^ (k / 16) +
    n * (1 / 2) ^ (n / 4) + (2 / 3) ^ (n / 2)

lemma epsA_ok {n k : ℕ} (hk : 50 ≤ k) (hlow : 5 / 2 * (k : ℝ) * 2 ^ k ≤ n)
    (hup : (n : ℝ) < 5 * (k + 1) * 2 ^ k) :
    let N := n - k - 1
    ((k + k / 16 : ℕ) : ℝ) < N * piE k ∧ 2 * (N * piE k) - (k + k / 16 : ℕ) ≤ (N / 2 : ℕ) ∧
      (N * piE k) / (N * piE k - (k + k / 16 : ℕ)) ^ 2 + n * (1 / 2) ^ (k + k / 16) +
        n * (1 / 2) ^ (N - N / 2) + (1 / (2 * beta k)) ^ N ≤ epsA n k := by
  intro N
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk50 : (50 : ℝ) ≤ k := by exact_mod_cast hk
  set t : ℝ := (1 / 2) ^ k with htdef
  have ht0 : 0 < t := by positivity
  have h2t : (2 : ℝ) ^ k * t = 1 := by rw [htdef, ← mul_pow]; norm_num
  have hkt : (k : ℝ) * t ≤ 1 / 2 := kt_le (by omega)
  have ht1 : t ≤ 1 / 100 := by nlinarith
  have hnt1 : 5 / 2 * (k : ℝ) ≤ n * t := by nlinarith
  have hnt2 : (n : ℝ) * t < 5 * (k + 1) := by nlinarith
  have hn2 : 2 * k + 2 ≤ n := by
    have : (2 * k + 2 : ℝ) ≤ n := by
      have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      have : (4 : ℝ) ≤ 2 ^ k := by
        calc (4 : ℝ) = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith
    exact_mod_cast this
  have hN : (N : ℝ) = n - k - 1 := by
    simp only [N]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; ring
  have hb1 := beta_le_one k
  have hb34 := beta_ge34 (k := k) (by omega)
  have hb0 := beta_pos k
  have hpi : piE k = t / 2 / beta k := by rw [piE, htdef, pow_succ]; ring
  set μ : ℝ := N * piE k with hμ
  have hNt : (N : ℝ) * t ≥ 5 / 2 * k - 1 := by
    rw [hN]; nlinarith
  have hNt2 : (N : ℝ) * t ≤ n * t := by rw [hN]; nlinarith
  have hμ1 : 5 / 4 * (k : ℝ) - 1 / 2 ≤ μ := by
    rw [hμ, hpi]
    have : (N : ℝ) * t / 2 ≤ N * (t / 2 / beta k) := by
      rw [mul_div_assoc']
      rw [div_le_div_iff₀ (by norm_num) hb0]
      have : (0 : ℝ) ≤ N * (t / 2) := by positivity
      nlinarith
    linarith
  have hμ2 : μ ≤ 4 * ((k : ℝ) + 1) := by
    rw [hμ, hpi]
    have : (N : ℝ) * (t / 2 / beta k) ≤ 2 / 3 * (N * t) := by
      rw [mul_div_assoc', div_le_iff₀ hb0]
      have : (0 : ℝ) ≤ N * t := by positivity
      nlinarith
    nlinarith
  have hm1 : ((k + k / 16 : ℕ) : ℝ) ≤ 17 / 16 * k := by
    have : ((k / 16 : ℕ) : ℝ) ≤ (k : ℝ) / 16 := Nat.cast_div_le
    push_cast; linarith
  have hsm : (k : ℝ) / 8 ≤ μ - ((k + k / 16 : ℕ) : ℝ) := by linarith
  refine ⟨by linarith, ?_, ?_⟩
  · -- `2μ - m ≤ ⌊N/2⌋`
    have h2μ : 2 * μ ≤ (N : ℝ) / 4 := by
      rw [hμ, hpi]
      have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
      have : (N : ℝ) * (t / 2 / beta k) ≤ 2 / 3 * (N * t) := by
        rw [mul_div_assoc', div_le_iff₀ hb0]
        have : (0 : ℝ) ≤ N * t := by positivity
        nlinarith
      nlinarith
    have hNh : (N : ℝ) / 4 ≤ ((N / 2 : ℕ) : ℝ) := by
      have hN2 : 2 ≤ N := by simp only [N]; omega
      have : N ≤ 2 * (N / 2) + 1 := by omega
      have : (N : ℝ) ≤ 2 * ((N / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
      linarith
    have : (0 : ℝ) ≤ ((k + k / 16 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  · unfold epsA
    have e1 : μ / (μ - ((k + k / 16 : ℕ) : ℝ)) ^ 2 ≤ 256 * ((k : ℝ) + 1) / (k : ℝ) ^ 2 := by
      have hd0 : 0 < (k : ℝ) / 8 := by positivity
      calc μ / (μ - ((k + k / 16 : ℕ) : ℝ)) ^ 2
          ≤ (4 * ((k : ℝ) + 1)) / ((k : ℝ) / 8) ^ 2 := by
            gcongr
      _ = 256 * ((k : ℝ) + 1) / (k : ℝ) ^ 2 := by field_simp; ring
    have e2 : (n : ℝ) * (1 / 2) ^ (k + k / 16) ≤ 5 * ((k : ℝ) + 1) * (1 / 2) ^ (k / 16) := by
      rw [pow_add, ← htdef, ← mul_assoc]
      have : (0 : ℝ) ≤ (1 / 2) ^ (k / 16) := by positivity
      nlinarith
    have e3 : (n : ℝ) * (1 / 2) ^ (N - N / 2) ≤ n * (1 / 2) ^ (n / 4) := by
      have hh : n / 4 ≤ N - N / 2 := by simp only [N]; omega
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hh)
        (Nat.cast_nonneg _)
    have e4 : (1 / (2 * beta k)) ^ N ≤ (2 / 3) ^ (n / 2) := by
      have h1 : 1 / (2 * beta k) ≤ 2 / 3 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      calc (1 / (2 * beta k)) ^ N ≤ (2 / 3) ^ N := pow_le_pow_left₀ (by positivity) h1 N
        _ ≤ (2 / 3) ^ (n / 2) := pow_le_pow_of_le_one (by norm_num) (by norm_num)
            (by simp only [N]; omega)
    linarith

/-! ## The bound at one size -/

/-- Realising `t₀` on the frame of a state. -/
def RealisesT0 {n : ℕ} (x : St n) : Prop := ∃ V : ℕ → Set (Fin n), ∃ w, tp3 (Rx x) V w = typeT0

lemma boundA {n k : ℕ} (hk : 50 ≤ k) (hlow : 5 / 2 * (k : ℝ) * 2 ^ k ≤ n)
    (hup : (n : ℝ) < 5 * (k + 1) * 2 ^ k) (hB : 4 * Bk5 k < 1) (hε : epsA n k ≤ 1 / 2) :
    pr (1 / 2) (fun x : St n => ¬ RealisesT0 x) ≤ Rk k / (1 - epsA n k) ^ 2 - 1 := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  obtain ⟨hm, hM, hε'⟩ := epsA_ok hk hlow hup
  set ε := epsA n k
  set 𝒮 := (univ : Finset (Fin n)).powersetCard k
  let g : St n → ℝ := fun x =>
    ∑ S ∈ 𝒮, ∑ r ∈ Sᶜ, if (Dr S r x ∧ Gr S r x) then (1 : ℝ) else 0
  have hg0 : ∀ x, 0 ≤ g x := fun x =>
    Finset.sum_nonneg fun S _ => Finset.sum_nonneg fun r _ => by split_ifs <;> norm_num
  have hgY : ∀ x, g x ≤ Ycount k x := fun x => Finset.sum_le_sum fun S _ =>
    Finset.sum_le_sum fun r _ => by
      by_cases h1 : Dr S r x <;> by_cases h2 : Gr S r x <;> simp [h1, h2]
  have hbad : ∀ S ∈ 𝒮, ∀ r ∈ Sᶜ,
      (1 - ε) * pr (1 / 2) (Dr S r) ≤ pr (1 / 2) (fun x => Dr S r x ∧ Gr S r x) := by
    intro S hS r hr
    have hr' : r ∉ S := mem_compl.1 hr
    have hSk : S.card = k := (mem_powersetCard.1 hS).2
    have hO : (insert r S)ᶜ.card = n - k - 1 := by rw [card_out hr', hSk]
    have hb := pr_badA_le hr' (k + k / 16) ((n - k - 1) / 2) (by rw [hO, hSk]; exact hm)
      (by rw [hO, hSk]; exact hM)
    rw [hO, hSk] at hb
    have hPD := pr_nonneg hp hp1 (Dr S r)
    have hb' : pr (1 / 2) (fun x => Dr S r x ∧ ¬ Gr S r x) ≤ ε * pr (1 / 2) (Dr S r) := by
      refine hb.trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hε' hPD
    have h1 := pr_and_add_or (p := (1 / 2 : ℝ)) (fun x => Dr S r x ∧ Gr S r x)
      (fun x => Dr S r x ∧ ¬ Gr S r x)
    have h2 : pr (1 / 2) (fun x => (Dr S r x ∧ Gr S r x) ∧ Dr S r x ∧ ¬ Gr S r x) = 0 :=
      (pr_congr fun x => by tauto).trans pr_false
    have h3 : pr (1 / 2) (fun x => (Dr S r x ∧ Gr S r x) ∨ Dr S r x ∧ ¬ Gr S r x) =
        pr (1 / 2) (Dr S r) := pr_congr fun x => by tauto
    nlinarith
  have hE : (1 - ε) * ex (1 / 2) (Ycount (n := n) k) ≤ ex (1 / 2) g := by
    have e1 : ex (1 / 2) g = ∑ S ∈ 𝒮, ∑ r ∈ Sᶜ,
        pr (1 / 2) (fun x => Dr S r x ∧ Gr S r x) := by
      simp only [g]
      rw [s055_ex_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [s055_ex_sum]
      exact Finset.sum_congr rfl fun r _ => s055_ex_ind _
    have e2 : ex (1 / 2) (Ycount (n := n) k) = ∑ S ∈ 𝒮, ∑ r ∈ Sᶜ, pr (1 / 2) (Dr S r) := by
      unfold Ycount
      rw [s055_ex_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [s055_ex_sum]
      exact Finset.sum_congr rfl fun r _ => s055_ex_ind _
    rw [e1, e2, Finset.mul_sum]
    refine Finset.sum_le_sum fun S hS => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun r hr => hbad S hS r hr
  have hε0 : 0 ≤ ε := by
    simp only [ε, epsA]; positivity
  refine s222_bound hk hlow hup hB g hg0 hgY hε hE _ fun x hx => ?_
  refine le_antisymm ?_ (hg0 x)
  refine Finset.sum_nonpos fun S _ => Finset.sum_nonpos fun r hr => ?_
  split_ifs with h
  · exact absurd ⟨ValS S, r, lemma1 (mem_compl.1 hr) h.1 h.2⟩ hx
  · exact le_refl 0

/-! ## The limit -/

lemma tendsto_div_16 : Tendsto (fun k : ℕ => k / 16) atTop atTop :=
  tendsto_atTop_atTop.2 fun b => ⟨16 * b, fun a ha => by omega⟩

lemma epsk_tendsto : Tendsto (fun k : ℕ =>
    256 * ((k : ℝ) + 1) / (k : ℝ) ^ 2 + 5 * ((k : ℝ) + 1) * (1 / 2) ^ (k / 16)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ => 256 * ((k : ℝ) + 1) / (k : ℝ) ^ 2) atTop (𝓝 0) := by
    have ha : Tendsto (fun k : ℕ => (256 : ℝ) * (1 / (k : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_atTop_nhds_zero_nat).const_mul (256 : ℝ)
    have hb : Tendsto (fun k : ℕ => (256 : ℝ) * (1 / (k : ℝ)) ^ 2) atTop (𝓝 0) := by
      simpa using ((tendsto_one_div_atTop_nhds_zero_nat).pow 2).const_mul (256 : ℝ)
    have hab := ha.add hb
    rw [add_zero] at hab
    refine hab.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    field_simp
  have h2 : Tendsto (fun k : ℕ => 5 * (((k : ℝ) + 1) * (1 / 2) ^ (k / 16))) atTop (𝓝 0) := by
    have h := (lin_pow_tendsto 16 16 (r := 1 / 2) (by norm_num) (by norm_num)).comp
      tendsto_div_16
    refine (squeeze_zero (fun k => by positivity) (fun k => ?_) h).const_mul 5 |>.trans
      (by simp)
    simp only [Function.comp]
    have : (k : ℝ) + 1 ≤ 16 * ((k / 16 : ℕ) : ℝ) + 16 := by
      have : k ≤ 16 * (k / 16) + 15 := by omega
      have : (k : ℝ) ≤ 16 * ((k / 16 : ℕ) : ℝ) + 15 := by exact_mod_cast this
      linarith
    gcongr
  have := h1.add h2
  simp only [add_zero] at this
  exact this.congr fun k => by ring

lemma epsn_tendsto : Tendsto (fun n : ℕ => (n : ℝ) * (1 / 2) ^ (n / 4) + (2 / 3) ^ (n / 2))
    atTop (𝓝 0) := by
  have h1 := n_div_four_tendsto
  have h2 : Tendsto (fun n : ℕ => (2 / 3 : ℝ) ^ (n / 2)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp tendsto_div_two
  simpa using h1.add h2

lemma epsA_tendsto : Tendsto (fun n => epsA n (kA n)) atTop (𝓝 0) := by
  have := (epsk_tendsto.comp kA_tendsto).add epsn_tendsto
  simp only [add_zero] at this
  exact this.congr fun n => by simp only [Function.comp, epsA]; ring

/-- The bound at large sizes. -/
noncomputable def hA (n : ℕ) : ℝ := Rk (kA n) / (1 - epsA n (kA n)) ^ 2 - 1

lemma hA_tendsto : Tendsto hA atTop (𝓝 0) := by
  have h := ((Rk_tendsto.comp kA_tendsto).div
    (((tendsto_const_nhds (x := (1 : ℝ))).sub epsA_tendsto).pow 2) (by norm_num)).sub_const 1
  norm_num at h
  exact h.congr fun n => by simp [hA]

/-- **Theorem 222(a)**, on states: `P(t₀ is not realised) → 0`. -/
theorem s222a_tendsto :
    Tendsto (fun n => pr (1 / 2) (fun x : St n => ¬ RealisesT0 x)) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun n => pr_nonneg (by norm_num) (by norm_num) _)
    ?_ hA_tendsto
  have hk : ∀ᶠ n in atTop, 50 ≤ kA n := kA_tendsto.eventually (eventually_ge_atTop 50)
  have hB : ∀ᶠ n in atTop, 4 * Bk5 (kA n) < 1 :=
    ((Bk5_tendsto.const_mul 4).comp kA_tendsto).eventually (gt_mem_nhds (by norm_num))
  have hE : ∀ᶠ n in atTop, epsA n (kA n) < 1 / 2 :=
    epsA_tendsto.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [hk, hB, hE] with n hk hb he
  obtain ⟨hl, hu⟩ := window_of (kA_spec n) (kA_succ n)
  exact boundA hk hl hu hb he.le

end Modal.S222
