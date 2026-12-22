import Maths.Random.S166Part147
import Maths.Statements.S147

/-!
# S166, part 2: Corollary 166 (a), the frames of Theorem 147 with further complete points

`ℱ^{+r}` is `s081Plus RF r`; `π_n(ℋ) = s071pi (1/2) ℋ n`.

* `s166_pi_le` (**the upper side**, any frame with a central point, any `0 ≤ p ≤ 1`):
  `π_n(ℱ^{+r}) ≤ π_n(ℱ)`, because `ℱ^{+r} ↠ ℱ`; `s166_almostAbsent`, `s166_tendsto_zero`:
  convergence to `0` along a set of sizes passes from `ℱ` to `ℱ^{+r}`.
* `s166_at_n147`: `s147_at_n` for `ℱ^{+r}`; the failure event is `s147Fail ∨ s166F147`, of
  relative probability at most `3δ + e^{4-K/2}`.
* `S166a`: Theorem 147 for `ℱ^{+r}`, with the constant of the Lean proof of Theorem 147 and
  `3δ` in place of `2δ`; `S166a_limsup`, `S166a_liminf`, `S166a_oscillating`.
-/

namespace Modal.Random

open Modal Modal.Paths Finset Filter Real Topology

/-! ## The upper side -/

section Upper

variable {F : Type*} {RF : F → F → Prop} {x₀ : F} {p : ℝ}

/-- **The upper side**: `π_n(ℱ^{+r}) ≤ π_n(ℱ)` for every `n`. -/
theorem s166_pi_le (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hx : IsCentral RF x₀) (r n : ℕ) :
    s071pi p (s081Plus RF r) n ≤ s071pi p RF n :=
  prob_mono hp0 hp1 fun _ h => h.trans (s081_plus_mapsOnto hx r)

/-- Convergence to `0` along a filter passes from `ℱ` to `ℱ^{+r}`. -/
theorem s166_tendsto_zero (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hx : IsCentral RF x₀) (r : ℕ)
    {l : Filter ℕ}
    (h : Tendsto (s071pi p RF) l (𝓝 0)) : Tendsto (s071pi p (s081Plus RF r)) l (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => prob_nonneg hp0 hp1 _) (fun n => s166_pi_le hp0 hp1 hx r n)

/-- If `ℱ` is almost absent, so is `ℱ^{+r}`. -/
theorem s166_almostAbsent (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hx : IsCentral RF x₀) (r : ℕ)
    (h : s071AlmostAbsent p RF) : s071AlmostAbsent p (s081Plus RF r) := by
  obtain ⟨B, hB, hT⟩ := h
  exact ⟨B, hB, s166_tendsto_zero hp0 hp1 hx r hT⟩

end Upper

/-! ## The block term -/

/-- `(7/8)^m ≤ (1 - 1/(16(r+1)))^n` when `n ≤ 2(r+1)m`. -/
lemma s166_blk_pow {n r m : ℕ} (h : n ≤ 2 * (r + 1) * m) :
    (7 / 8 : ℝ) ^ m ≤ (1 - 1 / (16 * ((r : ℝ) + 1))) ^ n := by
  have hr : (0 : ℝ) < 16 * ((r : ℝ) + 1) := by positivity
  have hc0 : (0 : ℝ) ≤ 1 - 1 / (16 * ((r : ℝ) + 1)) := by
    have : 1 / (16 * ((r : ℝ) + 1)) ≤ 1 := by
      rw [div_le_one hr]; nlinarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    linarith
  have hc1 : 1 - 1 / (16 * ((r : ℝ) + 1)) ≤ 1 := by
    have : 0 ≤ 1 / (16 * ((r : ℝ) + 1)) := by positivity
    linarith
  have hb : (7 / 8 : ℝ) ≤ (1 - 1 / (16 * ((r : ℝ) + 1))) ^ (2 * (r + 1)) := by
    have h1 := one_add_mul_le_pow (a := -(1 / (16 * ((r : ℝ) + 1)))) (by
      have : 1 / (16 * ((r : ℝ) + 1)) ≤ 1 := by
        rw [div_le_one hr]; nlinarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
      linarith) (2 * (r + 1))
    have e : 1 + ((2 * (r + 1) : ℕ) : ℝ) * -(1 / (16 * ((r : ℝ) + 1))) = 7 / 8 := by
      push_cast; field_simp; ring
    rw [e] at h1
    rw [show 1 - 1 / (16 * ((r : ℝ) + 1)) = 1 + -(1 / (16 * ((r : ℝ) + 1))) by ring]
    exact h1
  calc (7 / 8 : ℝ) ^ m ≤ ((1 - 1 / (16 * ((r : ℝ) + 1))) ^ (2 * (r + 1))) ^ m :=
        pow_le_pow_left₀ (by norm_num) hb m
    _ = (1 - 1 / (16 * ((r : ℝ) + 1))) ^ (2 * (r + 1) * m) := by rw [← pow_mul]
    _ ≤ (1 - 1 / (16 * ((r : ℝ) + 1))) ^ n := pow_le_pow_of_le_one hc0 hc1 h

/-- The block term tends to `0`. -/
lemma s166_blk_tendsto (r : ℕ) (C : ℝ) :
    Tendsto (fun n : ℕ => C * ((n : ℝ) * (1 - 1 / (16 * ((r : ℝ) + 1))) ^ n)) atTop (𝓝 0) := by
  have hr : (0 : ℝ) < 16 * ((r : ℝ) + 1) := by positivity
  have h1 : 1 / (16 * ((r : ℝ) + 1)) ≤ 1 := by
    rw [div_le_one hr]; nlinarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  have h0 : 0 < 1 / (16 * ((r : ℝ) + 1)) := by positivity
  have habs : |1 - 1 / (16 * ((r : ℝ) + 1))| < 1 := by
    rw [abs_lt]; constructor <;> linarith
  have := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 habs).const_mul C
  simpa using this

/-- The size of a block outside `T`, as needed for `s166_blk_pow`. -/
lemma s166_blk_nat {n r t : ℕ} (h : 2 * (r + 1) * (t + 1) ≤ n) :
    n ≤ 2 * (r + 1) * (n / (r + 1) - t) := by
  have h1 := Nat.div_add_mod n (r + 1)
  have h2 := Nat.mod_lt n (show r + 1 > 0 by omega)
  have ht : t ≤ n / (r + 1) := by
    rw [Nat.le_div_iff_mul_le (by omega)]; nlinarith
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ht
  rw [hd, Nat.add_sub_cancel_left]
  rw [hd] at h1
  nlinarith

/-! ## The estimate at one size -/

section AtN

variable {X : Type*} {RF : X → X → Prop} {x y a s c b : X}

set_option maxHeartbeats 1000000 in
-- a long proof with many abbreviations (as `s147_at_n`)
/-- **The estimate at one size** for `ℱ^{+r}` (`s147_at_n` with the block failure event). -/
theorem s166_at_n147 (H : S147Hyp RF x y a s c b) (r : ℕ) {n k : ℕ} {K δ : ℝ} (hK : 0 < K)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 10) (hη : 3 * δ + Real.exp (4 - K / 2) < 1)
    (hn : 1 ≤ n) (hL64 : 64 ≤ s059L n) (hLK : (K + 1) ^ 2 ≤ s059L n)
    (hlog : Real.logb 2 (3 * s059L n) ≤ Real.sqrt (s059L n) / 2)
    (hσ : s059L n ^ 4 / Real.sqrt n ≤ δ / 1000)
    (hexp : s059L n * Real.exp (-(s059L n / 4)) ≤ δ / 4)
    (hg1 : (1 / 2 : ℝ) ^ s073g n ≤ δ / 2)
    (hg2 : 2 / δ ≤ (s073g n : ℝ) * Real.exp (-(2 * (K + 1 + 3) ^ 2 + 5)))
    (hn15 : (n : ℝ) * (15 / 16 : ℝ) ^ n ≤ δ / 4)
    (hLr : 8 * ((r : ℝ) + 1) ≤ s059L n)
    (hblk : ((r : ℝ) + 1) * ((n : ℝ) * (1 - 1 / (16 * ((r : ℝ) + 1))) ^ n) ≤ δ)
    (hk : |(n : ℝ) / 2 ^ k - 2 * s059L n - K * Real.sqrt (s059L n)| ≤ 1) :
    pr (1 / 2 : ℝ) (fun xs : Fin n × Fin n → Bool =>
      ¬ MapsOnto (fun u w : Fin n => xs (u, w) = true) (s081Plus RF r)) ≤
      (1 + 7 * δ / 5) / (1 - (3 * δ + Real.exp (4 - K / 2))) ^ 2 - 1 := by
  classical
  set L := s059L n with hLdef
  set U := (n : ℝ) / 2 ^ k with hUdef
  have hL1 : 1 ≤ L := by linarith
  have hsq : Real.sqrt L ^ 2 = L := Real.sq_sqrt (by linarith)
  have hsL : 8 ≤ Real.sqrt L := by
    rw [show (8 : ℝ) = Real.sqrt 64 by rw [show (64 : ℝ) = 8 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hL64
  have hk' : |U - 2 * L| ≤ (K + 1) * Real.sqrt L := by
    have := abs_le.1 hk
    rw [abs_le]; constructor <;> nlinarith
  obtain ⟨hLU, hU3, hkL, hkL2, hk1, ht⟩ := s073_kfacts hn (by linarith) hL64 hLK hlog hk'
  rw [← hLdef] at hLU hU3 hkL hkL2
  rw [← hUdef] at hLU hU3 ht
  have hsL8 : Real.sqrt L ≤ L / 8 := by nlinarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨hσa, -, -⟩ := s073_L2_le hn hL1 hσ
  have hLn : L ^ 2 / n ≤ 1 / 100 := by linarith
  have hL2n : L ^ 2 ≤ n / 100 := by have := (div_le_iff₀ hn0).1 hLn; linarith
  have h6Ln : 6 * L ≤ n := by nlinarith
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  -- the blocks are large
  have hrn : 2 * ((r : ℝ) + 1) * (3 * L + 1) ≤ n := by
    have h1 : 2 * ((r : ℝ) + 1) * (3 * L + 1) ≤ 8 * ((r : ℝ) + 1) * L := by nlinarith
    have h2 : 8 * ((r : ℝ) + 1) * L ≤ L * L := mul_le_mul_of_nonneg_right hLr (by linarith)
    nlinarith
  -- the window
  set g := s073g n with hgdef
  set a' := s073a n with hadef
  have hgL : (g : ℝ) ≤ Real.sqrt L / 2 := Nat.floor_le (by positivity)
  have ha1 : L + g + 1 ≤ (a' : ℝ) := by
    rw [hadef, s073a]; push_cast
    have := Nat.le_ceil L
    linarith
  have ha2 : (a' : ℝ) ≤ L + g + 2 := by
    rw [hadef, s073a]; push_cast
    have := Nat.ceil_lt_add_one (show 0 ≤ L by linarith)
    linarith
  have ha2' : 2 ≤ a' := by
    have : (2 : ℝ) ≤ a' := by linarith
    exact_mod_cast this
  -- the booleans of the frame
  set b' : Bool := decide (RF s y) with hb'def
  set ℓ : Bool := decide (RF y y) with hℓdef
  set β : Bool := decide (RF b y) with hβdef
  have hb' : RF s y ↔ b' = true := by rw [hb'def, decide_eq_true_iff]
  have hℓ : RF y y ↔ ℓ = true := by rw [hℓdef, decide_eq_true_iff]
  have hβ : RF b y ↔ β = true := by rw [hβdef, decide_eq_true_iff]
  set η := Real.exp (4 - K / 2) with hηdef
  have hη0 : 0 < η := Real.exp_pos _
  -- the failure events are rare
  have hbad : ∀ (S D : Finset (Fin n)) (v : Fin n), s073Valid (s073W n) k S D v →
      pr (1 / 2 : ℝ) (fun xs => s073Q b' ℓ S D v xs ∧
        (s147Fail β S D v xs ∨ s166F147 r S D v xs)) ≤
        (3 * δ + η) * pr (1 / 2 : ℝ) (s073Q b' ℓ S D v) := by
    intro S D v hv
    obtain ⟨hS, hD, hvD, hDW⟩ := hv
    have hdep : DependsOn (fun xs => s147Fail β S D v xs ∨ s166F147 r S D v xs)
        (s073K S D v)ᶜ := fun x₁ x₂ h =>
      or_congr (s147_dep_Fail hD hvD x₁ x₂ h) (s166_dep_F147 r hD hvD x₁ x₂ h)
    rw [pr_and s073_dep_Q hdep disjoint_compl_right, mul_comm (3 * δ + η)]
    refine mul_le_mul_of_nonneg_left ?_ (pr_nonneg (by norm_num) (by norm_num) _)
    have hSne : S.Nonempty := card_pos.1 (by omega)
    have hDa : a' ≤ D.card := by rw [s073W, mem_Ico] at hDW; exact hDW.1
    have hDb : D.card < a' + g := by rw [s073W, mem_Ico] at hDW; exact hDW.2
    have hRc : (S ∪ D)ᶜ.card = n - (k + D.card) := by
      rw [card_compl, Fintype.card_fin, s073_card_R hS hD]
    set N := (S ∪ D)ᶜ.card with hNdef
    have hkD : ((k + D.card : ℕ) : ℝ) ≤ 3 * L := by
      push_cast
      have : (D.card : ℝ) + 1 ≤ a' + g := by exact_mod_cast hDb
      linarith
    have hkDn : k + D.card ≤ n := by
      have : ((k + D.card : ℕ) : ℝ) ≤ n := by linarith
      exact_mod_cast this
    have hNr : (N : ℝ) = n - (k + D.card : ℕ) := by
      rw [hRc, Nat.cast_sub hkDn]
    have hz1 : 1 / Real.sqrt L ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hFail := s147_pr_Fail_le (β := β) hS hvD hSne (z := 1 - 1 / Real.sqrt L)
      (by linarith) (by have : 0 < 1 / Real.sqrt L := by positivity
                        linarith) a'
    -- the four terms
    have t1 : (n : ℝ) * (1 / 2 : ℝ) ^ (D.card - 1) ≤ δ / 2 := by
      have : (n : ℝ) * (1 / 2 : ℝ) ^ (D.card - 1) ≤ (n : ℝ) * (1 / 2 : ℝ) ^ (⌈L⌉₊ + g) := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_)
          hn0.le
        have ha_def : a' = ⌈L⌉₊ + g + 1 := rfl
        omega
      exact this.trans ((s073_eps1 hn g).trans hg1)
    have t2 : 2 * ((n : ℝ) * (7 / 8 : ℝ) ^ N) ≤ δ / 2 := by
      have hN2 : n ≤ 2 * N := by
        have : (n : ℝ) ≤ 2 * N := by
          rw [hNr]; push_cast at hkD ⊢
          linarith
        exact_mod_cast this
      have := s147_fifteen hN2
      linarith
    have t4 : (n : ℝ) * (1 / 2 : ℝ) ^ a' ≤ δ / 2 := by
      have : (n : ℝ) * (1 / 2 : ℝ) ^ a' ≤ (n : ℝ) * (1 / 2 : ℝ) ^ (⌈L⌉₊ + g) := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_)
          hn0.le
        have ha_def : a' = ⌈L⌉₊ + g + 1 := rfl
        omega
      exact this.trans ((s073_eps1 hn g).trans hg1)
    have t3 : ((1 - 1 / Real.sqrt L) ^ a')⁻¹ * (1 - (1 / 2 : ℝ) ^ (k + 1) +
        (1 / 2 : ℝ) ^ (k + 1) * (1 - 1 / Real.sqrt L)) ^ N ≤ η := by
      have hq0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 1) := by positivity
      have hq1 : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      refine (s147_tail_exp hsL hq0 hq1 a' N).trans (Real.exp_le_exp.2 ?_)
      have hm : (a' : ℝ) ≤ Real.sqrt L ^ 2 + Real.sqrt L / 2 + 2 := by rw [hsq]; linarith
      -- the mean pool size
      have hNq : Real.sqrt L ^ 2 + K * Real.sqrt L / 2 - 1 ≤ N * (1 / 2 : ℝ) ^ (k + 1) := by
        rw [hsq, pow_succ, ht, hNr]
        have hU1 : 2 * L + K * Real.sqrt L - 1 ≤ U := by
          have := (abs_le.1 hk).1; linarith
        have hU0 : 0 ≤ U := by linarith
        have h9 : 3 * L * U ≤ n := by
          have : 9 * L ^ 2 ≤ n := by
            have := (div_le_iff₀ hn0).1 hLn; linarith
          nlinarith
        have e : ((n : ℝ) - ((k + D.card : ℕ) : ℝ)) * (U / n * (1 / 2)) =
            U / 2 - ((k + D.card : ℕ) : ℝ) * U / (2 * n) := by field_simp
        rw [e]
        have : ((k + D.card : ℕ) : ℝ) * U / (2 * n) ≤ 1 / 2 := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith
        linarith
      exact s147_tail_real (m := (a' : ℝ)) (K := K) hsL hm hNq
    -- the block term
    have hnat : 2 * (r + 1) * (k + D.card + 1) ≤ n := by
      have h1 : (((k + D.card : ℕ) : ℝ) + 1) ≤ 3 * L + 1 := by linarith
      have h2 : 2 * ((r : ℝ) + 1) * (((k + D.card : ℕ) : ℝ) + 1) ≤ n :=
        (mul_le_mul_of_nonneg_left h1 (by positivity)).trans hrn
      exact_mod_cast h2
    have tB : pr (1 / 2 : ℝ) (s166F147 r S D v) ≤ δ := by
      refine (s166_pr_F147 r hvD hSne (m := n / (r + 1) - (k + D.card)) fun i hi => ?_).trans ?_
      · have := s166_card_blk (n := n) hi (S ∪ D)
        rw [s073_card_R hS hD] at this
        omega
      · have hp := s166_blk_pow (s166_blk_nat hnat)
        have : ((r : ℝ) + 1) * ((n : ℝ) * (7 / 8 : ℝ) ^ (n / (r + 1) - (k + D.card))) ≤
            ((r : ℝ) + 1) * ((n : ℝ) * (1 - 1 / (16 * ((r : ℝ) + 1))) ^ n) := by
          gcongr
        exact this.trans hblk
    have hor := pr_or_le (ι := Fin n × Fin n) (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      (s147Fail β S D v) (s166F147 r S D v)
    linarith
  -- the second moment
  have hM : ∀ xs S D v, s073Valid (s073W n) k S D v → s073Q b' ℓ S D v xs →
      ¬ (s147Fail β S D v xs ∨ s166F147 r S D v xs) →
      MapsOnto (fun u w : Fin n => xs (u, w) = true) (s081Plus RF r) := by
    intro xs S D v hv hQ hF
    obtain ⟨hS, hD, hvD, hDW⟩ := hv
    have hSne : S.Nonempty := card_pos.1 (by omega)
    have hD2 : 2 ≤ D.card := by
      rw [s073W, mem_Ico] at hDW; omega
    exact s166_plus147 H r hb' hℓ hβ hSne hD hvD hD2 hQ (fun h => hF (Or.inl h))
      (fun h => hF (Or.inr h))
  exact s147_det (K := K + 1) (by linarith) hδ0 hδ1 hn hL64 hLK hlog hσ hexp hg2 hk' b' ℓ
    (fun S D v xs => s147Fail β S D v xs ∨ s166F147 r S D v xs) _ hM hη hbad

end AtN

/-! ## Corollary 166 (a) -/

section PartA

variable {X : Type*} {RF : X → X → Prop} {x y a s c b : X}

/-- **Corollary 166 (a), the lower side**, with the constant of the Lean proof of Theorem 147:
along every sequence of sizes for `K` (`s147Sizes`), eventually
`π_n(ℱ^{+r}) ≥ 2 - (1 + 7δ/5)/(1 - 3δ - e^{4-K/2})²`. -/
theorem S166a (H : S147Hyp RF x y a s c b) (r : ℕ)
    {K δ : ℝ} (hK : 0 < K) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 10)
    (hη : 3 * δ + Real.exp (4 - K / 2) < 1) {u : ℕ → ℕ} (hu : s147Sizes K u) :
    ∀ᶠ i in atTop, 2 - (1 + 7 * δ / 5) / (1 - (3 * δ + Real.exp (4 - K / 2))) ^ 2 ≤
      s071pi (1 / 2) (s081Plus RF r) (u i) := by
  have h15 : Tendsto (fun n : ℕ => (n : ℝ) * (15 / 16 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_mul_const_pow_of_abs_lt_one 1
      (by rw [abs_of_pos (by norm_num)]; norm_num : |(15 / 16 : ℝ)| < 1)
  have hev := ((s073_eventually (K := K + 1) hδ0).and
    (h15.eventually (ge_mem_nhds (show (0 : ℝ) < δ / 4 by positivity)))).and
    ((s059_tendsto_L.eventually_ge_atTop (8 * ((r : ℝ) + 1))).and
      ((s166_blk_tendsto r ((r : ℝ) + 1)).eventually (ge_mem_nhds hδ0)))
  filter_upwards [hu.1.tendsto_atTop.eventually hev] with i hi
  obtain ⟨⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, -⟩, h9⟩, h10, h11⟩ := hi
  obtain ⟨k, hk⟩ := hu.2 i
  have := s166_at_n147 H r hK hδ0 hδ1 hη h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hk
  rw [s147_pi_eq]
  linarith

/-- **Corollary 166 (a), the lower limit**: `π_n(ℱ^{+r}) → 0` along a set of sizes of density
`1` (the upper side and Corollary 72). -/
theorem S166a_liminf (H : S147Hyp RF x y a s c b) (r : ℕ) :
    s071AlmostAbsent (1 / 2) (s081Plus RF r) :=
  s166_almostAbsent (by norm_num) (by norm_num) H.central r (S147_liminf H)

/-- **Corollary 166 (a), the upper limit is `1`**: for every `ε > 0`,
`π_n(ℱ^{+r}) > 1 - ε` for infinitely many `n`. -/
theorem S166a_limsup (H : S147Hyp RF x y a s c b) (r : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ᶠ n in atTop, 1 - ε < s071pi (1 / 2) (s081Plus RF r) n := by
  set e := min ε 1 with hedef
  have he0 : 0 < e := lt_min hε one_pos
  have he1 : e ≤ 1 := min_le_right _ _
  have heε : e ≤ ε := min_le_left _ _
  set K := 8 + 2 * Real.log (100 / e) with hKdef
  have hlog : 0 ≤ Real.log (100 / e) := Real.log_nonneg (by rw [le_div_iff₀ he0]; linarith)
  have hK : 0 < K := by linarith
  have hη : Real.exp (4 - K / 2) = e / 100 := by
    rw [show 4 - K / 2 = -Real.log (100 / e) by rw [hKdef]; ring, Real.exp_neg,
      Real.exp_log (by positivity)]
    field_simp
  set δ := e / 100 with hδdef
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 10 := by rw [hδdef]; linarith
  have hη1 : 3 * δ + Real.exp (4 - K / 2) < 1 := by rw [hη, hδdef]; linarith
  have hbound : 1 - ε < 2 - (1 + 7 * δ / 5) / (1 - (3 * δ + Real.exp (4 - K / 2))) ^ 2 := by
    rw [hη, hδdef]
    have hden : 0 < (1 - (3 * (e / 100) + e / 100)) ^ 2 := by
      have : 0 < 1 - (3 * (e / 100) + e / 100) := by linarith
      positivity
    have key : (1 + 7 * (e / 100) / 5) / (1 - (3 * (e / 100) + e / 100)) ^ 2 < 1 + e := by
      rw [div_lt_iff₀ hden]
      nlinarith [mul_pos he0 he0, mul_le_mul_of_nonneg_left he1 he0.le, pow_pos he0 3]
    linarith
  have hev := S166a H r hK hδ0 hδ1 hη1 (S147_sizes K hK.le)
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨i, hi⟩ := (hev.and ((S147_sizes K hK.le).1.tendsto_atTop.eventually
    (eventually_ge_atTop N))).exists
  exact ⟨s147u K i, hi.2, lt_of_lt_of_le hbound hi.1⟩

/-- **Corollary 166 (a), conclusion**: `π_n(ℱ^{+r})` has no limit (`ℱ^{+r}` is oscillating). -/
theorem S166a_oscillating (H : S147Hyp RF x y a s c b) (r : ℕ) :
    s071Oscillating (1 / 2) (s081Plus RF r) := by
  rintro ⟨l, hl⟩
  obtain ⟨hD, hT, -⟩ := S072 (s147_hyp71 H)
  have := s071_neBot_of_density hD
  have hl0 : l = 0 := tendsto_nhds_unique (hl.mono_left inf_le_left)
    (s166_tendsto_zero (by norm_num) (by norm_num) H.central r hT)
  rw [hl0] at hl
  have h1 := S166a_limsup H r (1 / 2) (by norm_num)
  have h2 : ∀ᶠ n in atTop, s071pi (1 / 2) (s081Plus RF r) n < 1 / 2 :=
    hl.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨n, hn1, hn2⟩ := (h1.and_eventually h2).exists
  linarith

end PartA

end Modal.Random
