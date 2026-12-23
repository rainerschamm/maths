import Maths.Random.S158First
import Maths.Random.S184Asym
import Maths.Random.S136Main

/-!
# S158, part 5: the second moment and presence

`s158_present_of`: class 16121695 is present at `p = 1/2`, given Lemma 157 in the form
`Pr(Q_ω) ≥ 1 - ε_n` uniformly over the cores, `ε_n → 0` (the hypothesis `S158Stage2`).

The generic second moment `s184_present_half` (`θ = 2^{cL}`, `c = 127/128`), with
* the data `s158D` (cores `(S, C, R)` of sizes `(k, c, s)`, three requirements, the good event
  `G_ω ∧ Q_ω`), valid by `s158_valid` (the seed `S` determines the core on `G_ω`);
* `ι = (1 - 3L/n)^{3t} (1 - ε_n) → 1` and `Pr(G_ω ∧ Q_ω) ≥ 2^{-α} ι e₀^{n-t}`
  (`s158_pr_G_ge`, `s158_pr_good_ge`, the hypothesis);
* the far pairs `|S ∩ S'| ≤ i₁ = ⌈3L/5⌉` by Lemma 156 (`s158_Lam`: `64Λ ≤ 63 M h`,
  `M = ⌈L⌉`, so `Λ ≤ (127/128) L h`); no middle range (`i₁ = i₂`); the close pairs as in the
  framework (`s062_card_close` with the uniqueness of `s158_valid`);
* `E_low → ∞` (`s158_E1`);
* the partition (`s158_map`), with the central cluster from the event `s064Ev` (every point
  sends arrows to more than `k + c + y + a + m` points), whose failure probability tends to `0`
  (`s064_pr_not_Ev`, `s136_notEv_tendsto`). The book takes the central cluster from the cores'
  event directly; here it is a separate global event.
-/

namespace Modal.Random

open Finset Filter Topology Modal.S045 Modal.GenSM

/-- The hypothesis: Lemma 157 (`Pr(Q_ω) ≥ 1 - ε_n` for all cores, `ε_n → 0`). -/
def S158Stage2 : Prop :=
  ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
    ∀ᶠ n : ℕ in atTop, ∀ S C R : Finset (Fin n), Disjoint S C → Disjoint S R →
      Disjoint C R → S.card = s158k n → C.card = s158c n → R.card = s158s n →
        1 - ε n ≤ pr (1 / 2) (s158Q S C R (s158y n) (s158a n) (s158m n))

/-- One more than the number of points of the clusters. -/
noncomputable def s158M (n : ℕ) : ℕ := s158k n + s158c n + s158y n + s158a n + s158m n + 1

/-- `(1 - 3L/n)^{3t}`. -/
noncomputable def s158ι0 (n : ℕ) : ℝ := (1 - 3 * s059L n / n) ^ (3 * s158t n)

lemma s158_t_le : ∀ᶠ n : ℕ in atTop, (s158t n : ℝ) ≤ 5 * s059L n := by
  filter_upwards [s158_sizes] with n hs
  obtain ⟨hL, -, -, hy2, hy1L, -, -, -, -, hcL, -, -, -, -, hs2, -, -⟩ := hs
  have hk : ((s158k n : ℕ) : ℝ) + 1 = s158y n := by
    have : s158k n + 1 = s158y n := by simp only [s158k]; omega
    exact_mod_cast this
  simp only [s158t]; push_cast; linarith

lemma s158_ι0_tendsto : Tendsto s158ι0 atTop (𝓝 1) := by
  have h1 := s062_tendsto_L_pow 2 (b := 1) one_pos 100
  have hlim : Tendsto (fun n : ℕ => 1 - 100 * (s059L n ^ 2 * (2 : ℝ) ^ (-(1 * s059L n))))
      atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  · filter_upwards [s158_sizes, s158_t_le] with n hs ht
    obtain ⟨hL, hn, hnL, -⟩ := hs
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hinv := s062_inv_n hn
    have hL3 : s059L n ≤ s059L n ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    have hx : 3 * s059L n / n ≤ 1 := by rw [div_le_one hn0]; nlinarith
    have hA := Modal.S045.one_sub_pow_ge hx (3 * s158t n)
    unfold s158ι0
    refine le_trans ?_ hA
    rw [one_mul, ← hinv]
    push_cast
    have hu : 3 * (s158t n : ℝ) ≤ 15 * s059L n := by linarith
    have : 3 * (s158t n : ℝ) * (3 * s059L n / n) ≤ 15 * s059L n * (3 * s059L n / n) := by
      gcongr
    have e : 15 * s059L n * (3 * s059L n / n) = 45 * (s059L n ^ 2 * (n : ℝ)⁻¹) := by ring
    nlinarith [sq_nonneg (s059L n), inv_nonneg.2 hn0.le, mul_nonneg (sq_nonneg (s059L n))
      (inv_nonneg.2 hn0.le)]
  · filter_upwards [s158_sizes] with n hs
    obtain ⟨hL, hn, hnL, -⟩ := hs
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hL3 : s059L n ≤ s059L n ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    have hx : 3 * s059L n / n ≤ 1 := by rw [div_le_one hn0]; nlinarith
    have hx0 : 0 ≤ 3 * s059L n / n := by positivity
    unfold s158ι0
    exact pow_le_one₀ (by linarith) (by linarith)

/-- `2^{-k} ≤ 3L/n` and `2^{-c} ≤ 3L/n`. -/
lemma s158_eps : ∀ᶠ n : ℕ in atTop,
    (1 - 1 / 2 : ℝ) ^ s158k n ≤ 3 * s059L n / n ∧ (1 - 1 / 2 : ℝ) ^ s158c n ≤ 3 * s059L n / n ∧
      3 * s059L n / n ≤ 1 := by
  filter_upwards [s158_sizes] with n hs
  obtain ⟨hL, hn, hnL, hy2, -, -, -, c5, -, -, -, hc5, -⟩ := hs
  obtain ⟨s1, s2⟩ := s062_sqrt2_bounds
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hq : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  have e : (1 / 2 : ℝ) ^ s158y n = (1 / 2 : ℝ) ^ s158k n / 2 := by
    rw [show s158y n = s158k n + 1 by simp only [s158k]; omega, pow_succ]; ring
  have hL3 : s059L n ≤ s059L n ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have hy0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ s158k n := by positivity
  rw [hq]
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ hn0]; rw [e] at c5; nlinarith
  · rw [le_div_iff₀ hn0]; nlinarith
  · rw [div_le_one hn0]; nlinarith

/-- A point outside a small set that every point sees, from `s064Ev`. -/
lemma s158_central {n M : ℕ} {x : Fin n × Fin n → Bool} (hEv : s064Ev M x)
    {Z : Finset (Fin n)} (hZ : Z.card < M) (u : Fin n) : ∃ w, x (u, w) = true ∧ w ∉ Z := by
  obtain ⟨h1, -⟩ := hEv u u
  obtain ⟨z, hz, hzZ⟩ := s064_exists_out h1 hZ
  simp only [mem_filter, mem_univ, true_and] at hz
  exact ⟨z, hz.2.1, hzZ⟩

/-- `E_low(ι) = ι E_low(1)`. -/
lemma s158_Elow_mul {n m R : ℕ} (D : S062Data n m R) (α : ℕ) (ι : ℝ) :
    s062Elow (1 / 2) D α ι = ι * s062Elow (1 / 2) D α 1 := by
  unfold s062Elow; ring

set_option maxHeartbeats 1600000 in
/-- **Theorem 158, given Lemma 157.** -/
theorem s158_present_of (h2 : S158Stage2) :
    Modal.Present (1 / 2) (s017codeFrame 5 16121695) := by
  obtain ⟨ε₂, hε₂, hQ⟩ := h2
  set ι : ℕ → ℝ := fun n => s158ι0 n * (1 - ε₂ n) with hιdef
  have hιlim : Tendsto ι atTop (𝓝 1) := by
    have := s158_ι0_tendsto.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hε₂)
    simpa [hιdef] using this
  set D : (n : ℕ) → S062Data n 3 3 := fun n =>
    s158D n (s158k n) (s158c n) (s158s n) (s158y n) (s158a n) (s158m n) with hD
  set i₁ : ℕ → ℕ := fun n => ⌈3 / 5 * s059L n⌉₊ with hi₁
  refine s184_present_half (s017codeFrame 5 16121695) D (c := 127 / 128) (by norm_num)
    (by norm_num) (fun n x => s064Ev (s158M n) x) s158α ι i₁ i₁ (K := 5) (by norm_num)
    (Eventually.of_forall fun n => s158_valid _ _ _ _ _ _ _) ?_
    (hιlim.eventually (lt_mem_nhds zero_lt_one)) hιlim ?_ ?_ ?_ ?_
    (Eventually.of_forall fun n => Nat.le_ceil _) ?_ ?_ ?_ ?_
  · -- `|A| = α`
    exact Eventually.of_forall fun n ω hω => s158_card_A hω
  · -- the probability of one core
    filter_upwards [s158_sizes, hQ, s158_eps, hε₂.eventually (gt_mem_nhds zero_lt_one)]
      with n hs hQn hεn hε1 ω hω
    obtain ⟨c0, c1, c2, d01, d02, d12⟩ := s158_cfg hω
    obtain ⟨hk, hc, hε3⟩ := hεn
    have hG := s158_pr_G_ge hω hk hc
      (div_nonneg (by linarith [hs.1]) (Nat.cast_nonneg n)) hε3
    have hQω := hQn (ω 0) (ω 1) (ω 2) d01 d02 d12 c0 c1 c2
    have hGQ := s158_pr_good_ge hω (s158y n) (s158a n) (s158m n)
    have hA := s158_card_A hω
    have hsum : ∑ a, (D n).s a = s158k n + s158c n + s158s n := s158_tsum n
    rw [hA] at hG
    change (1 - 1 / 2 : ℝ) ^ s158α n * (s158ι0 n * (1 - ε₂ n)) *
      s062e0 (1 - 1 / 2) (D n).s (D n).rq ^ (n - ∑ a, (D n).s a) ≤
        pr (1 / 2) (s158Good (s158y n) (s158a n) (s158m n) ω)
    rw [hsum]
    have hpG := pr_nonneg (p := 1 / 2) (by norm_num) (by norm_num) (s158G ω)
    refine le_trans ?_ hGQ
    calc (1 - 1 / 2 : ℝ) ^ s158α n * (s158ι0 n * (1 - ε₂ n)) *
          s062e0 (1 - 1 / 2) (D n).s (D n).rq ^ (n - (s158k n + s158c n + s158s n))
        = ((1 - 1 / 2 : ℝ) ^ s158α n * s158ι0 n *
          s062e0 (1 - 1 / 2) (D n).s (D n).rq ^ (n - (s158k n + s158c n + s158s n))) *
            (1 - ε₂ n) := by ring
      _ ≤ pr (1 / 2) (s158G ω) * pr (1 / 2) (s158Q (ω 0) (ω 1) (ω 2) (s158y n) (s158a n)
            (s158m n)) := mul_le_mul hG hQω (by linarith) hpG
  · -- the total size
    filter_upwards [s158_t_le] with n ht
    have hsum : ∑ a, (D n).s a = s158t n := s158_tsum n
    rw [hsum]; exact ht
  · -- the requirement sizes
    filter_upwards [s158_eps, s158_sizes] with n hεn hs r
    obtain ⟨hk, hc, -⟩ := hεn
    obtain ⟨hL, hn, -⟩ := hs
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h35 : 3 * s059L n / n ≤ 5 * s059L n / n :=
      div_le_div_of_nonneg_right (by linarith) hn0.le
    fin_cases r
    · exact hk.trans h35
    · exact hc.trans h35
    · exact hc.trans h35
  · -- the far pairs
    filter_upwards [s158_sizes] with n hs ω hω ω' hω' hi
    obtain ⟨hL, hn, -, hy2, hy1L, -, -, -, -, hcL, -, -, -, -, hs2, hm1, hm2⟩ := hs
    have hk : ((s158k n : ℕ) : ℝ) + 1 = s158y n := by
      have : s158k n + 1 = s158y n := by simp only [s158k]; omega
      exact_mod_cast this
    have hkM : s158k n ≤ s158m n := by
      have : (s158k n : ℝ) ≤ s158m n := by linarith
      exact_mod_cast this
    have hcM : s158c n ≤ s158m n := by
      have : (s158c n : ℝ) ≤ s158m n := by linarith
      exact_mod_cast this
    have htM : s158k n + s158c n + s158s n ≤ 4 * s158m n := by
      have : ((s158k n + s158c n + s158s n : ℕ) : ℝ) ≤ ((4 * s158m n : ℕ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast this
    have hiM : 4 * (ω 0 ∩ ω' 0).card ≤ 3 * s158m n := by
      have h1 : ((ω 0 ∩ ω' 0).card : ℝ) ≤ i₁ n := by exact_mod_cast hi
      have h2 : (i₁ n : ℝ) < 3 / 5 * s059L n + 1 := Nat.ceil_lt_add_one (by positivity)
      have : ((4 * (ω 0 ∩ ω' 0).card : ℕ) : ℝ) ≤ ((3 * s158m n : ℕ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast this
    have hΛ := s158_Lam hω hω' hkM hcM htM hiM
    have hΛR : (64 : ℝ) * (s120Forb s156P ω ∩ s120Forb s156P ω').card ≤
        63 * s158m n * (s062U ω ∩ s062U ω').card := by exact_mod_cast hΛ
    show (2 : ℝ) ^ (s120Forb s156P ω ∩ s120Forb s156P ω').card ≤
      s184θ (127 / 128) n ^ (s062U ω ∩ s062U ω').card
    unfold s184θ
    rw [← Real.rpow_natCast, ← Real.rpow_natCast (2 ^ _), ← Real.rpow_mul (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hh : (0 : ℝ) ≤ (s062U ω ∩ s062U ω').card := by positivity
    have : (63 : ℝ) * s158m n ≤ 64 * (127 / 128 * s059L n) := by linarith
    nlinarith
  · -- the first moment
    have hE1 := s158_E1
    refine s123_tendsto (a := 1 / 20) (b := 46) (by norm_num) (by norm_num) ?_
    filter_upwards [hE1, hιlim.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      s158_sizes] with n hE hιn hs
    obtain ⟨hL, -⟩ := hs
    rw [s158_Elow_mul]
    have hℓ : 0 ≤ Real.log (s059L n) := Real.log_nonneg (by linarith)
    have he : Real.exp (-(1 + Real.log (s059L n))) ≤ 1 / 2 := by
      have h1 : Real.exp (-(1 + Real.log (s059L n))) ≤ Real.exp (-1) :=
        Real.exp_le_exp.2 (by linarith)
      have h2 : 2 ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
      have h3 : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
      have h4 : (Real.exp 1)⁻¹ ≤ 1 / 2 := by
        rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
      linarith
    have hsplit : Real.exp (1 / 20 * s059L n - 46 * (1 + Real.log (s059L n))) =
        Real.exp (1 / 20 * s059L n - 45 * (1 + Real.log (s059L n))) *
          Real.exp (-(1 + Real.log (s059L n))) := by
      rw [← Real.exp_add]; ring_nf
    rw [hsplit]
    have hE0 : 0 ≤ s062Elow (1 / 2) (D n) (s158α n) 1 := le_trans (Real.exp_pos _).le hE
    calc Real.exp (1 / 20 * s059L n - 45 * (1 + Real.log (s059L n))) *
          Real.exp (-(1 + Real.log (s059L n)))
        ≤ s062Elow (1 / 2) (D n) (s158α n) 1 * (1 / 2) :=
          mul_le_mul hE he (Real.exp_pos _).le hE0
      _ ≤ s062Elow (1 / 2) (D n) (s158α n) 1 * ι n :=
          mul_le_mul_of_nonneg_left hιn.le hE0
      _ = ι n * s062Elow (1 / 2) (D n) (s158α n) 1 := by ring
  · -- no middle range
    simp only [s062Mid, Finset.Ioc_self, Finset.sum_empty, mul_zero, zero_div]
    exact tendsto_const_nhds
  · -- the partition
    filter_upwards [s158_sizes] with n hs x ω hω hg hEv
    obtain ⟨hL, -, -, hy2, hy1L, -, -, -, hc1, -, -, -, -, -, -, hm1, -⟩ := hs
    obtain ⟨hG, ⟨T, B, V⟩, hτ, hH, hK⟩ := hg
    obtain ⟨c0, c1, -, -, -, -⟩ := s158_cfg hω
    have hτ' := hτ
    simp only [s158Comp, mem_filter, mem_product, mem_powersetCard] at hτ'
    obtain ⟨⟨⟨-, hTy⟩, ⟨-, hBa⟩, ⟨-, hVm⟩⟩, -⟩ := hτ'
    have hm1' : 1 ≤ s158m n := by
      have : (1 : ℝ) ≤ s158m n := by linarith
      exact_mod_cast this
    refine s158_map (k := s158k n) (c := s158c n) (s := s158s n) (y := s158y n)
      (a := s158a n) (m := s158m n) (by simp only [s158k]; omega) hc1 (by omega)
      (by simp only [s158a]; omega) hm1' hω hG hτ hH hK ?_
    intro u
    refine s158_central hEv ?_ u
    have h1 := card_union_le (ω 0 ∪ ω 1 ∪ T ∪ B) V
    have h2 := card_union_le (ω 0 ∪ ω 1 ∪ T) B
    have h3 := card_union_le (ω 0 ∪ ω 1) T
    have h4 := card_union_le (ω 0) (ω 1)
    simp only [s158M]
    omega
  · -- the central event
    have hM : ∀ᶠ n : ℕ in atTop, (s158M n : ℝ) ≤ 6 * s059L n := by
      filter_upwards [s158_sizes] with n hs
      obtain ⟨hL, -, -, hy2, hy1L, -, -, -, -, hcL, -, -, -, -, -, -, hm2⟩ := hs
      have hk : ((s158k n : ℕ) : ℝ) + 1 = s158y n := by
        have : s158k n + 1 = s158y n := by simp only [s158k]; omega
        exact_mod_cast this
      have ha : (s158a n : ℝ) = s158y n + 1 := by simp only [s158a]; push_cast; ring
      simp only [s158M]; push_cast; linarith
    refine squeeze_zero' (Eventually.of_forall fun n => pr_nonneg (by norm_num) (by norm_num) _)
      ?_ (s136_notEv_tendsto s158M hM)
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact s064_pr_not_Ev hn _

end Modal.Random
