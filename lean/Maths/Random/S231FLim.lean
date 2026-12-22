import Maths.Random.S238Lim
import Maths.Random.S231Mark
import Maths.Random.S231Lim

/-!
# S231, part 3: in the window some good configuration exists with positive probability

At `n = k 2^{k+1} = ⌈2 k 2^k⌉`, `m = k + l + 1` with `2^l ≤ k < 2^{l+1}` (the sizes of
`Maths/Random/S231Lim.lean`), with the parameters of Theorem 238 in Lean (`j = l + 2` marked
points of `E₀`, `s₀ = k - 18`, `s₁ = k + l + 30`, class sizes at least `2 l + 16`, at most `3 k`
points in `K`):

* `s231_good_ge`: `P(Good ω) ≥ π e^{-16}/32` for every configuration `ω` (the computation of
  `s238_good_ge` with `s231_pr_good`);
* `s231_W_pos`: `P(W ≠ 0) ≥ e^{-36}/245760`, by Paley–Zygmund (`s231_pz`) with the second
  moment `E[Y²] ≤ 27 E[Y] + 24 E[Y]²` of `s231_window`.
-/

namespace Modal.S231

open Finset Modal.Random Modal.S045 Modal.GenSM Modal.S229B Modal.S235 Modal.S230 Modal.S238
  Real

variable {n k l m : ℕ}

/-- **Every configuration is good with probability at least `π e^{-16}/32`.** -/
theorem s231_good_ge (f : Bool) (hk : 64 ≤ k)
    (hl1 : 2 ^ l ≤ k) (hl2 : k < 2 ^ (l + 1)) (hl60 : 60 ≤ l) (hm : m = k + l + 1)
    (hn : n = k * 2 ^ (k + 1)) {ω : Fin 4 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s235_sz k m)) :
    s235_pi n k m * (exp (-16) / 32) ≤
      pr (1 / 2) (s231_Good f (l + 2) (2 * l + 16) (3 * k) (k - 18) (k + l + 30) ω) := by
  have hlk : l < k := lt_of_lt_of_le (Nat.lt_two_pow_self) hl1
  have hlog := s238_log_big l hl60
  have hsq : l + 49 ≤ (l + 49) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hkbig : 2 ^ 46 * (l + 49) ^ 2 + 2 ≤ k := hlog.trans hl1
  have hk1024 : 1024 ≤ k := by omega
  have hnc := s229b_n_cast hn
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hkR : (1024 : ℝ) ≤ k := by exact_mod_cast hk1024
  have h2k : 64 ≤ 2 ^ k := by
    calc 64 = 2 ^ 6 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hP : 64 * k ≤ k * 2 ^ k := by nlinarith
  have hn2 : n = 2 * (k * 2 ^ k) := by rw [hn, pow_succ]; ring
  have hnn : k + m + 2 ≤ n := by omega
  obtain ⟨hg1, hg2, hρ1, hρ2, hρ5⟩ := s238_rho_bounds (k := k) (m := m) (by omega) (by omega)
  obtain ⟨hμa, hμb⟩ := s238_mu_bounds (n := n) (m := m) hk hl1 hm hn
  obtain ⟨ha1, ha2⟩ := s238_a_bounds (n := n) (m := m) hl1 hl2 hm hn
  -- the parameters
  have hw : 0 < 2 ^ 21 * (l + 49) := by positivity
  have hw2 : 16 * (2 ^ 21 * (l + 49)) ^ 2 = 2 ^ 46 * (l + 49) ^ 2 := by ring
  have hdiv : ((k / 2 : ℕ) : ℝ) ≤ (k : ℝ) / 2 := Nat.cast_div_le
  have hh0 : ((k + k / 2 : ℕ) : ℝ) ≤ 3 / 2 * k := by push_cast; linarith
  have hgood := s231_pr_good (f := f) (j := l + 2) (smin := 2 * l + 16)
    (h1 := 3 * k) (s0 := k - 18) (s1 := k + l + 30) hω (by omega) (by omega) hnn (by omega)
    (w := 2 ^ 21 * (l + 49)) (h0 := k + k / 2) (s := (k : ℝ) / 4) (ε := 1 / 16) hw
    (by rw [hw2]; omega) (by rw [hw2]; omega) (by omega) (by omega) (by omega) (by positivity)
    (by linarith) (by push_cast; linarith) (by norm_num)
    (fun bb kk hbk hkk => s238_eps_le hk hl1 hl2 hm hn bb kk hbk hkk)
  refine le_trans ?_ hgood
  -- abbreviations
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = s238_rhoK k m := ⟨_, rfl⟩
  obtain ⟨t, htdef⟩ : ∃ t : ℕ, t = n - (k + m) - 1 := ⟨_, rfl⟩
  obtain ⟨N', hNdef⟩ : ∃ N' : ℕ, N' = n - (k + m) := ⟨_, rfl⟩
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = s238_delta n k m (2 ^ 21 * (l + 49)) (2 * l + 16) (k - 18)
    (k + l + 30) ((k : ℝ) / 4) (1 / 16) := ⟨_, rfl⟩
  rw [← hρdef] at hρ1 hρ2 hρ5 hμa hμb ⊢
  rw [← htdef] at hμa hμb ⊢
  rw [← hNdef, ← hδdef]
  have ht1 : t + 1 = N' := by omega
  -- `δ ≤ 3/16`
  have hδ : δ ≤ 3 / 16 := by
    rw [hδdef]
    unfold s238_delta
    rw [← hρdef, ← htdef]
    have e1 : k + l + 30 - (k - 18) = l + 48 := by omega
    rw [e1]
    have hT1 := s238_aux1 hkR hμb
    have hT2 := s238_aux2 l
    linarith
  -- the bracket
  have hM2 : (1 / 2 : ℝ) ^ (m + 2) = (1 / 2 : ℝ) ^ m * (1 / 4) := by rw [pow_add]; norm_num
  have hm0 : (0 : ℝ) < (1 / 2 : ℝ) ^ m := by positivity
  have htn : (t : ℝ) ≤ n := by
    have : t ≤ n := by omega
    exact_mod_cast this
  have hBr : 1 / 4 ≤ ρ * (1 - δ) - (t : ℝ) * (1 / 2 : ℝ) ^ (m + 2) := by
    rw [hM2]
    rw [← mul_assoc]
    exact s238_aux3 hρ1 hδ (mul_le_mul_of_nonneg_right htn hm0.le) ha2
  -- `N' 2^{-(m+2)} ≥ 1/8`
  have hNM : 1 / 8 ≤ (N' : ℝ) * (1 / 2 : ℝ) ^ (m + 2) := by
    rw [hM2]
    have hN2 : (n : ℝ) ≤ 2 * N' := by
      have : n ≤ 2 * N' := by omega
      exact_mod_cast this
    exact s238_aux4 hm0.le hN2 ha1
  -- `ρ^{t-1} ≥ (1 - 2^{-k})^{N'} e^{-16}`
  have hm2 : m - 2 + 2 = m := by omega
  have hc := s230_cprime (j := m - 2) hk hl1 hl2 (by omega) hn
  rw [hm2, ← hNdef] at hc
  have hA1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hB1 : (1 / 2 : ℝ) ^ (m - 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hEk0 : 0 ≤ (1 - (1 / 2 : ℝ) ^ k) ^ N' := pow_nonneg (by linarith) _
  have hRt : (1 - (1 / 2 : ℝ) ^ k) ^ N' * exp (-16) ≤ ρ ^ (t - 1) := by
    have h1 : ρ ^ N' ≤ ρ ^ (t - 1) :=
      pow_le_pow_of_le_one (by linarith) hρ2 (by omega)
    have h2 : ((1 - (1 / 2 : ℝ) ^ k) * (1 - (1 / 2 : ℝ) ^ (m - 2))) ^ N' ≤ ρ ^ N' :=
      pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith)) hρ5 N'
    rw [mul_pow] at h2
    exact (mul_le_mul_of_nonneg_left hc hEk0).trans (h2.trans h1)
  have hRt0 : 0 ≤ ρ ^ (t - 1) := pow_nonneg (by linarith) _
  have hNM0 : 0 ≤ (N' : ℝ) * (1 / 2 : ℝ) ^ (m + 2) := by positivity
  have hP0 : 0 ≤ (1 / 2 : ℝ) ^ ((k + m) * k + 2 * m) := by positivity
  have hexp0 : 0 < exp (-16 : ℝ) := exp_pos _
  unfold s235_pi
  rw [← hNdef, pow_add (1 / 2 : ℝ) ((k + m) * k + 2 * m) (m + 2)]
  calc (1 / 2 : ℝ) ^ ((k + m) * k + 2 * m) * (1 - (1 / 2 : ℝ) ^ k) ^ N' * (exp (-16) / 32)
      = (1 / 2 : ℝ) ^ ((k + m) * k + 2 * m) *
          (1 / 8 * ((1 - (1 / 2 : ℝ) ^ k) ^ N' * exp (-16) * (1 / 4))) := by ring
    _ ≤ (1 / 2 : ℝ) ^ ((k + m) * k + 2 * m) * ((N' : ℝ) * (1 / 2 : ℝ) ^ (m + 2) *
          (ρ ^ (t - 1) * (ρ * (1 - δ) - (t : ℝ) * (1 / 2 : ℝ) ^ (m + 2)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hNM (mul_le_mul hRt hBr (by norm_num) hRt0)
          (by positivity) hNM0) hP0
    _ = _ := by ring

section params2

variable {a : ℕ}

/-- **Some good configuration exists with probability at least `e^{-36}/245760`**, at
`n = k 2^{k+1}`, `m = k + l + 1`. -/
theorem s231_W_pos (f : Bool) (hk : 64 ≤ a + 1) (hbig : 6144 * (a + 1) ^ 6 ≤ 2 ^ (a + 1))
    (hl1 : 2 ^ l ≤ a + 1) (hl2 : a + 1 < 2 ^ (l + 1)) (hl3 : (l + 1) ^ 2 ≤ a + 1)
    (hl60 : 60 ≤ l) (hn : n = (a + 1) * 2 ^ (a + 1 + 1)) :
    exp (-36) / 245760 ≤
      pr (1 / 2) (fun x => s231_W f (l + 2) (2 * l + 16) (3 * (a + 1)) (a + 1 - 18)
        (a + 1 + l + 30) n (a + 1) (a + 1 + l + 1) x ≠ 0) := by
  obtain ⟨hfirst, hsec⟩ := s231_window f hk hbig hl1 hl2 hl3 hn
  have hpz := s231_pz_W (n := n) (f := f) (j := l + 2) (smin := 2 * l + 16)
    (h1 := 3 * (a + 1)) (s0 := a + 1 - 18) (s1 := a + 1 + l + 30) (k := a + 1)
    (m := a + 1 + l + 1)
  have hgood : ∀ ω ∈ s062Cfg n (s235_sz (a + 1) (a + 1 + l + 1)),
      s235_pi n (a + 1) (a + 1 + l + 1) * (exp (-16) / 32) ≤
        pr (1 / 2) (s231_Good f (l + 2) (2 * l + 16) (3 * (a + 1)) (a + 1 - 18)
          (a + 1 + l + 30) ω) := fun ω hω =>
    s231_good_ge f hk hl1 hl2 hl60 rfl hn hω
  have hZ := s231_ex_W_ge hgood
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ,
    N = ((s062Cfg n (s235_sz (a + 1) (a + 1 + l + 1))).card : ℝ) := ⟨_, rfl⟩
  obtain ⟨pp, hπdef⟩ : ∃ pp : ℝ, pp = s235_pi n (a + 1) (a + 1 + l + 1) := ⟨_, rfl⟩
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ, P = pr (1 / 2) (fun x => s231_W f (l + 2) (2 * l + 16)
    (3 * (a + 1)) (a + 1 - 18) (a + 1 + l + 30) n (a + 1) (a + 1 + l + 1) x ≠ 0) := ⟨_, rfl⟩
  obtain ⟨S2, hS2def⟩ : ∃ S2 : ℝ,
    S2 = ex (1 / 2) (fun x => s231_Y f n (a + 1) (a + 1 + l + 1) x ^ 2) := ⟨_, rfl⟩
  obtain ⟨EZ, hEZdef⟩ : ∃ EZ : ℝ, EZ = ex (1 / 2) (s231_W f (l + 2) (2 * l + 16)
    (3 * (a + 1)) (a + 1 - 18) (a + 1 + l + 30) n (a + 1) (a + 1 + l + 1)) := ⟨_, rfl⟩
  rw [← hNdef, ← hπdef] at hfirst hsec
  rw [← hS2def] at hsec
  rw [← hNdef, ← hπdef, ← hEZdef] at hZ
  rw [← hPdef, ← hS2def, ← hEZdef] at hpz
  rw [← hPdef]
  have hP0 : 0 ≤ P := by rw [hPdef]; exact pr_nonneg (by norm_num) (by norm_num) _
  have hNp : 0 < N * pp := lt_of_lt_of_le (by positivity) hfirst
  clear hNdef hπdef hPdef hS2def hEZdef hgood
  have hEZ : N * pp * (exp (-16) / 32) ≤ EZ := by
    calc N * pp * (exp (-16) / 32) = N * (pp * (exp (-16) / 32)) := by ring
      _ ≤ EZ := hZ
  have hmain : (N * pp * (exp (-16) / 32)) ^ 2 ≤ (27 * (N * pp) + 24 * (N * pp) ^ 2) * P := by
    calc (N * pp * (exp (-16) / 32)) ^ 2 ≤ EZ ^ 2 :=
          pow_le_pow_left₀ (by positivity) hEZ 2
      _ ≤ S2 * P := hpz
      _ ≤ _ := mul_le_mul_of_nonneg_right hsec hP0
  have hfin := s231_final (a := N * pp) (c := exp (-16) / 32) (P := P) (e0 := exp (-4) / 8)
    (c0 := exp (-16) / 32) (by positivity) hfirst (by positivity) le_rfl hmain
  refine le_trans ?_ hfin
  have he4 : exp (-4) ≤ 1 := exp_le_one_iff.2 (by norm_num)
  have he36 : exp (-36) = exp (-4) * exp (-16) ^ 2 := by
    rw [← exp_natCast_mul, ← exp_add]; norm_num
  have hpos : 0 < exp (-4) := exp_pos _
  have hpos16 : 0 < exp (-16) := exp_pos _
  rw [le_div_iff₀ (by positivity), he36]
  have : exp (-4) * exp (-16) ^ 2 / 245760 * (27 + 24 * (exp (-4) / 8)) ≤
      exp (-4) * exp (-16) ^ 2 / 245760 * 30 :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  nlinarith [this]

end params2

end Modal.S231
