import Maths.Random.S231SigmaGood

/-!
# S231σ, part 8: some good configuration exists with probability at least `e^{-36}/1024`

Source: the monograph, chapter 14, proof of Theorem 14.40(b) (`\stno{231}`), with the parameters
of Theorems 229 and 238 in Lean: `k = a + 1`, `l = ⌊log₂ k⌋` (`2^l ≤ k < 2^{l+1}`, `l ≥ 60`),
`m = k + l + 1`, `n = k 2^{k+1}`, `h₀ = ⌊17k/10⌋`, `h₁ = ⌊23k/10⌋`, `s₀ = k - 18`,
`s₁ = k + l + 30`, `t_b = k/48`, and in the proof `w = 2^{21} (l + 49)`, `smin = 2l + 16`,
`s = k/4`, `ε = 1/16`.

* `s231sg_eps_le`: the bulk error `ε₃` and the N2 error are at most `g^{|B|}/16` (from
  `s238_eps_le`);
* `s231sg_good_ge`: `P(Good ω) ≥ π e^{-16}/2` for every configuration `ω` (`π = P(F_ω)`);
* `s231sg_W_pos`: `P(W ≠ 0) ≥ e^{-36}/1024` (Paley–Zygmund with `s231_window`:
  `E[Y] ≥ e^{-4}/8`, `E[Y²] ≤ 27 E[Y] + 24 E[Y]²`).

## Not formalised

The book's constants `0.0402` and `0.0213`.
-/

namespace Modal.S231

open Finset Real Modal.Random Modal.S045 Modal.GenSM Modal.S229B Modal.S235 Modal.S230
  Modal.S234 Modal.S238

variable {n k l m : ℕ}

/-- **The errors of the bulk and of N2 are small.** -/
lemma s231sg_eps_le (hk : 64 ≤ k) (hl1 : 2 ^ l ≤ k) (hl2 : k < 2 ^ (l + 1))
    (hm : m = k + l + 1) (hn : n = k * 2 ^ (k + 1)) (bb kk : ℕ)
    (hbk : bb + kk = n - (k + m)) (hk1 : 1 ≤ kk) (hkk : kk ≤ 3 * k) :
    s238_gK k m ^ bb * (6 * (((k + m : ℕ) : ℝ) + kk) * (1 / 2 : ℝ) ^ (2 * l + 16)) +
      s231sg_eps3 n bb (k - 18) (k + l + 30) (s238_gK k m) ≤ s238_gK k m ^ bb * (1 / 16) := by
  have hlk : l < k := lt_of_lt_of_le (Nat.lt_two_pow_self) hl1
  have h := s238_eps_le hk hl1 hl2 hm hn bb (kk - 1) (by omega) (by omega)
  obtain ⟨hg1, -, -, -, -⟩ := s238_rho_bounds (k := k) (m := m) (by omega) (by omega)
  obtain ⟨g, hgdef⟩ : ∃ g : ℝ, g = s238_gK k m := ⟨_, rfl⟩
  rw [← hgdef] at hg1 h ⊢
  have hgb : 0 ≤ g ^ bb := pow_nonneg (by linarith) _
  have hq : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (2 * l + 16) := by positivity
  have hkk' : ((kk - 1 : ℕ) : ℝ) = kk - 1 := by push_cast [hk1]; ring
  have hK0 : (0 : ℝ) ≤ ((k + m : ℕ) : ℝ) := Nat.cast_nonneg _
  have hkk0 : (0 : ℝ) ≤ kk := Nat.cast_nonneg _
  have hT1 : g ^ bb * (6 * (((k + m : ℕ) : ℝ) + kk) * (1 / 2 : ℝ) ^ (2 * l + 16)) ≤
      g ^ bb * ((4 * (((k + m : ℕ) : ℝ) + ((kk - 1 : ℕ) : ℝ)) + 4 +
        4 * (((k + m + 1 : ℕ) : ℝ) + ((kk - 1 : ℕ) : ℝ))) * (1 / 2 : ℝ) ^ (2 * l + 16)) := by
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hq) hgb
    rw [hkk']; push_cast; linarith
  have hT2 : s231sg_eps3 n bb (k - 18) (k + l + 30) g ≤
      s238_eps3 n bb (k - 18) (k + l + 30) g := by
    unfold s231sg_eps3 s238_eps3
    have hq12 : (1 / 2 : ℝ) ^ (k - 18 + 16) ≤ (1 / 2 : ℝ) ^ (k - 18 + 12) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hq0 : (1 / 2 : ℝ) ^ (k - 18 + 12) ≤ (1 / 2) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h1 : (g - (1 / 2 : ℝ) ^ (k - 18 + 12)) ^ bb ≤ (g - (1 / 2 : ℝ) ^ (k - 18 + 16)) ^ bb :=
      pow_le_pow_left₀ (by norm_num at hq0; linarith) (by linarith) bb
    have h2 : (0 : ℝ) ≤ (g - (1 / 2 : ℝ) ^ (k - 18 + 12)) ^ bb :=
      pow_nonneg (by norm_num at hq0; linarith) bb
    have h3 : (0 : ℝ) ≤ (bb : ℝ) * ((1 / 2 : ℝ) ^ (k + l + 30) * g ^ (bb - 1)) := by
      have : 0 ≤ g ^ (bb - 1) := pow_nonneg (by linarith) _
      positivity
    have h4 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left h1 h4]
  linarith

lemma s231sg_aux1 {x k : ℝ} (hk : 2048 ≤ k) (hx : x ≤ 128 / 63 * k + 1) :
    x / (k / 4) ^ 2 ≤ 1 / 32 := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- **Every configuration is good with probability at least `π e^{-16}/2`.** -/
theorem s231sg_good_ge (f : Bool) (hk : 64 ≤ k) (hl1 : 2 ^ l ≤ k) (hl2 : k < 2 ^ (l + 1))
    (hl60 : 60 ≤ l) (hm : m = k + l + 1) (hn : n = k * 2 ^ (k + 1))
    {ω : Fin 4 → Finset (Fin n)} (hω : ω ∈ s062Cfg n (s235_sz k m)) :
    s235_pi n k m * (exp (-16) / 2) ≤
      pr (1 / 2) (s231sg_Good f (17 * k / 10) (23 * k / 10) (k - 18) (k + l + 30)
        ((k : ℝ) / 48) ω) := by
  have hlk : l < k := lt_of_lt_of_le (Nat.lt_two_pow_self) hl1
  have hlog := s238_log_big l hl60
  have hkbig : 2 ^ 46 * (l + 49) ^ 2 + 2 ≤ k := hlog.trans hl1
  have hsq : l + 49 ≤ (l + 49) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hk1024 : 2 ^ 46 ≤ k := by nlinarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hkR : (2 ^ 46 : ℝ) ≤ k := by exact_mod_cast hk1024
  have hlR : 2 ^ 46 * ((l : ℝ) + 49) ≤ k := by
    have : 2 ^ 46 * (l + 49) ≤ k := by nlinarith
    exact_mod_cast this
  have h2k : 64 ≤ 2 ^ k := by
    calc 64 = 2 ^ 6 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hP : 64 * k ≤ k * 2 ^ k := by nlinarith
  have hn2 : n = 2 * (k * 2 ^ k) := by rw [hn, pow_succ]; ring
  obtain ⟨hg1, -, hρ1, hρ2, hρ5⟩ := s238_rho_bounds (k := k) (m := m) (by omega) (by omega)
  obtain ⟨hμa, hμb⟩ := s238_mu_bounds (n := n) (m := m) hk hl1 hm hn
  -- `μ` for `n - (k + m)` points
  have hN1 : n - (k + m) = (n - (k + m) - 1) + 1 := by omega
  obtain ⟨μ, hμdef⟩ : ∃ μ : ℝ,
      μ = ((n - (k + m) : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ (k - 1 + 1) / s238_rhoK k m) := ⟨_, rfl⟩
  have hκρ0 : 0 ≤ (1 / 2 : ℝ) ^ (k - 1 + 1) / s238_rhoK k m := by
    have : 0 < s238_rhoK k m := by linarith
    positivity
  have hκρ1 : (1 / 2 : ℝ) ^ (k - 1 + 1) / s238_rhoK k m ≤ 1 := by
    rw [div_le_one (by linarith)]
    have : (1 / 2 : ℝ) ^ (k - 1 + 1) ≤ (1 / 2) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith
  have hμsplit : μ = ((n - (k + m) - 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ (k - 1 + 1) / s238_rhoK k m) +
      (1 / 2 : ℝ) ^ (k - 1 + 1) / s238_rhoK k m := by
    rw [hμdef, hN1]; push_cast; ring
  have hμlo : 2 * (k : ℝ) - 1 ≤ μ := by rw [hμsplit]; linarith
  have hμhi : μ ≤ 128 / 63 * k + 1 := by rw [hμsplit]; linarith
  -- the parameters
  have hw : 0 < 2 ^ 21 * (l + 49) := by positivity
  have hw2 : 16 * (2 ^ 21 * (l + 49)) ^ 2 = 2 ^ 46 * (l + 49) ^ 2 := by ring
  have h17 : ((17 * k / 10 : ℕ) : ℝ) ≤ 17 * (k : ℝ) / 10 := by
    have h := (Nat.cast_div_le : ((17 * k / 10 : ℕ) : ℝ) ≤ ((17 * k : ℕ) : ℝ) / ((10 : ℕ) : ℝ))
    push_cast at h; linarith
  have h17' : 17 * (k : ℝ) / 10 - 1 ≤ ((17 * k / 10 : ℕ) : ℝ) := by
    have h : 17 * k ≤ 10 * (17 * k / 10) + 9 := by omega
    have h' : (17 : ℝ) * k ≤ 10 * ((17 * k / 10 : ℕ) : ℝ) + 9 := by exact_mod_cast h
    linarith
  have h23 : 23 * (k : ℝ) / 10 - 1 ≤ ((23 * k / 10 : ℕ) : ℝ) := by
    have h : 23 * k ≤ 10 * (23 * k / 10) + 9 := by omega
    have h' : (23 : ℝ) * k ≤ 10 * ((23 * k / 10 : ℕ) : ℝ) + 9 := by exact_mod_cast h
    linarith
  have h23' : ((23 * k / 10 : ℕ) : ℝ) ≤ 23 * (k : ℝ) / 10 := by
    have h := (Nat.cast_div_le : ((23 * k / 10 : ℕ) : ℝ) ≤ ((23 * k : ℕ) : ℝ) / ((10 : ℕ) : ℝ))
    push_cast at h; linarith
  have hk1c : ((k - 1 : ℕ) : ℝ) = k - 1 := by push_cast [(by omega : 1 ≤ k)]; ring
  have hm1c : ((m - 1 : ℕ) : ℝ) = k + l := by
    rw [hm, show k + l + 1 - 1 = k + l by omega]; push_cast; ring
  have hgood := s231sg_pr_good (f := f) (n := n) (k := k) (m := m) (h0 := 17 * k / 10)
    (h1 := 23 * k / 10) (s0 := k - 18) (s1 := k + l + 30) (tb := (k : ℝ) / 48) hω
    (by omega) (by omega) (w := 2 ^ 21 * (l + 49)) (smin := 2 * l + 16) (s := (k : ℝ) / 4)
    (ε := 1 / 16) (by positivity) hw (by rw [hw2]; omega) (by rw [hw2]; omega)
    (by rw [hw2]; omega) (by omega) (by omega) (by rw [hk1c]; linarith)
    (by rw [hm1c]; push_cast; linarith) (by push_cast; linarith) (by positivity)
    (by rw [← hμdef]; linarith) (by rw [← hμdef]; linarith) (by norm_num)
    (fun bb kk hbk hk0 hkk => s231sg_eps_le hk hl1 hl2 hm hn bb kk hbk (by omega)
      (by omega))
  refine le_trans ?_ hgood
  -- `δ ≤ 1/2`
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = s238_rhoK k m := ⟨_, rfl⟩
  obtain ⟨N', hNdef⟩ : ∃ N' : ℕ, N' = n - (k + m) := ⟨_, rfl⟩
  have hδ : s231sg_delta n k m (2 ^ 21 * (l + 49)) (23 * k / 10) (k - 18) (k + l + 30)
      ((k : ℝ) / 4) (1 / 16) ((k : ℝ) / 48) ≤ 1 / 2 := by
    unfold s231sg_delta
    rw [← hμdef]
    have e1 : k + l + 30 - (k - 18) = l + 48 := by omega
    rw [e1]
    have hT1 := s231sg_aux1 (by linarith) hμhi
    have hT2 := s238_aux2 l
    have hT2' : 256 * ((l + 48 : ℕ) : ℝ) * (2 / ((2 ^ 21 * (l + 49) : ℕ) : ℝ)) ≤
        (12 * ((2 * l + 16 : ℕ) : ℝ) + 32768 * ((l + 48 : ℕ) : ℝ)) *
          (2 / ((2 ^ 21 * (l + 49) : ℕ) : ℝ)) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have : (0 : ℝ) ≤ ((2 * l + 16 : ℕ) : ℝ) := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ ((l + 48 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    have hnum : ((k - 1 : ℕ) : ℝ) + ((m - 1 : ℕ) : ℝ) + ((23 * k / 10 : ℕ) : ℝ) ≤ 6 * k := by
      rw [hk1c, hm1c]
      have : (l : ℝ) ≤ k := by exact_mod_cast hlk.le
      linarith
    have hT3 := s238sg_aux5 (by linarith) hnum
    linarith
  -- `ρ^{N'} ≥ (1 - 2^{-k})^{N'} e^{-16}`
  have hm2 : m - 2 + 2 = m := by omega
  have hc := s230_cprime (j := m - 2) hk hl1 hl2 (by omega) hn
  rw [hm2] at hc
  have hA1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hB1 : (1 / 2 : ℝ) ^ (m - 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hEk0 : 0 ≤ (1 - (1 / 2 : ℝ) ^ k) ^ (n - (k + m)) := pow_nonneg (by linarith) _
  have hRt : (1 - (1 / 2 : ℝ) ^ k) ^ (n - (k + m)) * exp (-16) ≤
      s238_rhoK k m ^ (n - (k + m)) := by
    have h2 : ((1 - (1 / 2 : ℝ) ^ k) * (1 - (1 / 2 : ℝ) ^ (m - 2))) ^ (n - (k + m)) ≤
        s238_rhoK k m ^ (n - (k + m)) :=
      pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith)) hρ5 _
    rw [mul_pow] at h2
    exact (mul_le_mul_of_nonneg_left hc hEk0).trans h2
  have hP0 : 0 ≤ (1 / 2 : ℝ) ^ ((k + m) * k + 2 * m) := by positivity
  unfold s235_pi
  calc (1 / 2 : ℝ) ^ ((k + m) * k + 2 * m) * (1 - (1 / 2 : ℝ) ^ k) ^ (n - (k + m)) *
        (exp (-16) / 2)
      = (1 / 2 : ℝ) ^ ((k + m) * k + 2 * m) *
          ((1 - (1 / 2 : ℝ) ^ k) ^ (n - (k + m)) * exp (-16)) * (1 / 2) := by ring
    _ ≤ (1 / 2 : ℝ) ^ ((k + m) * k + 2 * m) * s238_rhoK k m ^ (n - (k + m)) *
          (1 - s231sg_delta n k m (2 ^ 21 * (l + 49)) (23 * k / 10) (k - 18) (k + l + 30)
            ((k : ℝ) / 4) (1 / 16) ((k : ℝ) / 48)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hRt hP0) (by linarith) (by norm_num)
          (mul_nonneg hP0 (pow_nonneg (by linarith) _))

/-- **Some good configuration exists with probability at least `e^{-36}/1024`**, at
`n = k 2^{k+1}`, `m = k + l + 1`. -/
theorem s231sg_W_pos {a : ℕ} (f : Bool) (hk : 64 ≤ a + 1)
    (hbig : 6144 * (a + 1) ^ 6 ≤ 2 ^ (a + 1)) (hl1 : 2 ^ l ≤ a + 1) (hl2 : a + 1 < 2 ^ (l + 1))
    (hl3 : (l + 1) ^ 2 ≤ a + 1) (hl60 : 60 ≤ l) (hn : n = (a + 1) * 2 ^ (a + 1 + 1)) :
    exp (-36) / 1024 ≤
      pr (1 / 2) (fun x => s231sg_W f (17 * (a + 1) / 10) (23 * (a + 1) / 10) (a + 1 - 18)
        (a + 1 + l + 30) (((a + 1 : ℕ) : ℝ) / 48) n (a + 1) (a + 1 + l + 1) x ≠ 0) := by
  obtain ⟨hfirst, hS⟩ := s231_window (n := n) f hk hbig hl1 hl2 hl3 hn
  have hpz := s231sg_pz (n := n) (f := f) (h0 := 17 * (a + 1) / 10) (h1 := 23 * (a + 1) / 10)
    (s0 := a + 1 - 18) (s1 := a + 1 + l + 30) (tb := ((a + 1 : ℕ) : ℝ) / 48) (k := a + 1)
    (m := a + 1 + l + 1)
  have hgood : ∀ ω ∈ s062Cfg n (s235_sz (a + 1) (a + 1 + l + 1)),
      s235_pi n (a + 1) (a + 1 + l + 1) * (exp (-16) / 2) ≤
        pr (1 / 2) (s231sg_Good f (17 * (a + 1) / 10) (23 * (a + 1) / 10) (a + 1 - 18)
          (a + 1 + l + 30) (((a + 1 : ℕ) : ℝ) / 48) ω) :=
    fun ω hω => s231sg_good_ge f hk hl1 hl2 hl60 rfl hn hω
  have hW := s231sg_ex_W_ge hgood
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ,
      N = ((s062Cfg n (s235_sz (a + 1) (a + 1 + l + 1))).card : ℝ) := ⟨_, rfl⟩
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ, P = pr (1 / 2) (fun x => s231sg_W f (17 * (a + 1) / 10)
      (23 * (a + 1) / 10) (a + 1 - 18) (a + 1 + l + 30) (((a + 1 : ℕ) : ℝ) / 48) n (a + 1)
      (a + 1 + l + 1) x ≠ 0) := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by rw [hPdef]; exact pr_nonneg (by norm_num) (by norm_num) _
  rw [← hNdef] at hfirst hS hW
  rw [← hPdef] at hpz ⊢
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = N * s235_pi n (a + 1) (a + 1 + l + 1) := ⟨_, rfl⟩
  rw [← hA] at hfirst hS
  rw [← mul_assoc, ← hA] at hW
  have hA0 : 0 ≤ A := le_trans (by positivity) hfirst
  have hmain : (A * (exp (-16) / 2)) ^ 2 ≤ (27 * A + 24 * A ^ 2) * P := by
    calc (A * (exp (-16) / 2)) ^ 2 ≤ ex (1 / 2) (s231sg_W f (17 * (a + 1) / 10)
          (23 * (a + 1) / 10) (a + 1 - 18) (a + 1 + l + 30) (((a + 1 : ℕ) : ℝ) / 48) n (a + 1)
          (a + 1 + l + 1)) ^ 2 := pow_le_pow_left₀ (by positivity) hW 2
      _ ≤ _ := hpz
      _ ≤ _ := mul_le_mul_of_nonneg_right hS hP0
  have hfin := s231_final (a := A) (c := exp (-16) / 2) (P := P) (e0 := exp (-4) / 8)
    (c0 := exp (-16) / 2) (by positivity) hfirst (by positivity) le_rfl hmain
  refine le_trans ?_ hfin
  have he4 : exp (-4) ≤ 1 / 13 := by
    rw [exp_neg, one_div]
    refine inv_anti₀ (by norm_num) ?_
    have := Real.quadratic_le_exp_of_nonneg (x := 4) (by norm_num)
    linarith
  have he36 : exp (-36) = exp (-4) * exp (-16) ^ 2 := by
    rw [← exp_natCast_mul, ← exp_add]; norm_num
  have hpos : 0 < exp (-4) := exp_pos _
  have hpos16 : 0 < exp (-16) := exp_pos _
  rw [he36]
  have hden : 27 + 24 * (exp (-4) / 8) ≤ (32 : ℝ) := by linarith
  calc exp (-4) * exp (-16) ^ 2 / 1024 = exp (-4) * exp (-16) ^ 2 / 32 / 32 := by ring
    _ ≤ exp (-4) * exp (-16) ^ 2 / 32 / (27 + 24 * (exp (-4) / 8)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = exp (-4) / 8 * (exp (-16) / 2) ^ 2 / (27 + 24 * (exp (-4) / 8)) := by ring

end Modal.S231
