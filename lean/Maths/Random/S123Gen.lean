import Maths.Random.S123Part
import Maths.Random.S121Ev

/-!
# S123, part 3: presence from the sizes and the first moment

`s123_present_gen`: for one of the three cases (`J = ω j`) and a six-point frame whose absent
arrows are `y₁ → y₂` and the images of the forbidden pairs `s123P j` (`hF`), sizes
`s n = (k_X, k_Y, k_W, k_T)` with `k_T = ⌊0.9L⌋` (the `t` of Theorem 121) and core sizes
`1 ≤ k ≤ L` with `2^{-k} ≤ 5L/n`, the frame is present at `p = 1/2` as soon as the first moment
`E_low` tends to infinity.

The second moment is `s123_present_half` with `θ = 2^{(63/64)(L+1)}` (`s123_Lam`), `M = ⌈L⌉`,
the close pairs (`¬ s123far`) bounded by `s123_close` (`Cl = 2`), the clusters of `V` and of the
rest by `s121Ev` (`s121_ev_tendsto`, the same `t` and `b = 4M` as in Theorem 121), and the
partition by `s123_map`.
-/

namespace Modal.Random

open Finset Filter Topology

/-- The data. -/
noncomputable def s123D (j : Fin 3) (n : ℕ) (s : Fin 4 → ℕ) : S062Data n 4 3 :=
  s121D (s123P j) n s

/-- `ι = (1 - 5L/n)^{3u} (1 - 2^{-k_T})^u`. -/
noncomputable def s123ι (n : ℕ) (s : Fin 4 → ℕ) : ℝ :=
  (1 - 5 * s059L n / n) ^ (3 * ∑ a, s a) * (1 - (1 - 1 / 2 : ℝ) ^ s 3) ^ (∑ a, s a)

/-- The hypotheses on the sizes. -/
def s123SizeHyp (s : ℕ → Fin 4 → ℕ) (n : ℕ) : Prop :=
  s n 3 = s121t n ∧ ∀ i : Fin 3, 1 ≤ s n i.castSucc ∧ (s n i.castSucc : ℝ) ≤ s059L n ∧
    (1 / 2 : ℝ) ^ s n i.castSucc ≤ 5 * s059L n / n

/-- The consequences used below. -/
lemma s123_sizes {s : ℕ → Fin 4 → ℕ} (hs : ∀ᶠ n in atTop, s123SizeHyp s n) :
    ∀ᶠ n : ℕ in atTop, 128 ≤ s059L n ∧ 1 ≤ n ∧ 64 * s059L n ^ 3 ≤ n ∧
      s059L n ≤ s121M n ∧ (s121M n : ℝ) < s059L n + 1 ∧
      (∀ i, 1 ≤ s n i) ∧ (∀ i, s n i ≤ s121M n) ∧ ∑ a, s n a ≤ 4 * s121M n ∧
      ((∑ a, s n a : ℕ) : ℝ) ≤ 4 * s059L n ∧
      ((∑ i : Fin 3, s n i.castSucc : ℕ) : ℝ) ≤ 3 * s059L n ∧
      9 / 10 * s059L n - 1 ≤ s n 3 ∧
      (∀ i : Fin 3, (1 / 2 : ℝ) ^ s n i.castSucc ≤ 5 * s059L n / n) := by
  filter_upwards [hs, s121_sizes] with n h hz
  obtain ⟨hL, hn, hnL, -, -, -, -, -, ht1, ht1', ht2, j1, j2, -, -, -⟩ := hz
  obtain ⟨h3, hc⟩ := h
  have hcL : ∀ i : Fin 3, (s n i.castSucc : ℝ) ≤ s059L n := fun i => (hc i).2.1
  have hcM : ∀ i : Fin 3, s n i.castSucc ≤ s121M n := fun i => by
    have : (s n i.castSucc : ℝ) ≤ s121M n := (hcL i).trans j1
    exact_mod_cast this
  have htM : s n 3 ≤ s121M n := by
    have : (s n 3 : ℝ) ≤ s121M n := by rw [h3]; linarith
    exact_mod_cast this
  have hsum : ∑ a, s n a = s n 0 + s n 1 + s n 2 + s n 3 := Fin.sum_univ_four _
  have l0 : ((s n 0 : ℕ) : ℝ) ≤ s059L n := hcL 0
  have l1 : ((s n 1 : ℕ) : ℝ) ≤ s059L n := hcL 1
  have l2 : ((s n 2 : ℕ) : ℝ) ≤ s059L n := hcL 2
  have hsumR : ((∑ a, s n a : ℕ) : ℝ) ≤ 4 * s059L n := by
    rw [hsum]; push_cast; rw [h3]; linarith
  refine ⟨hL, hn, hnL, j1, j2, ?_, ?_, ?_, hsumR, ?_, by rw [h3]; exact ht1', fun i => (hc i).2.2⟩
  · intro i
    fin_cases i
    · exact (hc 0).1
    · exact (hc 1).1
    · exact (hc 2).1
    · change 1 ≤ s n 3
      rw [h3]; exact ht1
  · intro i
    fin_cases i
    · exact hcM 0
    · exact hcM 1
    · exact hcM 2
    · exact htM
  · have : ((∑ a, s n a : ℕ) : ℝ) ≤ 4 * s121M n := by linarith
    exact_mod_cast this
  · rw [Fin.sum_univ_three]; push_cast
    change ((s n 0 : ℕ) : ℝ) + ((s n 1 : ℕ) : ℝ) + ((s n 2 : ℕ) : ℝ) ≤ 3 * s059L n
    linarith

/-- **`ι → 1`.** -/
lemma s123_ι_tendsto {s : ℕ → Fin 4 → ℕ} (hs : ∀ᶠ n in atTop, s123SizeHyp s n) :
    Tendsto (fun n => s123ι n (s n)) atTop (𝓝 1) := by
  have h1 := s062_tendsto_L_pow 2 (b := 1) one_pos 60
  have h2 := s062_tendsto_L_pow 1 (b := 9 / 10) (by norm_num) 8
  have hlim : Tendsto (fun n : ℕ => (1 - 60 * (s059L n ^ 2 * (2 : ℝ) ^ (-(1 * s059L n)))) *
      (1 - 8 * (s059L n ^ 1 * (2 : ℝ) ^ (-(9 / 10 * s059L n))))) atTop (𝓝 1) := by
    have := ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub h2)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  · filter_upwards [s123_sizes hs, s062_ev_small 2 (b := 1) one_pos 60 (c := 1 / 2)
      (by norm_num), s062_ev_small 1 (b := 9 / 10) (by norm_num) 8 (c := 1 / 2) (by norm_num)]
      with n hz e1 e2
    obtain ⟨hL, hn, hnL, -, -, -, -, -, hu, -, ht1, -⟩ := hz
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hinv := s062_inv_n hn
    set u := ∑ a, s n a
    have hu0 : (0 : ℝ) ≤ u := by positivity
    have hL3 : s059L n ≤ s059L n ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    have hx : 5 * s059L n / n ≤ 1 := by rw [div_le_one hn0]; nlinarith
    have hA := Modal.S045.one_sub_pow_ge hx (3 * u)
    have hA' : 1 - 60 * (s059L n ^ 2 * (2 : ℝ) ^ (-(1 * s059L n))) ≤
        1 - ((3 * u : ℕ) : ℝ) * (5 * s059L n / n) := by
      rw [one_mul, ← hinv]
      push_cast
      have : (3 * (u : ℝ)) * (5 * s059L n / n) ≤ 3 * (4 * s059L n) * (5 * s059L n / n) := by
        gcongr
      have e : 3 * (4 * s059L n) * (5 * s059L n / n) = 60 * (s059L n ^ 2 * (n : ℝ)⁻¹) := by
        ring
      linarith
    have ht : (1 - 1 / 2 : ℝ) ^ s n 3 ≤ 2 * (2 : ℝ) ^ (-(9 / 10 * s059L n)) := by
      have := s062_half_pow_le (i := s n 3) (x := 9 / 10 * s059L n - 1) (by linarith)
      refine this.trans (le_of_eq ?_)
      rw [show -(9 / 10 * s059L n - 1) = -(9 / 10 * s059L n) + 1 by ring,
        Real.rpow_add (by norm_num), Real.rpow_one]; ring
    have ht1'' : (1 - 1 / 2 : ℝ) ^ s n 3 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hB := Modal.S045.one_sub_pow_ge ht1'' u
    have hB' : 1 - 8 * (s059L n ^ 1 * (2 : ℝ) ^ (-(9 / 10 * s059L n))) ≤
        1 - (u : ℝ) * (1 - 1 / 2 : ℝ) ^ s n 3 := by
      have hp : (0 : ℝ) ≤ (2 : ℝ) ^ (-(9 / 10 * s059L n)) := by positivity
      have : (u : ℝ) * (1 - 1 / 2 : ℝ) ^ s n 3 ≤ (4 * s059L n) * (2 * (2 : ℝ) ^ (-(9 / 10 *
          s059L n))) := mul_le_mul hu ht (by positivity) (by linarith)
      rw [pow_one]; linarith
    have hP1 : 0 ≤ 1 - 60 * (s059L n ^ 2 * (2 : ℝ) ^ (-(1 * s059L n))) := by linarith
    unfold s123ι
    exact mul_le_mul (hA'.trans hA) (hB'.trans hB) (by linarith) (by
      have : 0 ≤ 1 - 5 * s059L n / n := by linarith
      positivity)
  · filter_upwards [s123_sizes hs] with n hz
    obtain ⟨hL, hn, hnL, -⟩ := hz
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hL3 : s059L n ≤ s059L n ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    have hx : 5 * s059L n / n ≤ 1 := by rw [div_le_one hn0]; nlinarith
    have hx0 : 0 ≤ 5 * s059L n / n := by positivity
    have ht1 : (1 - 1 / 2 : ℝ) ^ s n 3 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have ht0 : (0 : ℝ) ≤ (1 - 1 / 2 : ℝ) ^ s n 3 := by positivity
    unfold s123ι
    have h1 : (1 - 5 * s059L n / n) ^ (3 * ∑ a, s n a) ≤ 1 :=
      pow_le_one₀ (by linarith) (by linarith)
    have h2 : (1 - (1 - 1 / 2 : ℝ) ^ s n 3) ^ (∑ a, s n a) ≤ 1 :=
      pow_le_one₀ (by linarith) (by linarith)
    have h0 : 0 ≤ (1 - (1 - 1 / 2 : ℝ) ^ s n 3) ^ (∑ a, s n a) := pow_nonneg (by linarith) _
    calc _ ≤ 1 * 1 := mul_le_mul h1 h2 h0 (by norm_num)
      _ = 1 := by norm_num

/-- `24 M (n 2^{-(7/4)M} + 4M 2^{-(7/8)M}) ≤ 1/4`. -/
lemma s123_W : ∀ᶠ n : ℕ in atTop, ∀ u : ℕ, u ≤ 4 * s121M n →
    24 * ((s121M n : ℝ) * (n * (1 / 2 : ℝ) ^ (7 / 4 * (s121M n : ℝ)) +
      (u : ℝ) * (1 / 2 : ℝ) ^ (7 / 8 * (s121M n : ℝ)))) ≤ 1 / 4 := by
  filter_upwards [s121_sizes, s062_ev_small 2 (b := 3 / 4) (by norm_num) 432 (c := 1 / 4)
    (by norm_num)] with n hz hsm u hu
  obtain ⟨hL, hn, -, -, -, -, -, -, -, -, -, j1, j2, -, -, -⟩ := hz
  set L := s059L n
  set M := s121M n
  have hA : (n : ℝ) * (1 / 2 : ℝ) ^ (7 / 4 * (M : ℝ)) ≤ (2 : ℝ) ^ (-(3 / 4 * L)) :=
    s059_n_half_le' hn (by linarith)
  have hB : (1 / 2 : ℝ) ^ (7 / 8 * (M : ℝ)) ≤ (2 : ℝ) ^ (-(3 / 4 * L)) := by
    rw [s059_half_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hP : (0 : ℝ) ≤ (2 : ℝ) ^ (-(3 / 4 * L)) := by positivity
  have hM0 : (0 : ℝ) ≤ M := by positivity
  have hM2 : (M : ℝ) ≤ 2 * L := by linarith
  have huR : (u : ℝ) ≤ 8 * L := by
    have : (u : ℝ) ≤ 4 * M := by exact_mod_cast hu
    linarith
  have hin : (n : ℝ) * (1 / 2 : ℝ) ^ (7 / 4 * (M : ℝ)) + u * (1 / 2 : ℝ) ^ (7 / 8 * (M : ℝ)) ≤
      9 * L * (2 : ℝ) ^ (-(3 / 4 * L)) := by
    have : (u : ℝ) * (1 / 2 : ℝ) ^ (7 / 8 * (M : ℝ)) ≤ (8 * L) * (2 : ℝ) ^ (-(3 / 4 * L)) :=
      mul_le_mul huR hB (by positivity) (by linarith)
    nlinarith
  have : 432 * (L ^ 2 * (2 : ℝ) ^ (-(3 / 4 * L))) ≤ 1 / 4 := hsm
  have hin0 : 0 ≤ (n : ℝ) * (1 / 2 : ℝ) ^ (7 / 4 * (M : ℝ)) +
      u * (1 / 2 : ℝ) ^ (7 / 8 * (M : ℝ)) := by positivity
  calc 24 * ((M : ℝ) * (n * (1 / 2 : ℝ) ^ (7 / 4 * (M : ℝ)) +
        (u : ℝ) * (1 / 2 : ℝ) ^ (7 / 8 * (M : ℝ))))
      ≤ 24 * ((2 * L) * (9 * L * (2 : ℝ) ^ (-(3 / 4 * L)))) := by gcongr
    _ = 432 * (L ^ 2 * (2 : ℝ) ^ (-(3 / 4 * L))) := by ring
    _ ≤ 1 / 4 := this

/-- **Presence from the sizes and the first moment.** -/
theorem s123_present_gen (j : Fin 3) (c : ℕ)
    (hF : ∀ a b, ¬ s017codeFrame 5 c a b ↔ (a = some 0 ∧ b = some 1) ∨
      ∃ e, a = some (s123f (s123P j e).1) ∧ b = some (s123f (s123P j e).2))
    (s : ℕ → Fin 4 → ℕ) (hs : ∀ᶠ n in atTop, s123SizeHyp s n)
    (hE : Tendsto (fun n => s062Elow (1 / 2) (s123D j n (s n)) (s123α (s n) j)
      (s123ι n (s n))) atTop atTop) :
    Modal.Present (1 / 2) (s017codeFrame 5 c) := by
  have hι := s123_ι_tendsto hs
  have hεv : ∀ᶠ n : ℕ in atTop, ∀ r : Fin 3,
      (1 - 1 / 2 : ℝ) ^ (s123D j n (s n)).s ((s123D j n (s n)).rq r).1 ≤ 5 * s059L n / n := by
    filter_upwards [s123_sizes hs] with n hz r
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h5⟩ := hz
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
    exact h5 r
  have hπv : ∀ᶠ n : ℕ in atTop, ∀ ω ∈ s062Cfg n (s123D j n (s n)).s,
      (1 - 1 / 2 : ℝ) ^ s123α (s n) j * s123ι n (s n) *
        s062e0 (1 - 1 / 2) (s123D j n (s n)).s (s123D j n (s n)).rq ^
          (n - ∑ a, (s123D j n (s n)).s a) ≤ pr (1 / 2) ((s123D j n (s n)).Good ω) := by
    filter_upwards [hεv, s123_sizes hs] with n hε hz
    obtain ⟨hL, hn, hnL, -⟩ := hz
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    intro ω hω
    have hL3 : s059L n ≤ s059L n ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    have h := s121_pr_ge (P := s123P j) (s123_P_ne3 j) hω hε (by positivity)
      (by rw [div_le_one hn0]; nlinarith)
    rw [s123_card_A j hω] at h
    exact h
  refine s123_present_half (m := 4) (R := 3) (s017codeFrame 5 c) (fun n => s123D j n (s n))
    (c := 63 / 64) (by norm_num) (by norm_num)
    (fun n x => s121Ev (s121t n) (4 * s121M n) x)
    (fun n => s123α (s n) j) (fun n => s123ι n (s n)) (fun _ => 2)
    (fun n => s123far (s121M n)) (K := 5) (by norm_num)
    (Eventually.of_forall fun n => s121_valid (s123P j) n _) ?_
    (hι.eventually (lt_mem_nhds one_pos)) hι hπv ?_ hεv ?_
    (Eventually.of_forall fun _ => by norm_num) ?_ ?_ ?_ ?_ s121_ev_tendsto
  · exact Eventually.of_forall fun n ω hω => s123_card_A j hω
  · filter_upwards [s123_sizes hs] with n hz
    obtain ⟨hL, -, -, -, -, -, -, -, hu, -⟩ := hz
    change ((∑ a, s n a : ℕ) : ℝ) ≤ 5 * s059L n
    linarith
  · -- the far pairs
    filter_upwards [s123_sizes hs] with n hz ω hω ω' hω' hfar
    obtain ⟨-, -, -, -, j2, -, hsM, hsum, -⟩ := hz
    exact s123_Lam j hsM hsum j2.le hω hω' hfar
  · -- the close pairs
    filter_upwards [s123_sizes hs, hπv, s123_W, hεv,
      hι.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hz hπ hW hε hι2
    obtain ⟨hL, hn, hnL, j1, j2, h1, hsM, hsum, hu, hc3, -, -⟩ := hz
    intro ω hω
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hM : 1 ≤ s121M n := by
      have : (1 : ℝ) ≤ s121M n := by linarith
      exact_mod_cast this
    have hU : (s062U ω).card ≤ 4 * s121M n := by rw [s062_card_U hω]; exact hsum
    -- `e₀^c ≥ 1/2`
    set e0 := s062e0 (1 - 1 / 2) (s n) s121rq
    have he0 : 1 - 3 * (5 * s059L n / n) ≤ e0 := by
      have := s062_e0_ge (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2) (by norm_num) (s n) s121rq
        (ε := 5 * s059L n / n) (fun r' => hε r')
      push_cast at this; exact this
    have hL3 : s059L n ≤ s059L n ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    have hx : 3 * (5 * s059L n / n) ≤ 1 := by
      rw [mul_div_assoc', div_le_one hn0]; nlinarith
    set cc := ∑ i : Fin 3, s n i.castSucc
    have he0c : 1 / 2 ≤ e0 ^ cc := by
      have h1 := Modal.S045.one_sub_pow_ge hx cc
      have h2 : (cc : ℝ) * (3 * (5 * s059L n / n)) ≤ 1 / 2 := by
        have : (cc : ℝ) * (3 * (5 * s059L n / n)) ≤ 3 * s059L n * (3 * (5 * s059L n / n)) :=
          mul_le_mul_of_nonneg_right hc3 (by positivity)
        have e : 3 * s059L n * (3 * (5 * s059L n / n)) = 45 * s059L n ^ 2 / n := by ring
        have : 45 * s059L n ^ 2 / n ≤ 1 / 2 := by rw [div_le_iff₀ hn0]; nlinarith
        linarith
      exact le_trans (by linarith) (h1.trans (pow_le_pow_left₀ (by linarith) he0 cc))
    have hιe : 1 / 4 ≤ s123ι n (s n) * e0 ^ cc := by nlinarith
    have hnu : ∑ a, s n a + cc ≤ n := by
      have : ((∑ a, s n a + cc : ℕ) : ℝ) ≤ n := by
        rw [Nat.cast_add]; nlinarith
      exact_mod_cast this
    have h := s123_close j hM (fun i => hsM i.castSucc) hω (s123_card_A j hω) (hπ ω hω) hnu
      hιe (hW _ hU)
    refine h.trans (le_of_eq ?_)
    change 2 * pr (1 / 2) (s121Good (s123P j) ω) = pr (1 / 2) (s121Good (s123P j) ω) * 2
    ring
  · filter_upwards [hE.eventually_gt_atTop 0] with n h using h
  · exact (tendsto_const_nhds (x := (2 : ℝ))).div_atTop hE
  · -- the partition
    filter_upwards [s123_sizes hs, hs] with n hz hs' x ω hω hG hEv
    obtain ⟨hL, hn, hnL, -, j2, h1, -, hsum, -⟩ := hz
    have hU : (s062U ω).card ≤ 4 * s121M n := by rw [s062_card_U hω]; exact hsum
    have hbn : 4 * s121M n ≤ n := by
      have hL3 : s059L n ≤ s059L n ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
      have : ((4 * s121M n : ℕ) : ℝ) ≤ n := by push_cast; nlinarith
      exact_mod_cast this
    have hEv' : s121Ev (s n 3) (4 * s121M n) x := by rw [hs'.1]; exact hEv
    exact s123_map j hF hω h1 hU hbn hG hEv'

end Modal.Random
