import Maths.Random.S132Loop
import Maths.Random.S132Ev
import Maths.Statements.S062Apply

/-!
# S132, part 4: the assembly

`s132_present`: a frame with (R1)–(R5) is present at `p = 1/2`. The second moment of `W''` is
the generic `s062_present_half` with the configuration of frame 15831: when `t` has no loop,
the data `s062D15831` and all its verified bounds (`s062_present15831_half`) unchanged; when `t`
has a loop, the data `s132DL` (forbidden pairs `S → S`, `C → S`, `T → C`, requirement (d4)),
whose forbidden arrows are a subset of those of 15831 (so the far-pair bound `s062_Λ15831_ev`
carries over) and whose `|A|` is smaller (so the first moment `s062_Elow15831_tendsto` carries
over). This is the book's list of three changes for a looped `t`. The partition on `G_ω` and
the event `s132Ev` is `s132_mapsOnto`; `Pr(¬ s132Ev) → 0` is `s132_notEv_tendsto`.
-/

namespace Modal.Random

open Finset Filter Topology

variable {m : ℕ} {RF : Option (Fin m) → Option (Fin m) → Prop} {P : S132D m}

/-! ## The size hypotheses shared by both cases (as in `s062_present15831_half`) -/

lemma s132_yL : ∀ᶠ n : ℕ in atTop, (s062y15831 n : ℝ) + 2 * (2 + Real.log (s059L n)) ≤
    s059L n := by
  filter_upwards [s062_sizes15831, s059_tendsto_L.eventually_ge_atTop 64] with n hs hL
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, y3, -, -⟩ := hs
  have hL0 : 0 < s059L n := by linarith
  have h8 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < s059L n / 8)
  rw [Real.log_div hL0.ne' (by norm_num)] at h8
  have : Real.log 8 ≤ 3 := by
    have : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9; linarith
  linarith

lemma s132_ι_pos : ∀ᶠ n : ℕ in atTop,
    0 < s062ι15831 (s062k15831 n) (s062c15831 n) (s062y15831 n) := by
  filter_upwards [s062_sizes15831] with n hs
  obtain ⟨-, -, -, -, -, -, -, -, -, -, y1, -, -, -⟩ := hs
  unfold s062ι15831
  have : (1 - 1 / 2 : ℝ) ^ s062y15831 n < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  exact pow_pos (by linarith) _

lemma s132_yk : ∀ᶠ n : ℕ in atTop, s062y15831 n ≤ s062k15831 n ∧
    s062y15831 n ≤ s062c15831 n := by
  filter_upwards [s062_sizes15831, s132_yL] with n hs hyL
  obtain ⟨-, -, k3, -, -, -, -, c3, -, -, -, -, -, -⟩ := hs
  constructor
  · have : (s062y15831 n : ℝ) ≤ s062k15831 n := by linarith
    exact_mod_cast this
  · have : (s062y15831 n : ℝ) ≤ s062c15831 n := by linarith
    exact_mod_cast this

lemma s132_ht : ∀ᶠ n : ℕ in atTop, ((∑ a, (s062D15831 n (s062k15831 n) (s062c15831 n)
    (s062y15831 n)).s a : ℕ) : ℝ) ≤ 4 * s059L n := by
  filter_upwards [s062_sizes15831, s132_yL, s059_tendsto_L.eventually_ge_atTop 64] with n hs hyL hL
  obtain ⟨-, k2, -, -, -, -, c2, -, -, -, -, -, -, -⟩ := hs
  rw [s062_t_15831]
  have : 0 ≤ Real.log (s059L n) := Real.log_nonneg (by linarith)
  push_cast; linarith

lemma s132_hε : ∀ᶠ n : ℕ in atTop, ∀ r, (1 - 1 / 2 : ℝ) ^ (s062D15831 n (s062k15831 n)
    (s062c15831 n) (s062y15831 n)).s ((s062D15831 n (s062k15831 n) (s062c15831 n)
    (s062y15831 n)).rq r).1 ≤ 4 * s059L n / n := by
  filter_upwards [s062_sizes15831, s059_tendsto_L.eventually_ge_atTop 16,
    eventually_ge_atTop 1] with n hs hL hn
  obtain ⟨-, -, -, -, k5, -, -, -, -, c5, -, y3, -, -⟩ := hs
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hL0 : 0 < s059L n := by linarith
  have hyL : (s062y15831 n : ℝ) ≤ s059L n := by
    have h8 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < s059L n / 8)
    rw [Real.log_div hL0.ne' (by norm_num)] at h8
    have : Real.log 8 ≤ 3 := by
      have : Real.log 8 = 3 * Real.log 2 := by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
      have := Real.log_two_lt_d9; linarith
    linarith
  intro r
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, le_div_iff₀ hn0]
  fin_cases r
  · change (1 / 2 : ℝ) ^ s062k15831 n * n ≤ 4 * s059L n
    linarith
  · change (1 / 2 : ℝ) ^ s062c15831 n * n ≤ 4 * s059L n
    linarith

lemma s132_mid : Tendsto (fun n => s062Mid (1 / 2) n ((s062D15831 n (s062k15831 n)
    (s062c15831 n) (s062y15831 n)).s (s062D15831 n (s062k15831 n) (s062c15831 n)
    (s062y15831 n)).a0) (s062i15831 n) (s062i15831 n) /
    s062Elow (1 / 2) (s062D15831 n (s062k15831 n) (s062c15831 n) (s062y15831 n))
      (s062α15831 (s062k15831 n) (s062c15831 n) (s062y15831 n))
      (s062ι15831 (s062k15831 n) (s062c15831 n) (s062y15831 n)) ^ 2) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr fun n => ?_
  simp [s062Mid]

/-! ## The case without a loop at `t` -/

theorem s132_present_noloop (H : S132Hyp RF P) (htl : P.tl = false) :
    Modal.Present (1 / 2) RF := by
  refine s062_present_half (m := 3) (R := 2) RF
    (fun n => s062D15831 n (s062k15831 n) (s062c15831 n) (s062y15831 n))
    (fun n x => s132Ev m (n / (m + 1)) (s062y15831 n)
      (s062k15831 n + s062c15831 n + s062y15831 n) x)
    (fun n => s062α15831 (s062k15831 n) (s062c15831 n) (s062y15831 n))
    (fun n => s062ι15831 (s062k15831 n) (s062c15831 n) (s062y15831 n)) s062i15831 s062i15831
    (K := 4) (by norm_num) (Eventually.of_forall fun n => s062_valid15831 _ _ _)
    (Eventually.of_forall fun n ω hω => s062_card_A15831 hω) s132_ι_pos s062_ι15831_tendsto
    ?_ s132_ht s132_hε s062_Λ15831_ev (Eventually.of_forall fun n => Nat.le_ceil _)
    s062_Elow15831_tendsto s132_mid ?_ (s132_notEv_tendsto m)
  · -- the probability of one configuration
    filter_upwards [s132_yk] with n hyk
    intro ω hω
    have h := s062_pr_15831_ge (p := 1 / 2) (by norm_num) (by norm_num) hyk.1 hyk.2 hω
    rw [s062_t_15831]
    exact h
  · -- a good configuration gives a partition
    filter_upwards [s062_sizes15831] with n hs
    obtain ⟨k1, -, -, -, -, c1, -, -, -, -, y1, -, -, -⟩ := hs
    intro x ω hω hG hE
    obtain ⟨c0, c1', c2, d01, d02, d12⟩ := s062_cfg3 hω
    simp only [s062D15831, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at c0 c1' c2 hG
    obtain ⟨hSS, hCS, hTC, hTT, hd1, hd2, hd3⟩ := hG
    have ne : ∀ X : Finset (Fin n), 1 ≤ X.card → X.Nonempty := fun X hX => by
      rw [← Finset.card_pos]; omega
    exact s132_mapsOnto H d01 d02 d12 (ne _ (by omega)) (ne _ (by omega)) (ne _ (by omega)) c2
      (by omega) hSS hCS hTC (fun _ => hTT) hd1 hd2 hd3
      (fun h => absurd (htl.symm.trans h) (by decide)) hE

/-! ## The case with a loop at `t` -/

/-- `|A ∩ A'|` for a looped `t` is at most that of frame 15831. -/
theorem s132_ΛL_ev : ∀ᶠ n : ℕ in atTop, ∀ ω ∈ s062Cfg n (s132DL n (s062k15831 n)
    (s062c15831 n) (s062y15831 n)).s, ∀ ω' ∈ s062Cfg n (s132DL n (s062k15831 n)
    (s062c15831 n) (s062y15831 n)).s, (ω 0 ∩ ω' 0).card ≤ s062i15831 n →
      (2 : ℝ) ^ ((s132DL n (s062k15831 n) (s062c15831 n) (s062y15831 n)).A ω ∩
        (s132DL n (s062k15831 n) (s062c15831 n) (s062y15831 n)).A ω').card ≤
        s062θ n ^ (s062U ω ∩ s062U ω').card := by
  filter_upwards [s062_Λ15831_ev] with n h
  intro ω hω ω' hω' hi
  refine le_trans ?_ (h ω hω ω' hω' hi)
  refine pow_le_pow_right₀ (by norm_num) (card_le_card ?_)
  exact inter_subset_inter (s132_AL_sub ω) (s132_AL_sub ω')

/-- The first moment for a looped `t` is at least that of frame 15831. -/
theorem s132_ElowL_tendsto : Tendsto (fun n => s062Elow (1 / 2)
    (s132DL n (s062k15831 n) (s062c15831 n) (s062y15831 n))
    (s062k15831 n ^ 2 + s062c15831 n * s062k15831 n + s062y15831 n * s062c15831 n)
    (s062ι15831 (s062k15831 n) (s062c15831 n) (s062y15831 n))) atTop atTop := by
  refine tendsto_atTop_mono (fun n => ?_) s062_Elow15831_tendsto
  set k := s062k15831 n
  set c := s062c15831 n
  set y := s062y15831 n
  have hι : 0 ≤ s062ι15831 k c y := by
    unfold s062ι15831
    have : (1 - 1 / 2 : ℝ) ^ y ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact pow_nonneg (by linarith) _
  have he : 0 ≤ s062e0 (1 - 1 / 2) (s062D15831 n k c y).s (s062D15831 n k c y).rq ^
      (n - ∑ a, (s062D15831 n k c y).s a) :=
    pow_nonneg (s062e0_nonneg (by norm_num) (by norm_num) _ _) _
  have hα : (1 - 1 / 2 : ℝ) ^ s062α15831 k c y ≤ (1 - 1 / 2 : ℝ) ^ (k ^ 2 + c * k + y * c) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by unfold s062α15831; nlinarith)
  unfold s062Elow
  change ((s062Cfg n (s062D15831 n k c y).s).card : ℝ) * ((1 - 1 / 2 : ℝ) ^ s062α15831 k c y *
      s062ι15831 k c y * s062e0 (1 - 1 / 2) (s062D15831 n k c y).s (s062D15831 n k c y).rq ^
        (n - ∑ a, (s062D15831 n k c y).s a)) ≤
    ((s062Cfg n (s062D15831 n k c y).s).card : ℝ) * ((1 - 1 / 2 : ℝ) ^ (k ^ 2 + c * k + y * c) *
      s062ι15831 k c y * s062e0 (1 - 1 / 2) (s062D15831 n k c y).s (s062D15831 n k c y).rq ^
        (n - ∑ a, (s062D15831 n k c y).s a))
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hα hι) he

theorem s132_present_loop (H : S132Hyp RF P) (htl : P.tl = true) :
    Modal.Present (1 / 2) RF := by
  refine s062_present_half (m := 3) (R := 2) RF
    (fun n => s132DL n (s062k15831 n) (s062c15831 n) (s062y15831 n))
    (fun n x => s132Ev m (n / (m + 1)) (s062y15831 n)
      (s062k15831 n + s062c15831 n + s062y15831 n) x)
    (fun n => s062k15831 n ^ 2 + s062c15831 n * s062k15831 n + s062y15831 n * s062c15831 n)
    (fun n => s062ι15831 (s062k15831 n) (s062c15831 n) (s062y15831 n)) s062i15831 s062i15831
    (K := 4) (by norm_num) (Eventually.of_forall fun n => s132_validL _ _ _)
    (Eventually.of_forall fun n ω hω => s132_card_AL hω) s132_ι_pos s062_ι15831_tendsto
    ?_ s132_ht s132_hε s132_ΛL_ev (Eventually.of_forall fun n => Nat.le_ceil _)
    s132_ElowL_tendsto ?_ ?_ (s132_notEv_tendsto m)
  · -- the probability of one configuration
    filter_upwards [s132_yk] with n hyk
    intro ω hω
    have h := s132_pr_L_ge (p := 1 / 2) (by norm_num) (by norm_num) hyk.1 hyk.2 hω
    have e : ∑ a, (s132DL n (s062k15831 n) (s062c15831 n) (s062y15831 n)).s a =
        s062k15831 n + s062c15831 n + s062y15831 n := by
      simp [s132DL, Fin.sum_univ_three]
    rw [e]
    exact h
  · -- no middle range
    refine tendsto_const_nhds.congr fun n => ?_
    simp [s062Mid]
  · -- a good configuration gives a partition
    filter_upwards [s062_sizes15831] with n hs
    obtain ⟨k1, -, -, -, -, c1, -, -, -, -, y1, -, -, -⟩ := hs
    intro x ω hω hG hE
    obtain ⟨c0, c1', c2, d01, d02, d12⟩ := s062_cfg3 hω
    simp only [s132DL, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at c0 c1' c2 hG
    obtain ⟨hSS, hCS, hTC, hd1, hd2, hd3, hd4⟩ := hG
    have ne : ∀ X : Finset (Fin n), 1 ≤ X.card → X.Nonempty := fun X hX => by
      rw [← Finset.card_pos]; omega
    exact s132_mapsOnto H d01 d02 d12 (ne _ (by omega)) (ne _ (by omega)) (ne _ (by omega)) c2
      (by omega) hSS hCS hTC (fun h => absurd (htl.symm.trans h) (by decide)) hd1 hd2 hd3
      (fun _ => hd4) hE

/-- **Theorem 132**: a frame with (R1)–(R5) is present at `p = 1/2`. -/
theorem s132_present (H : S132Hyp RF P) : Modal.Present (1 / 2) RF := by
  cases htl : P.tl
  · exact s132_present_noloop H htl
  · exact s132_present_loop H htl

end Modal.Random
