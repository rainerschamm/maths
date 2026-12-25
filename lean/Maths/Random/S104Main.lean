import Maths.Random.S104Close
import Maths.Random.S104Iota
import Maths.Random.S184Glue

/-!
# S104, part 19: frame 16119775 is present at `p = 1/2`

`s104_present`: the engine `s104_present_half` (`S104Gen.lean`) with the data
`s104Data n k c m b d r e m₀ j₀` at the sizes of `S104Size.lean`, `M = C(b,m) C(r,d)`,
`c = 19/20`, `K = 7`, `i₁ = ⌊L/100⌋`, `i₂ = ⌈3L/5⌉`, `i₃ = k - 5`, `ι = s104Io`, and the degree
event `Deg (k + c + m + d + e)`.
-/

namespace Modal.S104

open Finset Filter Topology Modal.Random Modal.GenSM Modal.S045

/-- The data at our sizes. -/
noncomputable abbrev s104D (n : ℕ) : S062Data n 7 8 :=
  s104Data n (s104kk n) (s104cc n) (s104mm n) (s104bb n) (s104dd n) (s104rr n) (s104ee n)
    (s104m0 n) (s104j0 n)

/-- The multiplicity `M = C(b,m) C(r,d)`. -/
noncomputable abbrev s104M (n : ℕ) : ℕ :=
  (s104bb n).choose (s104mm n) * (s104rr n).choose (s104dd n)

/-- The degree event. -/
def s104Ev (n : ℕ) (x : Fin n × Fin n → Bool) : Prop :=
  Deg (s104kk n + s104cc n + s104mm n + s104dd n + s104ee n) x

lemma s104_sum_D {n : ℕ} (F : S104Sz n) : ∑ a, (s104D n).s a = s104T n := s104_sum_S F

lemma s104_Elow_pos {n : ℕ} (F : S104Sz n) {ι : ℝ} (hι : 1 / 2 ≤ ι) :
    0 < s062Elow (1 / 2) (s104D n) (s104Al n) ι := by
  rw [s104_El_eq F]
  have hcore := s104_core_ge F
  have hfr := s104_frac F
  have hex : 0 < Real.exp (0.034 * s059L n - 1) := Real.exp_pos _
  have : 0 < (1 - ((s104T n : ℕ) : ℝ) ^ 2 / n) * Real.exp (0.034 * s059L n - 1) :=
    mul_pos (by linarith) hex
  exact mul_pos (by linarith) (by linarith)

lemma s104_iota_half : ∀ᶠ n : ℕ in atTop, 1 / 2 ≤ s104Io n :=
  (s104_iota_tendsto.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).mono
    fun _ h => h.le

/-- **Frame 16119775 is present at `p = 1/2`.** -/
theorem s104_present : Modal.Present (1 / 2) frame104 := by
  refine s104_present_half frame104 s104D s104M ?hM1 (c := 19 / 20) (by norm_num) (by norm_num)
    s104Ev s104Al s104Io s104i1 s104i2 (fun n => s104kk n - 5) (K := 7) (by norm_num)
    ?hval ?hi1k ?hα ?hι0 s104_iota_tendsto ?hπ ?ht ?hε ?hΛ ?hKk ?hE ?hCl ?hSm ?hMid
    ?hmap ?hEv
  case hM1 =>
    filter_upwards [s104_sizes] with n F
    exact Nat.mul_pos (Nat.choose_pos (s104_mb F)) (Nat.choose_pos (s104_dr F))
  case hval =>
    filter_upwards [s104_sizes] with n F
    exact s104_val (s104_mb F) (s104_dr F)
  case hi1k =>
    filter_upwards [s104_sizes] with n F
    show s104i1 n < s104kk n
    have : (s104i1 n : ℝ) < s104kk n := by
      have := F.i1; have := F.kD; have := s104_lgle F; have := F.L1; linarith
    exact_mod_cast this
  case hα =>
    filter_upwards [s104_sizes] with n F ω hω
    exact s104_card_A (s104_mb F) (s104_dr F) hω
  case hι0 =>
    filter_upwards [s104_iota_half] with n h
    linarith
  case hπ =>
    filter_upwards [s104_sizes, s104_iota_half] with n F hι ω hω
    have hb : 1 ≤ s104bb n := by
      have : (1 : ℝ) ≤ s104bb n := by linarith [F.b1, F.L1]
      exact_mod_cast this
    have hr : 1 ≤ s104rr n := by
      have : (1 : ℝ) ≤ s104rr n := by linarith [F.r1, F.L1]
      exact_mod_cast this
    have htn : 2 * s104T n ≤ n := by
      have := s104_trn F; have := s104_t_le' F
      have h : ((2 * s104T n : ℕ) : ℝ) ≤ n := by
        push_cast
        have h2 := s104_L2n F; have hL := F.L1
        have : s059L n ≤ s059L n ^ 2 := by
          rw [sq]; exact le_mul_of_one_le_left (by linarith) (by linarith)
        linarith
      exact_mod_cast h
    have h := s104_pr_good_ge (s104_mb F) (s104_dr F) hω (s104_e0_pos F) htn hb hr
      (s104_eps F) (s104m0 n) (s104j0 n)
    rw [s104_sum_D F]
    exact le_trans (le_of_eq (mul_right_comm _ _ _)) h
  case ht =>
    filter_upwards [s104_sizes] with n F
    rw [s104_sum_D F]
    exact s104_t_le' F
  case hε =>
    filter_upwards [s104_sizes] with n F j
    have h := s104_eps F j
    have hL := F.L1
    have hn := s104_n0 F
    refine h.trans ?_
    unfold s104Eps
    exact div_le_div_of_nonneg_right (by linarith) hn.le
  case hΛ =>
    filter_upwards [s104_sizes] with n F ω hω ω' hω' hi
    exact s104_far F hω hω' hi
  case hKk =>
    filter_upwards [s104_sizes] with n F ω hω ω' hω' h1 h2 x hx
    have h1' : s104kk n - 5 < (ω 0 ∩ ω' 0).card := h1
    exact s104_N1_pair hω hω' (by show s104kk n - 4 ≤ (ω 0 ∩ ω' 0).card; omega) h2 hx.1 hx.2
  case hE =>
    filter_upwards [s104_sizes, s104_iota_half] with n F hι
    exact s104_Elow_pos F hι
  case hCl =>
    have hlim := s062_tendsto_L_pow 16 (b := 1) one_pos (32 * 61440 ^ 5)
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [s104_sizes, s104_iota_half] with n F hι
      have hE := s104_Elow_pos F hι
      have hM0 : (0 : ℝ) < (s104M n : ℝ) := by
        exact_mod_cast Nat.mul_pos (Nat.choose_pos (s104_mb F)) (Nat.choose_pos (s104_dr F))
      have hcl : 0 ≤ s104Cl (1 / 2) n ((s104D n).s (s104D n).a0) (∑ a, (s104D n).s a)
          (s104i2 n) (s104kk n - 5) (s062e0 (1 - 1 / 2) (s104D n).s (s104D n).rq) := by
        have := s104_e0_pos F
        unfold s104Cl
        exact sum_nonneg fun i _ => by
          show (0 : ℝ) ≤ _
          exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (pow_nonneg (div_nonneg
            (by positivity) this.le) _) (Nat.cast_nonneg _))
      exact div_nonneg hcl (mul_nonneg (by linarith) (div_nonneg hE.le hM0.le))
    · filter_upwards [s104_sizes, s104_iota_half] with n F hι
      have h := s104_close_bd F hι
      rw [s104_sum_D F]
      exact h
  case hSm =>
    have hlim : Tendsto (fun n : ℕ => Real.exp (14 - 0.034 * s059L n)) atTop (𝓝 0) := by
      have := Real.tendsto_exp_atBot.comp ((tendsto_atBot_add_const_left _ 14
        (tendsto_neg_atTop_atBot.comp (s059_tendsto_L.const_mul_atTop
          (by norm_num : (0 : ℝ) < 0.034)))))
      refine this.congr fun n => ?_
      simp only [Function.comp_def]; ring_nf
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [s104_sizes, s104_iota_half] with n F hι
      have hE := s104_Elow_pos F hι
      have h0 : 0 ≤ s104Same (1 / 2) (s104D n) := by
        unfold s104Same
        exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => pr_nonneg (by norm_num) (by norm_num) _
      positivity
    · filter_upwards [s104_sizes, s104_iota_half] with n F hι
      have hE := s104_Elow_pos F hι
      have h := s104_same_ratio F hι
      rw [div_le_iff₀ (by positivity)]
      exact h
  case hMid =>
    refine s184_Mid_tendsto (C := 30) s104kk s104i1 s104i2
      (fun n => s062Elow (1 / 2) (s104D n) (s104Al n) (s104Io n) / (s104M n : ℝ))
      (c₁ := 1 / 100) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_
    · filter_upwards [s104_sizes] with n F
      exact ⟨F.k1, F.kL⟩
    · filter_upwards [s104_sizes] with n F
      have := F.i1'; linarith
    · filter_upwards [s104_sizes] with n F
      exact F.i2'.le
    · filter_upwards [s104_sizes, s104_iota_half] with n F hι
      refine ⟨-(30 * s059L n), le_rfl, ?_⟩
      have h := s104_Elm_ge F hι
      exact h
  case hmap =>
    filter_upwards [s104_sizes] with n F x ω hω hG hEv
    have hc := (s062_mem_cfg.1 hω).1
    have hd := (s062_mem_cfg.1 hω).2
    have hSne : (ω 0).Nonempty := by
      rw [← card_pos, hc 0]; exact F.k1
    have hcard : (ω 0 ∪ ω 1 ∪ ω 2 ∪ ω 4 ∪ ω 6).card =
        s104kk n + s104cc n + s104mm n + s104dd n + s104ee n := by
      rw [card_union_of_disjoint, card_union_of_disjoint, card_union_of_disjoint,
        card_union_of_disjoint, hc 0, hc 1, hc 2, hc 4, hc 6]
      · rfl
      · exact hd 0 1 (by decide)
      · exact disjoint_union_left.2 ⟨hd 0 2 (by decide), hd 1 2 (by decide)⟩
      · exact disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨hd 0 4 (by decide),
          hd 1 4 (by decide)⟩, hd 2 4 (by decide)⟩
      · exact disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨disjoint_union_left.2
          ⟨hd 0 6 (by decide), hd 1 6 (by decide)⟩, hd 2 6 (by decide)⟩, hd 4 6 (by decide)⟩
    exact s104_mapsOnto_of_good hd hSne hG.1 (hcard ▸ hEv)
  case hEv =>
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (s184_deg_tendsto 6 (by norm_num)
        (fun n => s104kk n + s104cc n + s104mm n + s104dd n + s104ee n) ?_)
      (Eventually.of_forall fun n => pr_nonneg (by norm_num) (by norm_num) _)
      (Eventually.of_forall fun n => pr_not_deg_le (by norm_num) (by norm_num) _)
    filter_upwards [s104_sizes] with n F
    push_cast
    linarith [F.kL, F.cL, F.mL, F.dL, F.e2, F.L1]

end Modal.S104
