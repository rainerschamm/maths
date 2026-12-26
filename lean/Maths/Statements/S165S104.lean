import Maths.Statements.S165Gen
import Maths.Statements.S104

/-!
# S165 (Corollary 165 = Corollary 7.48), the row 104 (class S)

**Statement (this row).** Let `p = 1/2` and `r ≥ 0`. Class 16119775 (Theorem 104) with `r`
further complete points is present.

**Proof (the book's route, class S).** The partition of the Lean proof
(`s104_mapsOnto_of_good`) has the clusters `S, C, P, D, E` (the sets `ω 0, ω 1, ω 2, ω 4,
ω 6` of the configuration, `k + c + m + d + e ≤ 6L` points) and every other point central.
The second moment of the Lean proof (`s104_present`) is rerun with the target `ℱ^{+r}` and the
event `s165Ev r` added; Lemma 81 (`s165_plus_det`) gives the `ℱ^{+r}`-partition.

* `s165_104_mapsOnto_of_good`: `s104_mapsOnto_of_good` with the map exposed (a copy of its
  proof).
* `s165_104_present`: a copy of `s104_present` for `ℱ^{+r}`.
* `S165_104`.

**Not formalised.** Nothing of this row beyond class 16119775 of the Lean Theorem 104.

Verified (AI session, 26 December 2026), not reviewed by a person.
-/

namespace Modal.S104

open Finset Modal Modal.Random Modal.S045 Modal.GenSM

variable {n : ℕ}

theorem s165_104_mapsOnto_of_good {ω : Fin 7 → Finset (Fin n)} {x : Fin n × Fin n → Bool}
    (hd : ∀ a b : Fin 7, a ≠ b → Disjoint (ω a) (ω b)) (hS : (ω 0).Nonempty)
    (hG : s104G ω x) (hdeg : Deg (ω 0 ∪ ω 1 ∪ ω 2 ∪ ω 4 ∪ ω 6).card x) :
    ∃ f : Fin n → Option (Fin 5), Function.Surjective f ∧
      IsPMorphism (rel fun u v => x (u, v)) frame104 f ∧
      ∀ z, f z ≠ none → z ∈ ω 0 ∪ ω 1 ∪ ω 2 ∪ ω 4 ∪ ω 6 := by
  have F := s104_facts hG
  have dj : ∀ a b : Fin 7, a ≠ b → ∀ u, u ∈ ω a → u ∉ ω b :=
    fun a b hab u hu hu' => Finset.disjoint_left.1 (hd a b hab) hu hu'
  set f := toF104 ω with hf
  have fS : ∀ v ∈ ω 0, f v = some 4 := fun v hv => by simp [hf, toF104, hv]
  have fC : ∀ v ∈ ω 1, f v = some 3 := fun v hv => by
    simp [hf, toF104, hv, dj 1 0 (by decide) v hv]
  have fP : ∀ v ∈ ω 2, f v = some 2 := fun v hv => by
    simp [hf, toF104, hv, dj 2 0 (by decide) v hv, dj 2 1 (by decide) v hv]
  have fD : ∀ v ∈ ω 4, f v = some 1 := fun v hv => by
    simp [hf, toF104, hv, dj 4 0 (by decide) v hv, dj 4 1 (by decide) v hv,
      dj 4 2 (by decide) v hv]
  have fE : ∀ v ∈ ω 6, f v = some 0 := fun v hv => by
    simp [hf, toF104, hv, dj 6 0 (by decide) v hv, dj 6 1 (by decide) v hv,
      dj 6 2 (by decide) v hv, dj 6 4 (by decide) v hv]
  have fA : ∀ v, v ∉ ω 0 ∪ ω 1 ∪ ω 2 ∪ ω 4 ∪ ω 6 → f v = none := fun v hv => by
    simp only [mem_union, not_or] at hv
    simp [hf, toF104, hv.1.1.1.1, hv.1.1.1.2, hv.1.1.2, hv.1.2, hv.2]
  have f4 : ∀ v, f v = some 4 → v ∈ ω 0 := fun v h => by
    simp only [hf, toF104] at h; split_ifs at h <;> first | assumption | simp at h
  have f3 : ∀ v, f v = some 3 → v ∈ ω 1 := fun v h => by
    simp only [hf, toF104] at h; split_ifs at h <;> first | assumption | simp at h
  have f2 : ∀ v, f v = some 2 → v ∈ ω 2 := fun v h => by
    simp only [hf, toF104] at h; split_ifs at h <;> first | assumption | simp at h
  have f1 : ∀ v, f v = some 1 → v ∈ ω 4 := fun v h => by
    simp only [hf, toF104] at h; split_ifs at h <;> first | assumption | simp at h
  have f0 : ∀ v, f v = some 0 → v ∈ ω 6 := fun v h => by
    simp only [hf, toF104] at h; split_ifs at h <;> first | assumption | simp at h
  have hdeg' : ∀ u, ∃ v ∉ ω 0 ∪ ω 1 ∪ ω 2 ∪ ω 4 ∪ ω 6, x (u, v) = true := fun u =>
    hdeg u _ (mem_powersetCard.2 ⟨subset_univ _, rfl⟩)
  obtain ⟨s0, hs0⟩ := hS
  have hW : ∀ z, f z ≠ none → z ∈ ω 0 ∪ ω 1 ∪ ω 2 ∪ ω 4 ∪ ω 6 := fun z hz => by
    by_contra h
    exact hz (fA z h)
  refine ⟨f, fun t => ?_, ⟨fun u v huv => ?_, fun u t ht => ?_⟩, hW⟩
  · rcases t with _ | t
    · obtain ⟨v, hv, _⟩ := hdeg' s0
      exact ⟨v, fA v hv⟩
    · fin_cases t
      · obtain ⟨v, hv, _⟩ := F.g8 s0 (dj 0 4 (by decide) s0 hs0)
        exact ⟨v, fE v hv⟩
      · obtain ⟨v, hv, _⟩ := F.g6 s0 (dj 0 2 (by decide) s0 hs0)
        exact ⟨v, fD v hv⟩
      · obtain ⟨v, hv, _⟩ := F.g4 s0 (dj 0 1 (by decide) s0 hs0)
        exact ⟨v, fP v hv⟩
      · obtain ⟨v, hv, _⟩ := F.g2 s0
        exact ⟨v, fC v hv⟩
      · exact ⟨s0, fS s0 hs0⟩
  · simp only [rel] at huv
    rcases hfu : f u with _ | a
    · exact frame104_none_left _
    rcases hfv : f v with _ | b
    · exact frame104_none_right _
    rw [frame104_some]
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [F.DE u (f1 u hfu) v (f0 v hfv)] at huv; exact Bool.noConfusion huv
    · rw [F.PR u (f2 u hfu) v (Or.inl (f1 v hfv))] at huv; exact Bool.noConfusion huv
    · rw [F.CB u (f3 u hfu) v (Or.inl (f2 v hfv))] at huv; exact Bool.noConfusion huv
    · rw [F.CS u (f3 u hfu) v (f4 v hfv)] at huv; exact Bool.noConfusion huv
    · rw [F.SS u (f4 u hfu) v (f4 v hfv)] at huv; exact Bool.noConfusion huv
  · rcases t with _ | t
    · obtain ⟨v, hv, hx⟩ := hdeg' u
      exact ⟨v, hx, fA v hv⟩
    fin_cases t
    · have huD : u ∉ ω 4 := fun h => by rw [fD u h, frame104_some] at ht; exact ht (by decide)
      obtain ⟨v, hv, hx⟩ := F.g8 u huD; exact ⟨v, hx, fE v hv⟩
    · have huP : u ∉ ω 2 := fun h => by rw [fP u h, frame104_some] at ht; exact ht (by decide)
      obtain ⟨v, hv, hx⟩ := F.g6 u huP; exact ⟨v, hx, fD v hv⟩
    · have huC : u ∉ ω 1 := fun h => by rw [fC u h, frame104_some] at ht; exact ht (by decide)
      obtain ⟨v, hv, hx⟩ := F.g4 u huC; exact ⟨v, hx, fP v hv⟩
    · obtain ⟨v, hv, hx⟩ := F.g2 u; exact ⟨v, hx, fC v hv⟩
    · have huS : u ∉ ω 0 := fun h => by rw [fS u h, frame104_some] at ht; exact ht (by decide)
      have huC : u ∉ ω 1 := fun h => by rw [fC u h, frame104_some] at ht; exact ht (by decide)
      obtain ⟨v, hv, hx⟩ := F.g1 u huS huC; exact ⟨v, hx, fS v hv⟩

open Filter Topology

/-- `s104_present` for `ℱ^{+r}` (a copy of its proof). -/
theorem s165_104_present (r : ℕ) : Modal.Present (1 / 2) (Modal.s081Plus frame104 r) := by
  refine s104_present_half (Modal.s081Plus frame104 r) s104D s104M ?hM1 (c := 19 / 20)
    (by norm_num) (by norm_num) (fun n x => s104Ev n x ∧ s165Ev r n x) s104Al s104Io s104i1
    s104i2 (fun n => s104kk n - 5) (K := 7) (by norm_num)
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
    filter_upwards [s104_sizes, s165_L_pow_le 1 6 (s165κ_pos r)] with n F hL6 x ω hω hG hEv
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
    obtain ⟨f, hsf, hpf, hW⟩ := s165_104_mapsOnto_of_good hd hSne hG.1 (hcard ▸ hEv.1)
    refine s165_plus_det (s017codeFrame_central 5 16119775) hEv.2 f hsf hpf _ hW ?_
    rw [hcard]
    push_cast
    simp only [pow_one] at hL6
    linarith [F.kL, F.cL, F.mL, F.dL, F.e2, F.L1]
  case hEv =>
    refine s165_notEv_and ?_ r
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (s184_deg_tendsto 6 (by norm_num)
        (fun n => s104kk n + s104cc n + s104mm n + s104dd n + s104ee n) ?_)
      (Eventually.of_forall fun n => pr_nonneg (by norm_num) (by norm_num) _)
      (Eventually.of_forall fun n => pr_not_deg_le (by norm_num) (by norm_num) _)
    filter_upwards [s104_sizes] with n F
    push_cast
    linarith [F.kL, F.cL, F.mL, F.dL, F.e2, F.L1]

end Modal.S104

namespace Modal.Random

/-- **Corollary 165, row 104** (class S): class 16119775 with `r` further complete points is
present at `p = 1/2`. -/
theorem S165_104 (r : ℕ) :
    Modal.Present (1 / 2) (Modal.s081Plus (s017codeFrame 5 16119775) r) :=
  Modal.S104.s165_104_present r

end Modal.Random
