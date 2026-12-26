import Maths.Statements.S165Gen
import Maths.Statements.S121

/-!
# S165 (Corollary 165 = Corollary 7.48), the row 121 (class S)

**Statement (this row).** Let `p = 1/2` and `r ≥ 0`. Class 25017853 (Theorem 121, a three-cycle
with a pendant) with `r` further complete points is present.

**Proof (the book's route, class S).** The partition of the Lean proof (`s121_map`) has the
clusters `R, Q, S, T` of the configuration (`|U| ≤ 4M < 4(L + 1)`) and `V`, the points outside
`U` that send no arrow into `T`, `|T| = t ≥ 0.9L - 1`; so its non-central points lie in
`Z(T) ∪ U`, of at most `4L + 4 + 2n 2^{-min(t, ⌈L⌉)} + L³ = o(n)` points on the event of
Lemma 162. The second moment of the Lean proof (`s121_present`) is rerun with the target
`ℱ^{+r}` and the event `s165Ev r` added; Lemma 81 (`s165_plus_det`) gives the
`ℱ^{+r}`-partition.

* `s165_121_map`: `s121_map` with the map exposed (a copy of its proof).
* `S165_121`.

**Not formalised.** Nothing of this row beyond the frame of the Lean Theorem 121 (class
25017853 itself, not other frames satisfying the same hypotheses).

Verified (AI session, 26 December 2026), not reviewed by a person.
-/

namespace Modal.Random

open Finset

variable {n : ℕ}

theorem s165_121_map {r t b : ℕ} {ω : Fin 4 → Finset (Fin n)} (hω : ω ∈ s062Cfg n (s121s r t))
    (hr : 2 ≤ r) (ht : 1 ≤ t) (hb : (s062U ω).card ≤ b) (hbn : b ≤ n)
    {x : Fin n × Fin n → Bool} (hG : s121Good s120P ω x) (hE : s121Ev t b x) :
    ∃ f : Fin n → Option (Fin 5), Function.Surjective f ∧
      IsPMorphism (fun u v : Fin n => x (u, v) = true) (s017codeFrame 5 25017853) f ∧
      ∀ z, f z ≠ none → z ∈ s162Z x (ω 3) ∪ s062U ω := by
  classical
  obtain ⟨c0, c1, c2, c3, d01, d02, d03, d12, d13, d23⟩ := s062_cfg4 hω
  simp only [s121s, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at c0 c1 c2 c3
  have hU : ∀ u, u ∈ s062U ω ↔ u ∈ ω 0 ∨ u ∈ ω 1 ∨ u ∈ ω 2 ∨ u ∈ ω 3 := fun u => s062_mem_U4
  set X := s121X ω x with hXdef
  have mX0 : ∀ u, u ∈ X 0 ↔ u ∉ s062U ω ∧ ∀ w ∈ ω 3, x (u, w) = false := fun u => by
    simp [X, s121X]
  have mX1 : X 1 = ω 3 := rfl
  have mX2 : X 2 = ω 0 := rfl
  have mX3 : X 3 = ω 1 := rfl
  have mX4 : X 4 = ω 2 := rfl
  have hX : ∀ i j, i ≠ j → Disjoint (X i) (X j) := by
    have hV : ∀ k : Fin 4, Disjoint (X 0) (ω k) := fun k => Finset.disjoint_left.2
      fun u hu hk => ((mX0 u).1 hu).1 (s062_mem_U.2 ⟨k, hk⟩)
    have hd := (s062_mem_cfg.1 hω).2
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij <;>
      first
        | exact hV _ | exact (hV _).symm | exact hd _ _ (by decide)
  -- a superset of `U` of size `b`, and `T`
  obtain ⟨B, hUB, hB⟩ := Finset.exists_superset_card_eq hb (by simpa using hbn)
  have hT : ω 3 ∈ powersetCard t (univ : Finset (Fin n)) :=
    mem_powersetCard.2 ⟨subset_univ _, c3⟩
  have hBm : B ∈ powersetCard b (univ : Finset (Fin n)) := mem_powersetCard.2 ⟨subset_univ _, hB⟩
  have hR : (ω 0).Nonempty := Finset.card_pos.1 (by rw [c0]; omega)
  have hne : ∀ i, (X i).Nonempty := by
    intro i
    fin_cases i
    · obtain ⟨⟨v, hvB, -, hv⟩, -⟩ := hE _ hT _ hBm hR.choose
      exact ⟨v, (mX0 v).2 ⟨fun h => hvB (hUB h), hv⟩⟩
    · exact Finset.card_pos.1 (by change 0 < (ω 3).card; rw [c3]; omega)
    · exact hR
    · exact Finset.card_pos.1 (by change 0 < (ω 1).card; rw [c1]; omega)
    · exact Finset.card_pos.1 (by change 0 < (ω 2).card; rw [c2]; omega)
  have hA : ∃ v, ∀ i, v ∉ X i := by
    obtain ⟨-, ⟨v, hvB, -, w, hw, hx⟩⟩ := hE _ hT _ hBm hR.choose
    have hvU : v ∉ s062U ω := fun h => hvB (hUB h)
    refine ⟨v, fun i hi => ?_⟩
    fin_cases i
    · rw [((mX0 v).1 hi).2 w hw] at hx; exact Bool.false_ne_true hx
    · exact hvU (s062_mem_U.2 ⟨3, hi⟩)
    · exact hvU (s062_mem_U.2 ⟨0, hi⟩)
    · exact hvU (s062_mem_U.2 ⟨1, hi⟩)
    · exact hvU (s062_mem_U.2 ⟨2, hi⟩)
  have e : ∀ v i, s059toF X v = some i ↔ v ∈ X i := s059toF_eq_some hX
  have en : ∀ v, s059toF X v = none ↔ ∀ i, v ∉ X i := s059toF_eq_none hX
  have hW : ∀ z, s059toF X z ≠ none → z ∈ s162Z x (ω 3) ∪ s062U ω := by
    intro z hz
    obtain ⟨i, -, hi⟩ := mem_biUnion.1 (s165_toF_noncentral X (mem_filter.2 ⟨mem_univ _, hz⟩))
    fin_cases i
    · exact mem_union_left _ (by simpa [s162Z] using ((mX0 z).1 hi).2)
    · exact mem_union_right _ (s062_mem_U.2 ⟨3, hi⟩)
    · exact mem_union_right _ (s062_mem_U.2 ⟨0, hi⟩)
    · exact mem_union_right _ (s062_mem_U.2 ⟨1, hi⟩)
    · exact mem_union_right _ (s062_mem_U.2 ⟨2, hi⟩)
  refine (fun h => ⟨s059toF X, h.1, h.2, hW⟩) (s165_pm_toF _ x X hX hne hA ?_ ?_)
  · intro u v h
    rcases (s121_frame _ _).1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rw [e] at h1 h2
    · exact ((mX0 u).1 h1).2 v h2
    · exact s121_forb hG (s121_mem_forb.2 ⟨3, h1, h2⟩)
    · exact s121_forb hG (s121_mem_forb.2 ⟨2, h1, h2⟩)
    · exact s121_forb hG (s121_mem_forb.2 ⟨0, h1, h2⟩)
    · exact s121_forb hG (s121_mem_forb.2 ⟨1, h1, h2⟩)
  · intro u z hz
    have hn : ∀ j i : Fin 5, ¬ s017codeFrame 5 25017853 (some j) (some i) →
        z = some i → u ∉ X j := fun j i hji hzi hu => by
      rw [(e u j).2 hu, hzi] at hz; exact hji hz
    rcases z with _ | i
    · obtain ⟨-, ⟨v, hvB, hxuv, w, hw, hvw⟩⟩ := hE _ hT _ hBm u
      have hvU : v ∉ s062U ω := fun h => hvB (hUB h)
      refine ⟨v, (en v).2 fun i hi => ?_, hxuv⟩
      fin_cases i
      · rw [((mX0 v).1 hi).2 w hw] at hvw; exact Bool.false_ne_true hvw
      · exact hvU (s062_mem_U.2 ⟨3, hi⟩)
      · exact hvU (s062_mem_U.2 ⟨0, hi⟩)
      · exact hvU (s062_mem_U.2 ⟨1, hi⟩)
      · exact hvU (s062_mem_U.2 ⟨2, hi⟩)
    fin_cases i
    · obtain ⟨⟨v, hvB, hxuv, hv⟩, -⟩ := hE _ hT _ hBm u
      exact ⟨v, (e v 0).2 ((mX0 v).2 ⟨fun h => hvB (hUB h), hv⟩), hxuv⟩
    · have hu0 : u ∉ X 0 := hn 0 1 (by decide) rfl
      by_cases hU' : u ∈ s062U ω
      · obtain ⟨v, hv, hx⟩ := hG.2 u hU'
        exact ⟨v, (e v 1).2 hv, hx⟩
      · have : ¬ ∀ w ∈ ω 3, x (u, w) = false := fun h => hu0 ((mX0 u).2 ⟨hU', h⟩)
        push Not at this
        obtain ⟨v, hv, hx⟩ := this
        exact ⟨v, (e v 1).2 hv, by simpa using hx⟩
    · have hu : u ∉ ω 1 := hn 3 2 (by decide) rfl
      obtain ⟨v, hv, hx⟩ := s121_hit hG 0 (fun h => hu (s121_N0.1 h))
      exact ⟨v, (e v 2).2 hv, hx⟩
    · have hu : u ∉ ω 2 := hn 4 3 (by decide) rfl
      obtain ⟨v, hv, hx⟩ := s121_hit hG 1 (fun h => hu (s121_N1.1 h))
      exact ⟨v, (e v 3).2 hv, hx⟩
    · have hu1 : u ∉ ω 3 := hn 1 4 (by decide) rfl
      have hu2 : u ∉ ω 0 := hn 2 4 (by decide) rfl
      obtain ⟨v, hv, hx⟩ := s121_hit hG 2 (fun h => (s121_N2.1 h).elim hu2 hu1)
      exact ⟨v, (e v 4).2 hv, hx⟩

open Filter Topology

/-- **Corollary 165, row 121** (class S): class 25017853 with `r` further complete points is
present at `p = 1/2`. -/
theorem S165_121 (r : ℕ) :
    Modal.Present (1 / 2) (Modal.s081Plus (s017codeFrame 5 25017853) r) := by
  refine s079_present_half (m := 4) (R := 3) (Modal.s081Plus (s017codeFrame 5 25017853) r) s121Dn
    (fun n x => s121Ev (s121t n) (4 * s121M n) x ∧ s165Ev r n x)
    (fun n => s121α (s121r n) (s121t n)) s121ι (fun _ => 6)
    (fun n => s121far (s121M n)) (K := 5) (by norm_num)
    (Eventually.of_forall fun n => s121_valid s120P n _) ?_
    (s121_ι_tendsto.eventually (lt_mem_nhds one_pos)) s121_ι_tendsto s121_pi ?_ ?_ s121_Lam
    (Eventually.of_forall fun _ => by norm_num) s121_close ?_ s121_ClE ?_
    (s165_notEv_and s121_ev_tendsto r)
  · exact Eventually.of_forall fun n ω hω => s121_card_A hω
  · filter_upwards [s121_sizes] with n hs
    obtain ⟨hL, -, -, -, -, -, -, -, -, -, -, -, j2, -, -, hsum⟩ := hs
    change ((∑ a, s121s (s121r n) (s121t n) a : ℕ) : ℝ) ≤ 5 * s059L n
    rw [s121_sum_s]
    have : ((s121r n + s121r n + (s121r n - 1) + s121t n : ℕ) : ℝ) ≤ 4 * s121M n := by
      exact_mod_cast hsum
    linarith
  · filter_upwards [s121_eps, s121_sizes] with n hε hs r'
    obtain ⟨hL, hn, -⟩ := hs
    refine (hε r').trans ?_
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    exact div_le_div_of_nonneg_right (by linarith) hn0.le
  · filter_upwards [s121_Elow_ev] with n h
    exact (Real.exp_pos _).trans_le h
  · have ht : ∀ᶠ n : ℕ in atTop, 9 / 10 * s059L n - 1 ≤ s121t n := by
      filter_upwards [s121_sizes] with n hs
      exact hs.2.2.2.2.2.2.2.2.2.1
    filter_upwards [s121_sizes, s165_sizeS s121t (by norm_num) ht 4 (s165κ_pos r)]
      with n hs hsz x ω hω hG hE
    obtain ⟨hL, hn, hnL, hr2, -, -, -, -, ht1, -, -, j1, j2, -, -, hsum⟩ := hs
    have hU : (s062U ω).card ≤ 4 * s121M n := by
      rw [s062_card_U hω]; change ∑ a, s121s (s121r n) (s121t n) a ≤ _
      rw [s121_sum_s]; exact hsum
    have hbn : 4 * s121M n ≤ n := by
      have hL3 : s059L n ≤ s059L n ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
      have : ((4 * s121M n : ℕ) : ℝ) ≤ n := by push_cast; nlinarith
      exact_mod_cast this
    obtain ⟨f, hsf, hpf, hW⟩ := s165_121_map hω hr2 ht1 hU hbn hG hE.1
    refine s165_plus_det (s017codeFrame_central 5 25017853) hE.2 f hsf hpf _ hW ?_
    obtain ⟨-, -, -, c3', -⟩ := s062_cfg4 hω
    have c3 : (ω 3).card = s121t n := c3'
    have hT : (ω 3).Nonempty := by rw [← Finset.card_pos, c3]; omega
    have hZ := s165_Z_card hE.2.2 hT
    rw [c3] at hZ
    have hu := card_union_le (s162Z x (ω 3)) (s062U ω)
    have hu' : ((s162Z x (ω 3) ∪ s062U ω).card : ℝ) ≤ (s162Z x (ω 3)).card + (s062U ω).card := by
      exact_mod_cast hu
    have hU' : ((s062U ω).card : ℝ) ≤ 4 * s121M n := by exact_mod_cast hU
    linarith

end Modal.Random
