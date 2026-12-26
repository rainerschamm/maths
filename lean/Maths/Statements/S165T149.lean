import Maths.Statements.S165Gen
import Maths.Statements.S149

/-!
# S165 (Corollary 165 = Corollary 7.48), the row 149, the case `t = 0` in Lean (class S here)

**Statement (this row, as far as Theorem 149 is in Lean for `t = 0`).** Let `p = 1/2` and
`r ≥ 0`. If `ℱ` satisfies `S149Hyp` (the frame of Theorem 149 with `t = 0` and `y` without loop,
class 8251375 up to the labelling), then `ℱ^{+r}` is present.

**Proof, and how it differs from the book's.** The book puts Theorem 149 in class L (anchor `T`
of three points, `P_h = Z(T) \ (T ∪ Q)` of about `n/8` points). The Lean proof of Theorem 149
(`s149_present`) is different: it uses frame 15831's configurations, with `T` of
`y = ⌈2 log₂ L⌉` points. Its partition (`s149_map`) is `P_h = Z(T) \ (T ∪ Q)`, `P_z = Q`,
`P_s = S`, `P_c = C`, `P_y = T`, and the rest central. Since `y → ∞`, all non-central points lie
in `Z(T) ∪ S ∪ C ∪ Q`, of at most `2n 2^{-min(y,⌈L⌉)} + L³ + 9L + 1 = o(n)` points on the event
of Lemma 162 (`T ⊆ Z(T)` as `T` is independent). So class S applies here: the second moment of
the Lean proof is rerun with the target `ℱ^{+r}` and the event `s165Ev r` added, and Lemma 81
(`s165_plus_det`) gives the `ℱ^{+r}`-partition.

* `s165_149_map`: `s149_map` with the map exposed and its non-central points in
  `Z(T) ∪ S ∪ C ∪ Q`, `|S ∪ C ∪ Q| ≤ m` (a copy of its proof).
* `S165_149_t0`: the row for the frames of `S149Hyp`.

**Not formalised.** Here: the case `t = 1` (it is `S165_149_t1` in `S165T149B.lean`); the
book's class-L partition for `t = 0` (the Lean proof's partition is used instead).

Verified (AI session, 26 December 2026), not reviewed by a person.
-/

namespace Modal.Random

open Finset Filter Topology Modal.S045

variable {n : ℕ}

theorem s165_149_map {RF : Option (Fin 5) → Option (Fin 5) → Prop} (H : S149Hyp RF)
    {k c y M m : ℕ} (hk : 1 ≤ k) (hc : 1 ≤ c) (hy : 1 ≤ y) (hm : k + c + y + M ≤ m)
    {x : Fin n × Fin n → Bool} {ω : Fin 3 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s149D n k c y M).s) (hG : (s149D n k c y M).Good ω x)
    (hE : s059E15831 y m x) :
    ∃ f : Fin n → Option (Fin 5), Function.Surjective f ∧
      IsPMorphism (fun u v : Fin n => x (u, v) = true) RF f ∧
      (∀ z, f z ≠ none → z ∈ s055Z x (ω 2) ∪ (ω 0 ∪ ω 1 ∪ s149Q ω x)) ∧
      (ω 0 ∪ ω 1 ∪ s149Q ω x).card ≤ m := by
  classical
  obtain ⟨c0, c1, c2, d01, d02, d12⟩ := s062_cfg3 hω
  simp only [s149D, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at c0 c1 c2
  obtain ⟨⟨hSS, hCS, hTC, hTT, hd1, hd2, hd3⟩, hQM, hQ⟩ := hG
  set S := ω 0
  set C := ω 1
  set T := ω 2
  set Q := s149Q ω x
  set Ph := s055Z x T \ (T ∪ Q) with hPh
  have mU : ∀ u, u ∈ s062U ω ↔ u ∈ S ∨ u ∈ C ∨ u ∈ T := fun u => s062_mem_U3
  have sS : S ⊆ s062U ω := s062_sub_U ω 0
  have sC : C ⊆ s062U ω := s062_sub_U ω 1
  have sT : T ⊆ s062U ω := s062_sub_U ω 2
  have notsee : ∀ u (X : Finset (Fin n)), (∀ w ∈ X, x (u, w) = false) → ¬ s055Sees x u X := by
    rintro u X h ⟨w, hw, hx⟩
    rw [h w hw] at hx; exact Bool.false_ne_true hx
  have hTZ : T ⊆ s055Z x T := fun u hu => s055_mem_Z.2 fun v hv => hTT u hu v hv
  have hPhZ : ∀ u ∈ Ph, ∀ v ∈ T, x (u, v) = false := fun u hu =>
    s055_mem_Z.1 (mem_sdiff.1 hu).1
  have hSCnZ : ∀ u, u ∈ S ∨ u ∈ C → u ∉ s055Z x T := fun u hu =>
    s055_not_mem_Z.2 (hd3 u (by rcases hu with h | h <;> simp [h]))
  set X : Fin 5 → Finset (Fin n) := ![Ph, Q, S, C, T] with hXdef
  -- disjointness
  have dPQ : Disjoint Ph Q := Finset.disjoint_left.2 fun u h1 h2 =>
    (mem_sdiff.1 h1).2 (mem_union_right _ h2)
  have dPT : Disjoint Ph T := Finset.disjoint_left.2 fun u h1 h2 =>
    (mem_sdiff.1 h1).2 (mem_union_left _ h2)
  have dPS : Disjoint Ph S := Finset.disjoint_left.2 fun u h1 h2 =>
    hSCnZ u (Or.inl h2) (mem_sdiff.1 h1).1
  have dPC : Disjoint Ph C := Finset.disjoint_left.2 fun u h1 h2 =>
    hSCnZ u (Or.inr h2) (mem_sdiff.1 h1).1
  have hQo : ∀ u ∈ Q, u ∉ s062U ω := fun u hu => (s149_mem_Q.1 hu).1
  have dQ : ∀ Z : Finset (Fin n), Z ⊆ s062U ω → Disjoint Q Z := fun Z hZ =>
    Finset.disjoint_left.2 fun u hu hz => hQo u hu (hZ hz)
  have hX : ∀ i j, i ≠ j → Disjoint (X i) (X j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij <;>
      simp only [hXdef, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val] <;>
      first
      | exact dPQ | exact dPQ.symm | exact dPT | exact dPT.symm | exact dPS | exact dPS.symm
      | exact dPC | exact dPC.symm | exact d01 | exact d02 | exact d12 | exact d01.symm
      | exact d02.symm | exact d12.symm
      | exact dQ _ sS | exact dQ _ sC | exact dQ _ sT | exact (dQ _ sS).symm
      | exact (dQ _ sC).symm | exact (dQ _ sT).symm
  have hmem : ∀ u (i : Fin 5), s059toF X u = some i ↔ u ∈ X i := fun u i =>
    s059toF_eq_some hX u i
  -- the cardinalities
  have hTQ : (T ∪ Q).card ≤ m := (card_union_le _ _).trans (by rw [c2]; omega)
  have hSCQ : (S ∪ C ∪ Q).card ≤ m :=
    (card_union_le _ _).trans (by
      have := card_union_le S C
      rw [c0, c1] at this; omega)
  -- every point has a successor in `P_h` and in the rest
  have succPh : ∀ u, s055Sees x u Ph := by
    intro u
    have h1 := (hE T c2 u).1
    by_contra hno
    have hsub : ((s055Z x T).filter fun v => x (u, v) = true) ⊆ T ∪ Q := by
      intro v hv
      rw [Finset.mem_filter] at hv
      by_contra hvTQ
      exact hno ⟨v, Finset.mem_sdiff.2 ⟨hv.1, hvTQ⟩, hv.2⟩
    have := Finset.card_le_card hsub
    omega
  have hrest : ∀ v, v ∉ s055Z x T → v ∉ S ∪ C ∪ Q → ∀ i, v ∉ X i := by
    intro v hvZ hv i hvi
    simp only [mem_union, not_or] at hv
    fin_cases i
    · exact hvZ (mem_sdiff.1 hvi).1
    · exact hv.2 hvi
    · exact hv.1.1 hvi
    · exact hv.1.2 hvi
    · exact hvZ (hTZ hvi)
  have succA : ∀ u, ∃ v, (∀ i, v ∉ X i) ∧ x (u, v) = true := by
    intro u
    have h2 := (hE T c2 u).2
    by_contra hno
    push Not at hno
    have hsub : ((s055Z x T)ᶜ.filter fun v => x (u, v) = true) ⊆ S ∪ C ∪ Q := by
      intro v hv
      rw [Finset.mem_filter, Finset.mem_compl] at hv
      by_contra hvSCQ
      exact hno v (hrest v hv.1 hvSCQ) hv.2
    have := Finset.card_le_card hsub
    omega
  -- nonempty clusters
  have hC0 : C.Nonempty := by rw [← Finset.card_pos]; omega
  obtain ⟨u0, hu0⟩ := hC0
  have hu0S : u0 ∉ S := Finset.disjoint_right.1 d01 hu0
  have hne : ∀ i, (X i).Nonempty := by
    intro i
    fin_cases i
    · obtain ⟨w, hw, -⟩ := succPh u0; exact ⟨w, hw⟩
    · obtain ⟨w, hw, -⟩ := hQ u0 hu0S; exact ⟨w, hw⟩
    · change S.Nonempty; rw [← Finset.card_pos]; omega
    · exact ⟨u0, hu0⟩
    · change T.Nonempty; rw [← Finset.card_pos]; omega
  have sees : ∀ u (i : Fin 5), s055Sees x u (X i) →
      ∃ v, s059toF X v = some i ∧ x (u, v) = true :=
    fun u i ⟨w, hw, hx⟩ => ⟨w, (hmem w i).2 hw, hx⟩
  have nm : ∀ u (i : Fin 5), ¬ s059toF X u = some i → u ∉ X i := fun u i h hu =>
    h ((hmem u i).2 hu)
  have habs : ∀ a b : Fin 5, ¬ RF (some a) (some b) ↔ (a, b) ∈ s149Abs := fun a b => by
    rw [H.arr, not_not]
  obtain ⟨v0, hv0, -⟩ := succA u0
  have hW : ∀ z, s059toF X z ≠ none → z ∈ s055Z x T ∪ (S ∪ C ∪ Q) := by
    intro z hz
    obtain ⟨i, -, hi⟩ := mem_biUnion.1
      (s165_toF_noncentral X (mem_filter.2 ⟨mem_univ _, hz⟩))
    fin_cases i
    · exact mem_union_left _ (mem_sdiff.1 hi).1
    · exact mem_union_right _ (mem_union_right _ hi)
    · exact mem_union_right _ (mem_union_left _ (mem_union_left _ hi))
    · exact mem_union_right _ (mem_union_left _ (mem_union_right _ hi))
    · exact mem_union_left _ (hTZ hi)
  refine (fun h => ⟨s059toF X, h.1, h.2, hW, hSCQ⟩)
    (s165_pm_toF RF x X hX hne ⟨v0, hv0⟩ ?_ ?_)
  · -- no arrow where the frame has none
    intro u v hno
    rcases hu : s059toF X u with _ | a
    · rw [hu] at hno; exact absurd (H.cen_out _) hno
    rcases hv : s059toF X v with _ | b
    · rw [hv] at hno; exact absurd (H.cen_in _) hno
    rw [hu, hv, habs] at hno
    have hua : u ∈ X a := (hmem u a).1 hu
    have hvb : v ∈ X b := (hmem v b).1 hv
    simp only [s149Abs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hno
    rcases hno with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩
    · exact hPhZ u hua v hvb
    · exact (s149_mem_Q.1 hvb).2.1 u hua
    · exact hSS u hua v hvb
    · exact hCS u hua v hvb
    · exact hTC u hua v hvb
    · exact hTT u hua v hvb
  · -- arrows into every cluster that the frame asks for
    intro u t ht
    rcases t with _ | j
    · obtain ⟨v, hv, hx⟩ := succA u
      exact ⟨v, s059toF_none hv, hx⟩
    have hj : ∀ a : Fin 5, (a, j) ∈ s149Abs → u ∉ X a := by
      intro a haj hua
      rw [(hmem u a).2 hua, ← not_not (a := RF (some a) (some j)), habs] at ht
      exact ht haj
    fin_cases j
    · exact sees u 0 (succPh u)
    · exact sees u 1 (hQ u (hj 2 (by decide)))
    · refine sees u 2 (hd1 u ?_)
      simp only [mem_union, not_or]
      exact ⟨hj 2 (by decide), hj 3 (by decide)⟩
    · refine sees u 3 (hd2 u (hj 4 (by decide)))
    · refine sees u 4 ?_
      have h0 := hj 0 (by decide)
      have h4 := hj 4 (by decide)
      by_cases hSC : u ∈ S ∨ u ∈ C
      · exact hd3 u (by rcases hSC with h | h <;> simp [h])
      by_cases huQ : u ∈ Q
      · exact (s149_mem_Q.1 huQ).2.2
      · rw [← s055_not_mem_Z]
        intro hZ
        exact h0 (mem_sdiff.2 ⟨hZ, by simp only [mem_union, not_or]; exact ⟨h4, huQ⟩⟩)

lemma s165_149_y_tendsto : Tendsto s062y15831 atTop atTop := by
  unfold s062y15831
  refine tendsto_nat_ceil_atTop.comp ?_
  exact ((Real.tendsto_logb_atTop (b := 2) (by norm_num)).comp s059_tendsto_L).const_mul_atTop
    (by norm_num)

lemma s165_149_sum4 : ∀ᶠ n : ℕ in atTop,
    ((s062k15831 n + s062c15831 n + s062y15831 n : ℕ) : ℝ) ≤ 4 * s059L n := by
  filter_upwards [s062_sizes15831, s149_yL] with n hs hyL
  obtain ⟨-, k2, -, -, -, -, c2, -, -, -, -, -, -, -⟩ := hs
  push_cast; linarith

theorem S165_149_t0 {RF : Option (Fin 5) → Option (Fin 5) → Prop} (H : S149Hyp RF) (r : ℕ) :
    Modal.Present (1 / 2) (Modal.s081Plus RF r) := by
  refine s062_present_half (m := 3) (R := 2) (Modal.s081Plus RF r)
    (fun n => s149D n (s062k15831 n) (s062c15831 n) (s062y15831 n) (s149M n))
    (fun n x => s059E15831 (s062y15831 n)
      (s062k15831 n + s062c15831 n + s062y15831 n + s149M n) x ∧ s165Ev r n x)
    (fun n => s062α15831 (s062k15831 n) (s062c15831 n) (s062y15831 n))
    s149ι s062i15831 s062i15831
    (K := 4) (by norm_num) (Eventually.of_forall fun n => s149_valid _ _ _ _)
    (Eventually.of_forall fun n ω hω => s062_card_A15831 hω)
    (s149_ι_tendsto.eventually (lt_mem_nhds one_pos)) s149_ι_tendsto ?_ ?_ ?_
    s062_Λ15831_ev (Eventually.of_forall fun n => Nat.le_ceil _) ?_ ?_ ?_
    (s165_notEv_and s149_notE_tendsto r)
  · -- the probability of one configuration
    filter_upwards [s062_sizes15831, s059_tendsto_L.eventually_ge_atTop 64, s149_mu_ev]
      with n hs hL hμ
    obtain ⟨-, -, k3, -, -, -, -, c3, -, -, y1, y3, -, -⟩ := hs
    obtain ⟨-, hμ2, hN⟩ := hμ
    have hL0 : 0 < s059L n := by linarith
    have hyL : (s062y15831 n : ℝ) + 2 * (2 + Real.log (s059L n)) ≤ s059L n := by
      have h8 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < s059L n / 8)
      rw [Real.log_div hL0.ne' (by norm_num)] at h8
      have : Real.log 8 ≤ 3 := by
        have : Real.log 8 = 3 * Real.log 2 := by
          rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
        have := Real.log_two_lt_d9; linarith
      linarith
    have hyk : s062y15831 n ≤ s062k15831 n := by
      have : (s062y15831 n : ℝ) ≤ s062k15831 n := by linarith
      exact_mod_cast this
    have hyc : s062y15831 n ≤ s062c15831 n := by
      have : (s062y15831 n : ℝ) ≤ s062c15831 n := by linarith
      exact_mod_cast this
    have hM : 5 / 4 * s149μ n (s062k15831 n) (s062c15831 n) (s062y15831 n) ≤ s149M n := by
      have : 5 * s059L n ≤ s149M n := Nat.le_ceil _
      linarith
    intro ω hω
    have hG := s062_pr_15831_ge (p := 1 / 2) (by norm_num) (by norm_num) hyk hyc (ω := ω) hω
    have hP := s149_pr_P_ge y1 hN hω hM
    have hGP := s149_pr_good hω
    rw [s149_t, hGP]
    have hP0 : 0 ≤ pr (1 / 2) (s149P (s149M n) ω) := pr_nonneg (by norm_num) (by norm_num) _
    have ha0 : 0 ≤ (1 - 1 / 2 : ℝ) ^ (s062α15831 (s062k15831 n) (s062c15831 n)
        (s062y15831 n)) * s062ι15831 (s062k15831 n) (s062c15831 n) (s062y15831 n) *
        s062e0 (1 - 1 / 2) (s062D15831 n (s062k15831 n) (s062c15831 n) (s062y15831 n)).s
          (s062D15831 n (s062k15831 n) (s062c15831 n) (s062y15831 n)).rq ^
          (n - (s062k15831 n + s062c15831 n + s062y15831 n)) := by
      have := s062e0_nonneg (q := 1 - 1 / 2) (by norm_num) (by norm_num)
        (s062D15831 n (s062k15831 n) (s062c15831 n) (s062y15831 n)).s
        (s062D15831 n (s062k15831 n) (s062c15831 n) (s062y15831 n)).rq
      have : 0 ≤ s062ι15831 (s062k15831 n) (s062c15831 n) (s062y15831 n) := by
        unfold s062ι15831
        have : (1 - 1 / 2 : ℝ) ^ s062y15831 n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        exact pow_nonneg (by linarith) _
      positivity
    unfold s149ι
    calc (1 - 1 / 2 : ℝ) ^ (s062α15831 (s062k15831 n) (s062c15831 n) (s062y15831 n)) *
          (s062ι15831 (s062k15831 n) (s062c15831 n) (s062y15831 n) * (1 - s149ε n)) *
          s062e0 (1 - 1 / 2) (s062D15831 n (s062k15831 n) (s062c15831 n) (s062y15831 n)).s
            (s062D15831 n (s062k15831 n) (s062c15831 n) (s062y15831 n)).rq ^
            (n - (s062k15831 n + s062c15831 n + s062y15831 n))
        = ((1 - 1 / 2 : ℝ) ^ (s062α15831 (s062k15831 n) (s062c15831 n) (s062y15831 n)) *
          s062ι15831 (s062k15831 n) (s062c15831 n) (s062y15831 n) *
          s062e0 (1 - 1 / 2) (s062D15831 n (s062k15831 n) (s062c15831 n) (s062y15831 n)).s
            (s062D15831 n (s062k15831 n) (s062c15831 n) (s062y15831 n)).rq ^
            (n - (s062k15831 n + s062c15831 n + s062y15831 n))) * (1 - s149ε n) := by ring
      _ ≤ ((1 - 1 / 2 : ℝ) ^ (s062α15831 (s062k15831 n) (s062c15831 n) (s062y15831 n)) *
          s062ι15831 (s062k15831 n) (s062c15831 n) (s062y15831 n) *
          s062e0 (1 - 1 / 2) (s062D15831 n (s062k15831 n) (s062c15831 n) (s062y15831 n)).s
            (s062D15831 n (s062k15831 n) (s062c15831 n) (s062y15831 n)).rq ^
            (n - (s062k15831 n + s062c15831 n + s062y15831 n))) *
            pr (1 / 2) (s149P (s149M n) ω) := mul_le_mul_of_nonneg_left hP ha0
      _ ≤ pr (1 / 2) (fun x => s059G15831 (ω 0) (ω 1) (ω 2) x) *
            pr (1 / 2) (s149P (s149M n) ω) := mul_le_mul_of_nonneg_right hG hP0
  · -- the total size
    filter_upwards [s062_sizes15831, s149_yL] with n hs hyL
    obtain ⟨-, k2, -, -, -, -, c2, -, -, -, -, -, -, -⟩ := hs
    rw [s149_t]
    push_cast; linarith
  · -- the outside requirements
    filter_upwards [s062_sizes15831, s149_yL, eventually_ge_atTop 1] with n hs hyL hn
    obtain ⟨-, -, -, -, k5, -, -, -, -, c5, -, -, -, -⟩ := hs
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    intro r
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, le_div_iff₀ hn0]
    fin_cases r
    · change (1 / 2 : ℝ) ^ s062k15831 n * n ≤ 4 * s059L n
      linarith
    · change (1 / 2 : ℝ) ^ s062c15831 n * n ≤ 4 * s059L n
      linarith
  · -- `E_low → ∞`: frame 15831's first moment times `1 - ε`
    have e : ∀ n, s062Elow (1 / 2)
        (s149D n (s062k15831 n) (s062c15831 n) (s062y15831 n) (s149M n))
        (s062α15831 (s062k15831 n) (s062c15831 n) (s062y15831 n)) (s149ι n) =
        s062Elow (1 / 2) (s062D15831 n (s062k15831 n) (s062c15831 n) (s062y15831 n))
          (s062α15831 (s062k15831 n) (s062c15831 n) (s062y15831 n))
          (s062ι15831 (s062k15831 n) (s062c15831 n) (s062y15831 n)) * (1 - s149ε n) := by
      intro n
      simp only [s062Elow, s149ι, s149D, s062D15831]
      ring
    simp only [e]
    have h1 : Tendsto (fun n => 1 - s149ε n) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub s149_eps_tendsto
    exact s062_Elow15831_tendsto.atTop_mul_pos one_pos h1
  · -- no middle range
    refine tendsto_const_nhds.congr fun n => ?_
    simp [s062Mid]
  · -- a good configuration gives an `ℱ^{+r}`-partition (Lemma 81)
    have hκ := s165κ_pos r
    filter_upwards [s062_sizes15831, s165_149_sum4, s165_pow_small s062y15831 s165_149_y_tendsto
      (c := s165κ r / 4) (by linarith), s165_L_pow_le 3 1 (c := s165κ r / 4) (by linarith),
      s165_L_pow_le 1 9 (c := s165κ r / 4) (by linarith),
      s165_L_pow_le 0 1 (c := s165κ r / 4) (by linarith)] with n hs h4 hZ h3 h1 h0
    obtain ⟨k1, -, -, -, -, c1, -, -, -, -, y1, -, -, -⟩ := hs
    intro x ω hω hG hE
    obtain ⟨f, hsurj, hpm, hW, hcard⟩ := s165_149_map H k1 c1 y1 le_rfl hω hG hE.1
    have hcen : IsCentral RF none := ⟨H.cen_out none, fun u => ⟨H.cen_out u, H.cen_in u⟩⟩
    refine s165_plus_det hcen hE.2 f hsurj hpm _ hW ?_
    obtain ⟨c0, c1', c2, -⟩ := s062_cfg3 hω
    simp only [s149D, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at c2
    have hT : (ω 2).Nonempty := by rw [← Finset.card_pos, c2]; omega
    have hZc := s165_Z_card hE.2.2 hT
    rw [c2] at hZc
    have hu := card_union_le (s055Z x (ω 2)) (ω 0 ∪ ω 1 ∪ s149Q ω x)
    have hM : (s149M n : ℝ) ≤ 5 * s059L n + 1 := by
      unfold s149M
      have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 5 * s059L n by
        have := s165_L_nonneg n; linarith)
      linarith
    have hcard' : ((ω 0 ∪ ω 1 ∪ s149Q ω x).card : ℝ) ≤
        s062k15831 n + s062c15831 n + s062y15831 n + s149M n := by exact_mod_cast hcard
    have hu' : ((s055Z x (ω 2) ∪ (ω 0 ∪ ω 1 ∪ s149Q ω x)).card : ℝ) ≤
        (s055Z x (ω 2)).card + (ω 0 ∪ ω 1 ∪ s149Q ω x).card := by exact_mod_cast hu
    have hZc' : ((s055Z x (ω 2)).card : ℝ) ≤
        2 * n * (1 / 2 : ℝ) ^ (min (s062y15831 n) ⌈s059L n⌉₊) + s059L n ^ 3 := hZc
    simp only [pow_one, pow_zero] at h1 h0
    push_cast at h4
    linarith

end Modal.Random
