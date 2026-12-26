import Maths.Statements.S165Gen2
import Maths.Statements.S131

/-!
# S165 (Corollary 165 = Corollary 7.48), the row 131 (class S)

**Statement (this row).** Let `p = 1/2` and `r ≥ 0`. If `ℱ` satisfies `S131Hyp` (Theorem 131,
both cases: any values of the flags `a` and `l`), then `ℱ^{+r}` is present.

**Proof (the book's route, class S).** The partition of the Lean proof (`s131_partition`) sends
`R, Q, T, V` (the configuration, `|U| = t ≤ 4L`) to `q, r, t, v`, the points outside `U` without
an arrow into `V` to `w`, and the rest to the central point `x`. So the non-central points lie
in `Z(V) ∪ U`, with `|V| = y = ⌈2 log₂ L⌉ → ∞`, which has `o(n)` points on the event of
Lemma 162. The second moment of the Lean proof (`s131_present`) is rerun with the target
`ℱ^{+r}` and the event `s165Ev r` added; Lemma 81 (`s165_plus_det`) gives the
`ℱ^{+r}`-partition.

* `s165_131_partition`, `s165_131_map`: `s131_partition`, `s131_map` with the map exposed
  (copies of their proofs).
* `S165_131`.

**Not formalised.** Nothing more for this row.

Verified (AI session, 26 December 2026), not reviewed by a person.
-/

namespace Modal.Random

open Finset

variable {n : ℕ}

variable {X : Type*} {RF : X → X → Prop} {cx cr cq ct cv cw : X} {a l : Bool}

theorem s165_131_partition (H : S131Hyp RF cx cr cq ct cv cw a l) {s : Fin 4 → ℕ}
    {ω : Fin 4 → Finset (Fin n)} (hω : ω ∈ s062Cfg n s) (hne : ∀ i, (ω i).Nonempty)
    {xs : Fin n × Fin n → Bool} (hG : s131Good a l ω xs)
    (hP : ∀ u, ∃ v, v ∉ s062U ω ∧ (∀ w ∈ ω 3, xs (v, w) = false) ∧ xs (u, v) = true)
    (hA : ∀ u, ∃ v, v ∉ s062U ω ∧ (∃ w ∈ ω 3, xs (v, w) = true) ∧ xs (u, v) = true) :
    ∃ f : Fin n → X, Function.Surjective f ∧
      IsPMorphism (fun u v : Fin n => xs (u, v) = true) RF f ∧
      ∀ z, f z ≠ cx → z ∈ s162Z xs (ω 3) ∪ s062U ω := by
  classical
  obtain ⟨dxr, dxq, dxt, dxv, dxw, drq, drt, drv, drw, dqt, dqv, dqw, dtv, dtw, dvw⟩ :=
    H.distinct
  obtain ⟨hG1, hS1⟩ := hG
  have d := fun {i j : Fin 4} (h : i ≠ j) {u : Fin n} (hu : u ∈ ω i) => s079_d hω h hu
  have hS : ∀ u, u ∈ s062U ω ↔ u ∈ ω 0 ∨ u ∈ ω 1 ∨ u ∈ ω 2 ∨ u ∈ ω 3 := fun u =>
    s062_mem_U4
  set f := s131map cx cr cq ct cv cw ω xs with hfdef
  have f0 : ∀ u, f u = cq ↔ u ∈ ω 0 := fun u => by
    simp only [f, s131map]
    by_cases h0 : u ∈ ω 0
    · simp [h0]
    · simp only [h0, ite_false, iff_false]
      split_ifs <;> first
        | exact drq | exact dqt.symm | exact dqv.symm | exact dqw.symm | exact dxq
  have f1 : ∀ u, f u = cr ↔ u ∈ ω 1 := fun u => by
    simp only [f, s131map]
    by_cases h1 : u ∈ ω 1
    · simp [h1, d (by decide : (1 : Fin 4) ≠ 0) h1]
    · simp only [h1, iff_false]
      split_ifs <;> first
        | exact drq.symm | exact drt.symm | exact drv.symm | exact drw.symm | exact dxr
        | contradiction
  have f2 : ∀ u, f u = ct ↔ u ∈ ω 2 := fun u => by
    simp only [f, s131map]
    by_cases h2 : u ∈ ω 2
    · simp [h2, d (by decide : (2 : Fin 4) ≠ 0) h2, d (by decide : (2 : Fin 4) ≠ 1) h2]
    · simp only [h2, iff_false]
      split_ifs <;> first
        | exact dqt | exact drt | exact dtv.symm | exact dtw.symm | exact dxt | contradiction
  have f3 : ∀ u, f u = cv ↔ u ∈ ω 3 := fun u => by
    simp only [f, s131map]
    by_cases h3 : u ∈ ω 3
    · simp [h3, d (by decide : (3 : Fin 4) ≠ 0) h3, d (by decide : (3 : Fin 4) ≠ 1) h3,
        d (by decide : (3 : Fin 4) ≠ 2) h3]
    · simp only [h3, iff_false]
      split_ifs <;> first
        | exact dqv | exact drv | exact dtv | exact dvw.symm | exact dxv | contradiction
  have hO : ∀ u, u ∉ s062U ω → u ∉ ω 0 ∧ u ∉ ω 1 ∧ u ∉ ω 2 ∧ u ∉ ω 3 := fun u hU =>
    ⟨fun h => hU ((hS u).2 (Or.inl h)), fun h => hU ((hS u).2 (Or.inr (Or.inl h))),
      fun h => hU ((hS u).2 (Or.inr (Or.inr (Or.inl h)))),
      fun h => hU ((hS u).2 (Or.inr (Or.inr (Or.inr h))))⟩
  have fU : ∀ u, u ∈ s062U ω → f u ≠ cw ∧ f u ≠ cx := fun u hU => by
    rcases (hS u).1 hU with h | h | h | h
    · rw [(f0 u).2 h]; exact ⟨dqw, dxq.symm⟩
    · rw [(f1 u).2 h]; exact ⟨drw, dxr.symm⟩
    · rw [(f2 u).2 h]; exact ⟨dtw, dxt.symm⟩
    · rw [(f3 u).2 h]; exact ⟨dvw, dxv.symm⟩
  have fO : ∀ u, u ∉ s062U ω → ((∀ w ∈ ω 3, xs (u, w) = false) → f u = cw) ∧
      (¬ (∀ w ∈ ω 3, xs (u, w) = false) → f u = cx) := fun u hU => by
    obtain ⟨h0, h1, h2, h3⟩ := hO u hU
    refine ⟨fun h4 => ?_, fun h4 => ?_⟩
    · simp only [f, s131map, h0, h1, h2, h3, ite_false]
      exact ite_eq_left_of_eq_true _ _ (eq_true h4)
    · simp only [f, s131map, h0, h1, h2, h3, ite_false]
      exact ite_eq_right_of_eq_false _ _ (eq_false h4)
  have fw : ∀ u, f u = cw ↔ u ∉ s062U ω ∧ ∀ w ∈ ω 3, xs (u, w) = false := fun u => by
    by_cases hU : u ∈ s062U ω
    · exact ⟨fun h => absurd h (fU u hU).1, fun h => absurd hU h.1⟩
    · by_cases h4 : ∀ w ∈ ω 3, xs (u, w) = false
      · exact ⟨fun _ => ⟨hU, h4⟩, fun _ => (fO u hU).1 h4⟩
      · rw [(fO u hU).2 h4]
        exact ⟨fun h => absurd h dxw, fun h => absurd h.2 h4⟩
  have fx : ∀ u, f u = cx ↔ u ∉ s062U ω ∧ ∃ w ∈ ω 3, xs (u, w) = true := fun u => by
    by_cases hU : u ∈ s062U ω
    · exact ⟨fun h => absurd h (fU u hU).2, fun h => absurd hU h.1⟩
    · by_cases h4 : ∀ w ∈ ω 3, xs (u, w) = false
      · rw [(fO u hU).1 h4]
        refine ⟨fun h => absurd h dxw.symm, fun ⟨_, w, hw, hx⟩ => ?_⟩
        rw [h4 w hw] at hx; exact absurd hx Bool.false_ne_true
      · refine ⟨fun _ => ⟨hU, ?_⟩, fun _ => (fO u hU).2 h4⟩
        push Not at h4
        obtain ⟨w, hw, hx⟩ := h4
        exact ⟨w, hw, by simpa using hx⟩
  set P : X → Finset (Fin n) := fun z => univ.filter (fun u => f u = z) with hPdef
  have hPm : ∀ u z, u ∈ P z ↔ f u = z := fun u z => by simp [P]
  have hW : ∀ z, f z ≠ cx → z ∈ s162Z xs (ω 3) ∪ s062U ω := by
    intro z hz
    by_cases hU : z ∈ s062U ω
    · exact mem_union_right _ hU
    · by_cases h4 : ∀ w ∈ ω 3, xs (z, w) = false
      · exact mem_union_left _ (by simpa [s162Z] using h4)
      · exact absurd ((fO z hU).2 h4) hz
  refine (fun h => ⟨f, h.1, h.2, hW⟩)
    (s165_pm_of_clusters RF xs f P (fun v z => (hPm v z).symm) ?_ ?_ ?_)
  · -- the clusters are not empty
    intro z
    obtain ⟨u0, -⟩ := hne 0
    rcases H.points z with rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨v, hv, hw, -⟩ := hA u0
      exact ⟨v, (hPm v _).2 ((fx v).2 ⟨hv, hw⟩)⟩
    · obtain ⟨v, hv⟩ := hne 1; exact ⟨v, (hPm v _).2 ((f1 v).2 hv)⟩
    · obtain ⟨v, hv⟩ := hne 0; exact ⟨v, (hPm v _).2 ((f0 v).2 hv)⟩
    · obtain ⟨v, hv⟩ := hne 2; exact ⟨v, (hPm v _).2 ((f2 v).2 hv)⟩
    · obtain ⟨v, hv⟩ := hne 3; exact ⟨v, (hPm v _).2 ((f3 v).2 hv)⟩
    · obtain ⟨v, hv, hw, -⟩ := hP u0
      exact ⟨v, (hPm v _).2 ((fw v).2 ⟨hv, hw⟩)⟩
  · -- the absent arrows
    intro z z' hzz u hu v hv
    rw [hPm] at hu hv
    rcases (H.absent z z').1 hzz with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨ha, h1, h2⟩ | ⟨ha, h1, h2⟩ | ⟨hl, h1, h2⟩ <;> subst h1 h2
    · exact s131_forb79 hG1 (s079_mem_A.2 (Or.inl ⟨(f1 u).1 hu, (f0 v).1 hv⟩))
    · exact s131_forb79 hG1 (s079_mem_A.2 (Or.inr (Or.inl ⟨(f0 u).1 hu, (f1 v).1 hv⟩)))
    · exact s131_forb79 hG1 (s079_mem_A.2 (Or.inr (Or.inr (Or.inl
        ⟨(f2 u).1 hu, (f0 v).1 hv⟩))))
    · exact ((fw u).1 hu).2 v ((f3 v).1 hv)
    · exact s131_forb79 hG1 (s079_mem_A.2 (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨ha, (f3 u).1 hu, (f2 v).1 hv⟩)))))
    · exact s131_forb79 hG1 (s079_mem_A.2 (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨ha, (f2 u).1 hu, (f3 v).1 hv⟩)))))
    · exact s131_forb hG1 (s131_mem_A.2 (Or.inr ⟨hl, (f3 u).1 hu, (f3 v).1 hv⟩))
  · -- the present arrows
    intro z z' hzz u hu
    rw [hPm] at hu
    have hnot := fun h => (H.absent z z').2 h hzz
    rcases H.points z' with rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨v, hv, hw, hx⟩ := hA u
      exact ⟨v, (hPm v _).2 ((fx v).2 ⟨hv, hw⟩), hx⟩
    · -- `z' = r`: `z ≠ q'`
      have h0 : u ∉ ω 0 := fun h => hnot (Or.inr (Or.inl ⟨by rw [← hu]; exact (f0 u).2 h, rfl⟩))
      obtain ⟨v, hv, hx⟩ := s131_hit1 hG1 h0
      exact ⟨v, (hPm v _).2 ((f1 v).2 hv), hx⟩
    · -- `z' = q'`: `z ≠ r, t`
      have h1 : u ∉ ω 1 := fun h => hnot (Or.inl ⟨by rw [← hu]; exact (f1 u).2 h, rfl⟩)
      have h2 : u ∉ ω 2 := fun h => hnot (Or.inr (Or.inr (Or.inl
        ⟨by rw [← hu]; exact (f2 u).2 h, rfl⟩)))
      obtain ⟨v, hv, hx⟩ := s131_hit0 hG1 h1 h2
      exact ⟨v, (hPm v _).2 ((f0 v).2 hv), hx⟩
    · -- `z' = t`
      have h3 : a = true → u ∉ ω 3 := fun ha h => hnot (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨ha, by rw [← hu]; exact (f3 u).2 h, rfl⟩)))))
      obtain ⟨v, hv, hx⟩ := s131_hit2 hG1 h3
      exact ⟨v, (hPm v _).2 ((f2 v).2 hv), hx⟩
    · -- `z' = v`
      have hsrc : u ∈ s131src a l ω ∨ (u ∉ s062U ω ∧ ∃ w ∈ ω 3, xs (u, w) = true) := by
        rcases H.points z with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inr ((fx u).1 hu)
        · exact Or.inl (s131_mem_src.2 (Or.inr (Or.inl ((f1 u).1 hu))))
        · exact Or.inl (s131_mem_src.2 (Or.inl ((f0 u).1 hu)))
        · have ha : a = true := by
            cases a
            · exact absurd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                ⟨rfl, rfl, rfl⟩)))))) hnot
            · rfl
          exact Or.inl (s131_mem_src.2 (Or.inr (Or.inr (Or.inl ⟨ha, (f2 u).1 hu⟩))))
        · have hl : l = true := by
            cases l
            · exact absurd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                ⟨rfl, rfl, rfl⟩)))))) hnot
            · rfl
          exact Or.inl (s131_mem_src.2 (Or.inr (Or.inr (Or.inr ⟨hl, (f3 u).1 hu⟩))))
        · exact absurd (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) hnot
      rcases hsrc with h | ⟨-, w, hw, hx⟩
      · obtain ⟨v, hv, hx⟩ := hS1 u h
        exact ⟨v, (hPm v _).2 ((f3 v).2 hv), hx⟩
      · exact ⟨w, (hPm w _).2 ((f3 w).2 hw), hx⟩
    · -- `z' = w`
      obtain ⟨v, hv, hw, hx⟩ := hP u
      exact ⟨v, (hPm v _).2 ((fw v).2 ⟨hv, hw⟩), hx⟩

open Filter Topology Modal.S045

lemma s165_131_map (H : S131Hyp RF cx cr cq ct cv cw a l) : ∀ᶠ n : ℕ in atTop, ∀ x,
    ∀ ω ∈ s062Cfg n (s131Dn a l n).s, (s131Dn a l n).Good ω x →
      s132Ev 0 (n / (0 + 1)) (s131y n) (s131M n) x →
      ∃ f : Fin n → X, Function.Surjective f ∧
        IsPMorphism (fun u v : Fin n => x (u, v) = true) RF f ∧
        ∀ z, f z ≠ cx → z ∈ s162Z x (ω 3) ∪ s062U ω := by
  filter_upwards [s062_sizes30639, s131_b_facts, s131_y_facts] with n hs hb hy
  obtain ⟨⟨k1, -, -, -, -⟩, ⟨c1, -, -, -, -⟩, -, -⟩ := hs
  obtain ⟨b1, -, -, -, -⟩ := hb
  obtain ⟨y2, -⟩ := hy
  intro x ω hω hG hE
  have hω4 : ω ∈ s062Cfg n ![s062k30639 n, s062c30639 n, s131b n, s131y n] := hω
  obtain ⟨c0', c1', c2', c3', -⟩ := s062_cfg4 hω4
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at c0' c1' c2' c3'
  have hne : ∀ i, (ω i).Nonempty := by
    have h0 : (ω 0).Nonempty := Finset.card_pos.1 (by rw [c0']; omega)
    have h1 : (ω 1).Nonempty := Finset.card_pos.1 (by rw [c1']; omega)
    have h2 : (ω 2).Nonempty := Finset.card_pos.1 (by rw [c2']; omega)
    have h3 : (ω 3).Nonempty := Finset.card_pos.1 (by rw [c3']; omega)
    intro i; fin_cases i
    exacts [h0, h1, h2, h3]
  -- the successors outside the configuration
  have hout : ∀ u (a' : Bool), ∃ v, v ∉ s062U ω ∧
      ((∀ w ∈ ω 3, x (v, w) = false) ↔ a' = false) ∧ x (u, v) = true := by
    intro u a'
    have h := hE (ω 3) c3' u 0 a' true (fun h => absurd h (by decide))
    set S := (s132W (n / (0 + 1)) (0 : Fin 1).val \ ω 3).filter
      (fun v => s132Ok x (ω 3) a' true v ∧ x (u, v) = true)
    by_contra hno
    push Not at hno
    have hsub : S ⊆ ω 0 ∪ ω 1 ∪ ω 2 := by
      intro v hv
      obtain ⟨hv1, hok, hx⟩ := by simpa [S] using hv
      by_contra hv'
      have hvU : v ∉ s062U ω := by
        rw [s062_mem_U4]
        simp only [mem_union, not_or] at hv'
        rintro (h | h | h | h)
        exacts [hv'.1.1 h, hv'.1.2 h, hv'.2 h, hv1.2 h]
      exact hno v hvU hok.1 hx
    have hc := (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    rw [c0', c1', c2'] at hc
    change s062k30639 n + s062c30639 n + s131b n < S.card at h
    omega
  refine s165_131_partition H hω hne hG ?_ ?_
  · intro u
    obtain ⟨v, hv, h1, h2⟩ := hout u false
    exact ⟨v, hv, h1.2 rfl, h2⟩
  · intro u
    obtain ⟨v, hv, h1, h2⟩ := hout u true
    refine ⟨v, hv, ?_, h2⟩
    by_contra h
    push Not at h
    exact absurd (h1.1 fun w hw => by simpa using h w hw) (by decide)

/-- **Corollary 165, row 131** (class S, both cases `a` and both cases `l`): a frame with
`S131Hyp` and `r` further complete points is present at `p = 1/2`. -/
theorem S165_131 (H : S131Hyp RF cx cr cq ct cv cw a l) (r : ℕ) :
    Modal.Present (1 / 2) (Modal.s081Plus RF r) := by
  refine s079_present_half (m := 4) (R := 4) (Modal.s081Plus RF r) (s131Dn a l)
    (fun n x => s132Ev 0 (n / (0 + 1)) (s131y n) (s131M n) x ∧ s165Ev r n x)
    (s131αn l) s131ι s131Cl (fun n => s079far (s062j30639 n)) (K := 5) (by norm_num)
    (Eventually.of_forall (s131_valid a l)) ?_
    (s131_ι_half.mono fun n h => by linarith) s131_ι_tendsto (s131_pi a l) ?_ ?_ (s131_Lam a l)
    ?_ (s131_close a l) ?_ (s131_ClE a l) ?_ (s165_notEv_and s131_notEv_tendsto r)
  · exact Eventually.of_forall fun n ω hω => s131_card_A a l hω
  · filter_upwards [s131_t_le, eventually_ge_atTop 1] with n ht hn
    rw [s131_sum_s]
    have : 0 ≤ s059L n := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
    linarith [ht.1]
  · filter_upwards [s131_eps, eventually_ge_atTop 1] with n hε hn r
    refine (hε r).trans ?_
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have : 0 ≤ s059L n := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
    exact div_le_div_of_nonneg_right (by linarith) hn0.le
  · filter_upwards [s131_Cl_le] with n h; exact h.1
  · filter_upwards [s131_Elow_ge a l] with n h
    exact lt_of_lt_of_le (Real.exp_pos _) h
  · have hy : Tendsto s131y atTop atTop := by
      refine s165_tendsto_of_pow s131y ?_
      filter_upwards [s131_y_facts, s059_tendsto_L.eventually_ge_atTop 1] with n h hL
      rw [le_div_iff₀ (by positivity)]
      linarith [h.2.2.1]
    filter_upwards [s165_131_map H, s131_t_le, s165_sizeS2 s131y s131y hy hy 4 (s165κ_pos r),
      s131_y_facts] with n hm ht hsz hyf x ω hω hG hE
    obtain ⟨f, hsf, hpf, hW⟩ := hm x ω hω hG hE.1
    refine s165_plus_det H.central hE.2 f hsf hpf _ hW ?_
    have hω4 : ω ∈ s062Cfg n ![s062k30639 n, s062c30639 n, s131b n, s131y n] := hω
    obtain ⟨-, -, -, c3', -⟩ := s062_cfg4 hω4
    have c3 : (ω 3).card = s131y n := c3'
    have hT : (ω 3).Nonempty := by
      rw [← Finset.card_pos, c3]
      have := hyf.1
      omega
    have hZ := s165_Z_card hE.2.2 hT
    rw [c3] at hZ
    have hU : (s062U ω).card = s131t n := by rw [s062_card_U hω, s131_sum_s]
    have hu := card_union_le (s162Z x (ω 3)) (s062U ω)
    have hu' : ((s162Z x (ω 3) ∪ s062U ω).card : ℝ) ≤
        (s162Z x (ω 3)).card + (s062U ω).card := by exact_mod_cast hu
    rw [hU] at hu'
    have hp : 0 ≤ 2 * n * (1 / 2 : ℝ) ^ (min (s131y n) ⌈s059L n⌉₊) + s059L n ^ 3 := by
      have := s165_L_nonneg n
      positivity
    linarith [ht.1]

end Modal.Random
