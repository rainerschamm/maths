import Maths.Statements.S165Gen
import Maths.Statements.S123

/-!
# S165 (Corollary 165 = Corollary 7.48), the row 123 (class S)

**Statement (this row).** Let `p = 1/2` and `r ≥ 0`. The three classes of Theorem 123
(triangle with a pendant: 20839933, 20840189, 20840317) with `r` further complete points are
present.

**Proof (the book's route, class S).** The partition of the Lean proof (`s123_map`) has the
clusters `X, Y, W, T` of the configuration (`|U| ≤ 4M < 4(L + 1)`) and `V`, the points outside
`U` that send no arrow into `T`, `|T| = t ≥ 0.9L - 1`; so its non-central points lie in
`Z(T) ∪ U`, `o(n)` points on the event of Lemma 162. The second moment of the Lean proof
(`s123_present_gen`) is rerun with the target `ℱ^{+r}` and the event `s165Ev r` added; Lemma 81
(`s165_plus_det`) gives the `ℱ^{+r}`-partition.

* `s165_123_map`: `s123_map` with the map exposed (a copy of its proof).
* `s165_123_present_gen`: a copy of `s123_present_gen` for `ℱ^{+r}`.
* `S165_123A`, `S165_123B`, `S165_123C`.

**Not formalised.** Nothing of this row beyond the three classes of the Lean Theorem 123.

Verified (AI session, 26 December 2026), not reviewed by a person.
-/

namespace Modal.Random

open Finset

variable {n : ℕ}

theorem s165_123_map (j : Fin 3) {c : ℕ}
    (hF : ∀ a b, ¬ s017codeFrame 5 c a b ↔ (a = some 0 ∧ b = some 1) ∨
      ∃ e, a = some (s123f (s123P j e).1) ∧ b = some (s123f (s123P j e).2))
    {s : Fin 4 → ℕ} {b : ℕ} {ω : Fin 4 → Finset (Fin n)} (hω : ω ∈ s062Cfg n s)
    (hs : ∀ i, 1 ≤ s i) (hb : (s062U ω).card ≤ b) (hbn : b ≤ n)
    {x : Fin n × Fin n → Bool} (hG : s121Good (s123P j) ω x) (hE : s121Ev (s 3) b x) :
    ∃ f : Fin n → Option (Fin 5), Function.Surjective f ∧
      IsPMorphism (fun u v : Fin n => x (u, v) = true) (s017codeFrame 5 c) f ∧
      ∀ z, f z ≠ none → z ∈ s162Z x (ω 3) ∪ s062U ω := by
  classical
  obtain ⟨c0, c1, c2, c3, -⟩ := s062_cfg4 hω
  set X := s121X ω x with hXdef
  have mX0 : ∀ u, u ∈ X 0 ↔ u ∉ s062U ω ∧ ∀ w ∈ ω 3, x (u, w) = false := fun u => by
    simp [X, s121X]
  have hXf : ∀ k, X (s123f k) = ω k := s123_Xf ω x
  have hX : ∀ i j, i ≠ j → Disjoint (X i) (X j) := by
    have hV : ∀ k : Fin 4, Disjoint (X 0) (ω k) := fun k => Finset.disjoint_left.2
      fun u hu hk => ((mX0 u).1 hu).1 (s062_mem_U.2 ⟨k, hk⟩)
    have hd := (s062_mem_cfg.1 hω).2
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij <;>
      first
        | exact hV _ | exact (hV _).symm | exact hd _ _ (by decide)
  obtain ⟨B, hUB, hB⟩ := Finset.exists_superset_card_eq hb (by simpa using hbn)
  have hT : ω 3 ∈ powersetCard (s 3) (univ : Finset (Fin n)) :=
    mem_powersetCard.2 ⟨subset_univ _, c3⟩
  have hBm : B ∈ powersetCard b (univ : Finset (Fin n)) := mem_powersetCard.2 ⟨subset_univ _, hB⟩
  have hne3 : ∀ k : Fin 4, (ω k).Nonempty := fun k =>
    Finset.card_pos.1 (by rw [(s062_mem_cfg.1 hω).1 k]; exact hs k)
  have hR : (ω 0).Nonempty := hne3 0
  have hne : ∀ i, (X i).Nonempty := by
    intro i
    fin_cases i
    · obtain ⟨⟨v, hvB, -, hv⟩, -⟩ := hE _ hT _ hBm hR.choose
      exact ⟨v, (mX0 v).2 ⟨fun h => hvB (hUB h), hv⟩⟩
    · exact hne3 3
    · exact hne3 0
    · exact hne3 1
    · exact hne3 2
  have hout : ∀ v, v ∉ s062U ω → (∃ w ∈ ω 3, x (v, w) = true) → ∀ i, v ∉ X i := by
    intro v hvU ⟨w, hw, hx⟩ i hi
    fin_cases i
    · rw [((mX0 v).1 hi).2 w hw] at hx; exact Bool.false_ne_true hx
    · exact hvU (s062_mem_U.2 ⟨3, hi⟩)
    · exact hvU (s062_mem_U.2 ⟨0, hi⟩)
    · exact hvU (s062_mem_U.2 ⟨1, hi⟩)
    · exact hvU (s062_mem_U.2 ⟨2, hi⟩)
  have hA : ∃ v, ∀ i, v ∉ X i := by
    obtain ⟨-, ⟨v, hvB, -, w, hw, hx⟩⟩ := hE _ hT _ hBm hR.choose
    exact ⟨v, hout v (fun h => hvB (hUB h)) ⟨w, hw, hx⟩⟩
  have e : ∀ v i, s059toF X v = some i ↔ v ∈ X i := s059toF_eq_some hX
  have en : ∀ v, s059toF X v = none ↔ ∀ i, v ∉ X i := s059toF_eq_none hX
  have hW : ∀ z, s059toF X z ≠ none → z ∈ s162Z x (ω 3) ∪ s062U ω := by
    intro z hz
    obtain ⟨i, -, hi⟩ := mem_biUnion.1 (s165_toF_noncentral X (mem_filter.2 ⟨mem_univ _, hz⟩))
    fin_cases i
    · exact mem_union_left _ (by simpa [s162Z] using ((mX0 z).1 hi).2)
    all_goals exact mem_union_right _ (s062_mem_U.2 ⟨_, hi⟩)
  refine (fun h => ⟨s059toF X, h.1, h.2, hW⟩) (s165_pm_toF _ x X hX hne hA ?_ ?_)
  · intro u v h
    rcases (hF _ _).1 h with ⟨h1, h2⟩ | ⟨e', h1, h2⟩
    · rw [e] at h1 h2
      exact ((mX0 u).1 h1).2 v h2
    · rw [e, hXf] at h1 h2
      exact s121_forb hG (s121_mem_forb.2 ⟨e', h1, h2⟩)
  · intro u z hz
    -- the core sets
    have hcore : ∀ k : Fin 3, s017codeFrame 5 c (s059toF X u) (some (s123f k.castSucc)) →
        ∃ v ∈ ω k.castSucc, x (u, v) = true := by
      intro k hk
      refine s121_hit hG k fun hN => ?_
      obtain ⟨e', he, hue⟩ := s121_mem_N.1 hN
      have hu : s059toF X u = some (s123f (s123P j e').1) := (e u _).2 (by rw [hXf]; exact hue)
      rw [hu] at hk
      exact (hF _ _).2 (Or.inr ⟨e', rfl, by rw [he]⟩) hk
    rcases z with _ | i
    · obtain ⟨-, ⟨v, hvB, hxuv, w, hw, hvw⟩⟩ := hE _ hT _ hBm u
      exact ⟨v, (en v).2 (hout v (fun h => hvB (hUB h)) ⟨w, hw, hvw⟩), hxuv⟩
    fin_cases i
    · obtain ⟨⟨v, hvB, hxuv, hv⟩, -⟩ := hE _ hT _ hBm u
      exact ⟨v, (e v 0).2 ((mX0 v).2 ⟨fun h => hvB (hUB h), hv⟩), hxuv⟩
    · have hu0 : u ∉ X 0 := fun hu => by
        rw [(e u 0).2 hu] at hz
        exact (hF _ _).2 (Or.inl ⟨rfl, rfl⟩) hz
      by_cases hU' : u ∈ s062U ω
      · obtain ⟨v, hv, hx⟩ := hG.2 u hU'
        exact ⟨v, (e v 1).2 hv, hx⟩
      · have : ¬ ∀ w ∈ ω 3, x (u, w) = false := fun h => hu0 ((mX0 u).2 ⟨hU', h⟩)
        push Not at this
        obtain ⟨v, hv, hx⟩ := this
        exact ⟨v, (e v 1).2 hv, by simpa using hx⟩
    · obtain ⟨v, hv, hx⟩ := hcore 0 hz
      exact ⟨v, (e v 2).2 hv, hx⟩
    · obtain ⟨v, hv, hx⟩ := hcore 1 hz
      exact ⟨v, (e v 3).2 hv, hx⟩
    · obtain ⟨v, hv, hx⟩ := hcore 2 hz
      exact ⟨v, (e v 4).2 hv, hx⟩

open Filter Topology

theorem s165_123_present_gen (j : Fin 3) (c : ℕ) (r : ℕ)
    (hF : ∀ a b, ¬ s017codeFrame 5 c a b ↔ (a = some 0 ∧ b = some 1) ∨
      ∃ e, a = some (s123f (s123P j e).1) ∧ b = some (s123f (s123P j e).2))
    (s : ℕ → Fin 4 → ℕ) (hs : ∀ᶠ n in atTop, s123SizeHyp s n)
    (hE : Tendsto (fun n => s062Elow (1 / 2) (s123D j n (s n)) (s123α (s n) j)
      (s123ι n (s n))) atTop atTop) :
    Modal.Present (1 / 2) (Modal.s081Plus (s017codeFrame 5 c) r) := by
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
  refine s123_present_half (m := 4) (R := 3) (Modal.s081Plus (s017codeFrame 5 c) r)
    (fun n => s123D j n (s n))
    (c := 63 / 64) (by norm_num) (by norm_num)
    (fun n x => s121Ev (s121t n) (4 * s121M n) x ∧ s165Ev r n x)
    (fun n => s123α (s n) j) (fun n => s123ι n (s n)) (fun _ => 2)
    (fun n => s123far (s121M n)) (K := 5) (by norm_num)
    (Eventually.of_forall fun n => s121_valid (s123P j) n _) ?_
    (hι.eventually (lt_mem_nhds one_pos)) hι hπv ?_ hεv ?_
    (Eventually.of_forall fun _ => by norm_num) ?_ ?_ ?_ ?_ (s165_notEv_and s121_ev_tendsto r)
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
    have ht : ∀ᶠ n : ℕ in atTop, 9 / 10 * s059L n - 1 ≤ s n 3 := by
      filter_upwards [s123_sizes hs] with n hz
      exact hz.2.2.2.2.2.2.2.2.2.2.1
    filter_upwards [s123_sizes hs, hs, s165_sizeS (fun n => s n 3) (by norm_num) ht 4
      (s165κ_pos r)] with n hz hs' hsz x ω hω hG hEv
    obtain ⟨hL, hn, hnL, -, j2, h1, -, hsum, -⟩ := hz
    have hU : (s062U ω).card ≤ 4 * s121M n := by rw [s062_card_U hω]; exact hsum
    have hbn : 4 * s121M n ≤ n := by
      have hL3 : s059L n ≤ s059L n ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
      have : ((4 * s121M n : ℕ) : ℝ) ≤ n := by push_cast; nlinarith
      exact_mod_cast this
    have hEv' : s121Ev (s n 3) (4 * s121M n) x := by rw [hs'.1]; exact hEv.1
    obtain ⟨f, hsf, hpf, hW⟩ := s165_123_map j hF hω h1 hU hbn hG hEv'
    refine s165_plus_det (s017codeFrame_central 5 c) hEv.2 f hsf hpf _ hW ?_
    obtain ⟨-, -, -, c3', -⟩ := s062_cfg4 hω
    have c3 : (ω 3).card = s n 3 := c3'
    have hT : (ω 3).Nonempty := by rw [← Finset.card_pos, c3]; exact h1 3
    have hZ := s165_Z_card hEv.2.2 hT
    rw [c3] at hZ
    have hu := card_union_le (s162Z x (ω 3)) (s062U ω)
    have hu' : ((s162Z x (ω 3) ∪ s062U ω).card : ℝ) ≤
        (s162Z x (ω 3)).card + (s062U ω).card := by exact_mod_cast hu
    have hU' : ((s062U ω).card : ℝ) ≤ 4 * s121M n := by exact_mod_cast hU
    linarith

/-- **Corollary 165, row 123, case A**: class 20839933 with `r` further complete points is
present at `p = 1/2`. -/
theorem S165_123A (r : ℕ) :
    Modal.Present (1 / 2) (Modal.s081Plus (s017codeFrame 5 20839933) r) :=
  s165_123_present_gen 2 20839933 r (by decide) s123sA s123_sA_hyp s123A_tendsto

/-- **Corollary 165, row 123, case B**: class 20840189 with `r` further complete points. -/
theorem S165_123B (r : ℕ) :
    Modal.Present (1 / 2) (Modal.s081Plus (s017codeFrame 5 20840189) r) :=
  s165_123_present_gen 1 20840189 r (by decide) s123sB s123_sB_hyp s123B_tendsto

/-- **Corollary 165, row 123, case C**: class 20840317 with `r` further complete points. -/
theorem S165_123C (r : ℕ) :
    Modal.Present (1 / 2) (Modal.s081Plus (s017codeFrame 5 20840317) r) :=
  s165_123_present_gen 0 20840317 r (by decide) s123sC s123_sC_hyp s123C_tendsto

end Modal.Random
