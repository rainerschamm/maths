import Maths.Statements.S165Gen
import Maths.Statements.S138

/-!
# S165 (Corollary 165 = Corollary 7.48), the row 138 (class S)

**Statement (this row).** Let `p = 1/2` and `r ≥ 0`. The four classes of Theorem 138 (core with a
leaf: 20839903, 20840159, 20840287, 20905943) with `r` further complete points are present.

**Proof (the book's route, class S).** The partition of the Lean proof (`s138_map`) has five
clusters, the sets of the configuration, and the rest central, so its non-central points lie in
`U`, `|U| ≤ 5M < 5(L + 1)` (`s138_sizes`). The second moment of the Lean proof
(`s138_present_gen`, its two instances and the four cases) is rerun with the target `ℱ^{+r}`
and the event `s165Ev r` added; Lemma 81 (`s165_plus_det`) gives the `ℱ^{+r}`-partition.

* `s165_138_map`: `s138_map` with the map exposed (a copy of its proof).
* `s165_138_present_gen`, `s165_138_presentA_gen`, `s165_138_presentD`: copies with `ℱ^{+r}`.
* `S165_138A`, `S165_138B`, `S165_138C`, `S165_138D`.

**Not formalised.** Nothing of this row beyond the four classes of the Lean Theorem 138.

Verified (AI session, 26 December 2026), not reviewed by a person.
-/

namespace Modal.Random

open Finset Filter Topology

variable {n : ℕ}

variable {P : Fin 5 → Fin 5 × Fin 5} {ω : Fin 5 → Finset (Fin n)} {x : Fin n × Fin n → Bool}

theorem s165_138_map {P : Fin 5 → Fin 5 × Fin 5} {c : ℕ} (g h : Fin 5 → Fin 5)
    (hgh : ∀ i, g (h i) = i) (hhg : ∀ i, h (g i) = i)
    (hF : ∀ a b, ¬ s017codeFrame 5 c a b ↔
      ∃ e, a = some (h (P e).1) ∧ b = some (h (P e).2))
    {s : Fin 5 → ℕ} {b : ℕ} {ω : Fin 5 → Finset (Fin n)} (hω : ω ∈ s062Cfg n s)
    (hs : ∀ i, 1 ≤ s i) (hb : (s062U ω).card ≤ b) (hbn : b ≤ n)
    {x : Fin n × Fin n → Bool} (hG : s138Good P ω x) (hE : s138Ev b x) :
    ∃ f : Fin n → Option (Fin 5), Function.Surjective f ∧
      IsPMorphism (fun u v : Fin n => x (u, v) = true) (s017codeFrame 5 c) f ∧
      ∀ z, f z ≠ none → z ∈ s062U ω := by
  classical
  have hc := (s062_mem_cfg.1 hω).1
  have hd := (s062_mem_cfg.1 hω).2
  set X : Fin 5 → Finset (Fin n) := fun i => ω (g i) with hXdef
  have hginj : Function.Injective g := fun a b hab => by rw [← hhg a, hab, hhg]
  have hX : ∀ i j, i ≠ j → Disjoint (X i) (X j) := fun i j hij =>
    hd _ _ fun h' => hij (hginj h')
  have hne : ∀ i, (X i).Nonempty := fun i =>
    Finset.card_pos.1 (by simp only [X]; rw [hc]; exact hs _)
  obtain ⟨B, hUB, hB⟩ := Finset.exists_superset_card_eq hb (by simpa using hbn)
  have hBm : B ∈ powersetCard b (univ : Finset (Fin n)) := mem_powersetCard.2 ⟨subset_univ _, hB⟩
  have hout : ∀ v, v ∉ B → ∀ i, v ∉ X i := fun v hv i hi =>
    hv (hUB (s062_mem_U.2 ⟨_, hi⟩))
  have e : ∀ v i, s059toF X v = some i ↔ v ∈ X i := s059toF_eq_some hX
  have en : ∀ v, s059toF X v = none ↔ ∀ i, v ∉ X i := s059toF_eq_none hX
  have hA : ∃ v, ∀ i, v ∉ X i := by
    obtain ⟨u, -⟩ := hne 0
    obtain ⟨v, hv, -⟩ := hE B hBm u
    exact ⟨v, hout v hv⟩
  have hnone : ∀ a, s017codeFrame 5 c a none ∧ s017codeFrame 5 c none a := fun a => by
    constructor
    · by_contra hn
      obtain ⟨e', -, h'⟩ := (hF _ _).1 hn
      exact absurd h' (by simp)
    · by_contra hn
      obtain ⟨e', h', -⟩ := (hF _ _).1 hn
      exact absurd h' (by simp)
  have hW : ∀ z, s059toF X z ≠ none → z ∈ s062U ω := by
    intro z hz
    obtain ⟨i, -, hi⟩ := mem_biUnion.1 (s165_toF_noncentral X (mem_filter.2 ⟨mem_univ _, hz⟩))
    exact s062_mem_U.2 ⟨_, hi⟩
  refine (fun h => ⟨s059toF X, h.1, h.2, hW⟩) (s165_pm_toF _ x X hX hne hA ?_ ?_)
  · intro u v huv
    obtain ⟨e', hu, hv⟩ := (hF _ _).1 huv
    have hu' : u ∈ X (h (P e').1) := (e u _).1 hu
    have hv' : v ∈ X (h (P e').2) := (e v _).1 hv
    simp only [X, hgh] at hu' hv'
    exact s138_forb hG (s138_mem_forb.2 ⟨e', hu', hv'⟩)
  · intro u t ht
    rcases t with _ | i
    · obtain ⟨v, hv, hx⟩ := hE B hBm u
      exact ⟨v, (en v).2 (hout v hv), hx⟩
    · have hN : u ∉ s138N P ω (g i) := by
        intro hN
        obtain ⟨e', he', hue⟩ := s138_mem_N.1 hN
        have hu : s059toF X u = some (h (P e').1) := (e u _).2 (by simp only [X, hgh]; exact hue)
        rw [hu] at ht
        refine ((hF _ _).2 ⟨e', rfl, ?_⟩) ht
        rw [he', hhg]
      obtain ⟨v, hv, hx⟩ := s138_hit hG (g i) hN
      exact ⟨v, (e v i).2 hv, hx⟩

theorem s165_138_present_gen (P : Fin 5 → Fin 5 × Fin 5) (s : ℕ → Fin 5 → ℕ)
    (hs : ∀ n, s n = s138sA n ∨ s n = s138sB n ∨ s n = s138sC n) {c : ℕ} (g h : Fin 5 → Fin 5)
    (hgh : ∀ i, g (h i) = i) (hhg : ∀ i, h (g i) = i)
    (hF : ∀ a b, ¬ s017codeFrame 5 c a b ↔
      ∃ e, a = some (h (P e).1) ∧ b = some (h (P e).2))
    (hα : ∀ᶠ n : ℕ in atTop, ∀ ω ∈ s062Cfg n (s n),
      (s120Forb P ω).card = s138α (s138r n) (s138v n))
    (far : (n : ℕ) → (Fin 5 → Finset (Fin n)) → (Fin 5 → Finset (Fin n)) → Prop)
    [∀ n, DecidableRel (far n)] (Cl : ℝ) (hCl : 0 ≤ Cl)
    (hΛ : ∀ᶠ n : ℕ in atTop, ∀ ω ∈ s062Cfg n (s n), ∀ ω' ∈ s062Cfg n (s n), far n ω ω' →
      (2 : ℝ) ^ (s120Forb P ω ∩ s120Forb P ω').card ≤
        s123θ (79 / 80) n ^ (s062U ω ∩ s062U ω').card)
    (hclose : ∀ᶠ n : ℕ in atTop, ∀ ω ∈ s062Cfg n (s n),
      ∑ ω' ∈ (s062Cfg n (s n)).filter (fun ω' => ¬ far n ω ω'),
        pr (1 / 2) (fun x => s138Good P ω x ∧ s138Good P ω' x) ≤
          pr (1 / 2) (s138Good P ω) * Cl) (r : ℕ) :
    Modal.Present (1 / 2) (Modal.s081Plus (s017codeFrame 5 c) r) := by
  refine s123_present_half (m := 5) (R := 6) (Modal.s081Plus (s017codeFrame 5 c) r)
    (fun n => s138D P n (s n))
    (c := 79 / 80) (by norm_num) (by norm_num) (fun n x => s138Ev (5 * s121M n) x ∧ s165Ev r n x)
    (fun n => s138α (s138r n) (s138v n)) s138ι (fun _ => Cl) far (K := 5) (by norm_num)
    (Eventually.of_forall fun n => s138_valid P n _) hα
    (s138_ι_tendsto.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))) s138_ι_tendsto
    (s138_pi P s hs hα) ?_ ?_ hΛ (Eventually.of_forall fun _ => hCl) hclose ?_ ?_ ?_
    (s165_notEv_and s138_ev_tendsto r)
  · filter_upwards [s138_sizes] with n hz
    obtain ⟨hL, -, -, hr2, hr1L, -, -, -, -, -, hv2, -⟩ := hz
    change ((∑ a, s n a : ℕ) : ℝ) ≤ 5 * s059L n
    rw [s138_sum (hs n) (by omega)]
    push_cast
    linarith
  · filter_upwards [s138_eps, s138_sizes] with n hε hz r'
    obtain ⟨e0, e1, e2, e3⟩ := hε
    obtain ⟨hL, hn, -⟩ := hz
    refine (s138_eps_vec (hs n) e0 e1 e2 e3 r').trans ?_
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    exact div_le_div_of_nonneg_right (by linarith) hn0.le
  · filter_upwards [s138_Elow P s hs] with n h
    exact (Real.exp_pos _).trans_le h
  · exact tendsto_const_nhds.div_atTop (s138_tendsto P s hs)
  · filter_upwards [s138_sizes, s165_L_pow_le 1 5 (c := s165κ r / 2) (by
        have := s165κ_pos r; linarith),
      s165_L_pow_le 0 5 (c := s165κ r / 2) (by have := s165κ_pos r; linarith)]
      with n hz hL1 hL0 x ω hω hG hE
    obtain ⟨hL, hn, hnL, hr2, -, -, -, -, hv1, -, -, j1, j2, -, -, -, hsum⟩ := hz
    have hω' : ω ∈ s062Cfg n (s n) := hω
    have hU : (s062U ω).card ≤ 5 * s121M n := by
      rw [s062_card_U hω', s138_sum (hs n) (by omega)]; exact hsum
    have hbn : 5 * s121M n ≤ n := by
      have hL3 : s059L n ≤ s059L n ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
      have : ((5 * s121M n : ℕ) : ℝ) ≤ n := by push_cast; nlinarith
      exact_mod_cast this
    obtain ⟨f, hsf, hpf, hW⟩ :=
      s165_138_map g h hgh hhg hF hω' (s138_s1 (hs n) hr2 hv1) hU hbn hG hE.1
    refine s165_plus_det (s017codeFrame_central 5 c) hE.2 f hsf hpf _ hW ?_
    have hU' : ((s062U ω).card : ℝ) ≤ 5 * s121M n := by exact_mod_cast hU
    simp only [pow_one, pow_zero] at hL1 hL0
    linarith

theorem s165_138_presentA_gen (j : Fin 3) (s : ℕ → Fin 5 → ℕ)
    (hs : ∀ n, s n = s138sA n ∨ s n = s138sB n ∨ s n = s138sC n) (c : ℕ)
    (hF : ∀ a b, ¬ s017codeFrame 5 c a b ↔
      ∃ e, a = some (s138hA (s138PA j e).1) ∧ b = some (s138hA (s138PA j e).2))
    (hα : ∀ᶠ n : ℕ in atTop, ∀ ω ∈ s062Cfg n (s n),
      (s120Forb (s138PA j) ω).card = s138α (s138r n) (s138v n)) (r : ℕ) :
    Modal.Present (1 / 2) (Modal.s081Plus (s017codeFrame 5 c) r) := by
  refine s165_138_present_gen (s138PA j) s hs s138gA s138hA (by decide) (by decide) hF hα
    (fun n => s138farA (s121M n)) 2 (by norm_num) ?_ ?_ r
  · filter_upwards [s138_sizes] with n hz
    obtain ⟨hL, -, -, hr2, -, -, -, -, -, -, -, j1, j2, hrM, hvM, -, hsum⟩ := hz
    intro ω hω ω' hω' hfar
    exact s138_Lam_gen (s138PA j) (s138_sM (hs n) hrM hvM)
      (by rw [s138_sum (hs n) (by omega)]; exact hsum) j2.le hω hω'
      (fun hd hd' hM hM' => s137_lemma137a hd hd' (by fin_cases j <;> decide) hM hM' hfar)
  · filter_upwards [s138_sizes, s138_pi (s138PA j) s hs hα, hα, s138_e0c s hs, s138_WA,
      s138_nu s hs, s138_ι_tendsto.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
      with n hz hπ hαn he0c hW hnu hι
    obtain ⟨hL, hn, hnL, hr2, -, -, -, -, -, -, -, j1, j2, hrM, hvM, -, hsum⟩ := hz
    intro ω hω
    have hU : (s062U ω).card ≤ 5 * s121M n := by
      rw [s062_card_U hω]; exact hnu.2
    have h := s138_closeA j (M := s121M n) (by omega) (s138_sM (hs n) hrM hvM) hω (hαn ω hω)
      (hπ ω hω) hnu.1 (by nlinarith) (hW _ hU)
    exact le_of_le_of_eq h (mul_comm _ _)

theorem s165_138_presentD (c : ℕ) (r : ℕ)
    (hF : ∀ a b, ¬ s017codeFrame 5 c a b ↔
      ∃ e, a = some (s138hD (s137Pb e).1) ∧ b = some (s138hD (s137Pb e).2)) :
    Modal.Present (1 / 2) (Modal.s081Plus (s017codeFrame 5 c) r) := by
  refine s165_138_present_gen s137Pb (fun n => s138sA n) (fun n => Or.inl rfl) s138gD s138hD
    (by decide) (by decide) hF ?_ (fun n => s138farD (s121M n)) 6 (by norm_num) ?_ s138_closeD r
  · filter_upwards [s138_sizes] with n hz ω hω
    obtain ⟨-, -, -, hr2, -⟩ := hz
    exact s138_alpha_D (by omega) hω
  · filter_upwards [s138_sizes] with n hz
    obtain ⟨hL, -, -, hr2, -, -, -, -, -, -, -, j1, j2, hrM, hvM, -, hsum⟩ := hz
    intro ω hω ω' hω' hfar
    have hs : s138sA n = s138sA n ∨ s138sA n = s138sB n ∨ s138sA n = s138sC n := Or.inl rfl
    exact s138_Lam_gen s137Pb (s138_sM hs hrM hvM)
      (by rw [s138_sum hs (by omega)]; exact hsum) j2.le hω hω'
      (fun hd hd' hM hM' => s137_lemma137b hd hd' hM hM' hfar.1 hfar.2.1 hfar.2.2)

/-- **Corollary 165, row 138, case A**: class 20839903 with `r` further complete
points is present at `p = 1/2`. -/
theorem S165_138A (r : ℕ) :
    Modal.Present (1 / 2) (Modal.s081Plus (s017codeFrame 5 20839903) r) := by
  refine s165_138_presentA_gen 2 (fun n => s138sA n) (fun n => Or.inl rfl) 20839903 (by decide) ?_ r
  filter_upwards [s138_sizes] with n hz ω hω
  obtain ⟨-, -, -, hr2, -⟩ := hz
  exact s138_alpha_A (by omega) hω

/-- **Corollary 165, row 138, case B**: class 20840159 with `r` further complete
points is present at `p = 1/2`. -/
theorem S165_138B (r : ℕ) :
    Modal.Present (1 / 2) (Modal.s081Plus (s017codeFrame 5 20840159) r) := by
  refine s165_138_presentA_gen 1 (fun n => s138sB n) (fun n => Or.inr (Or.inl rfl)) 20840159
    (by decide) ?_ r
  filter_upwards [s138_sizes] with n hz ω hω
  obtain ⟨-, -, -, hr2, -⟩ := hz
  exact s138_alpha_B (by omega) hω

/-- **Corollary 165, row 138, case C**: class 20840287 with `r` further complete
points is present at `p = 1/2`. -/
theorem S165_138C (r : ℕ) :
    Modal.Present (1 / 2) (Modal.s081Plus (s017codeFrame 5 20840287) r) := by
  refine s165_138_presentA_gen 0 (fun n => s138sC n) (fun n => Or.inr (Or.inr rfl)) 20840287
    (by decide) ?_ r
  filter_upwards [s138_sizes] with n hz ω hω
  obtain ⟨-, -, -, hr2, -⟩ := hz
  exact s138_alpha_C (by omega) hω

/-- **Corollary 165, row 138, case D**: class 20905943 with `r` further complete
points is present at `p = 1/2`. -/
theorem S165_138D (r : ℕ) :
    Modal.Present (1 / 2) (Modal.s081Plus (s017codeFrame 5 20905943) r) :=
  s165_138_presentD 20905943 r (by decide)


end Modal.Random
