import Maths.Statements.S053Full

/-!
# `Ψ` and `Ψ⁻` of Theorem 52 (book 6.12) as in the book, and Theorem 52(a) in the book's form

Source: the monograph, chapter 6, before `thm:type-E` (`st:52`):
`Λ_n = {n q^i / L : i ∈ ℤ}`, `Φ₁(γ) = 2 + 2 ln γ - γ`, `Φ₂(β) = 1 + ln β - 2β`,
`G(β) = Φ₂(β)` for `β ≤ 1` and `-β` for `β ≥ 1`,
`Ψ(n) = max_{γ ∈ Λ_n} Φ₁(γ) + max_{β ∈ Λ_n} G(β)`,
`Ψ⁻(n) = max_{γ ∈ Λ_n} Φ₁(γ) + max_{β ∈ Λ_n, β ≤ 1} Φ₂(β)`.

## Verified (no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`)

* Definitions as in the book, with `sSup` of the images (`s052Lat`, `s052G`, `s052Psi`,
  `s052PsiM`); for every `n ≥ 1` with `L > 0` the three maxima are attained
  (`s052_isGreatest_Φ1`, `s052_isGreatest_Φ2`, `s052_isGreatest_G`), so `sSup` is the book's
  `max`; `s052_psiM_le_psi`: `Ψ⁻ ≤ Ψ`.
* **The equivalence** (`s052_psiSet_iff`): for every `n` with `L ≥ 1` and `n > 2L/q`,
  `n ∈ s052bPsiSet p δ ↔ δ ≤ Ψ⁻(n)` (the set used by the Lean Theorem 52(a), with natural
  exponents, is exactly the book's set for large `n`).
* **Theorem 52(a) in the book's form** (`S052a_book`, `S052a_book_seq`): for every `0 < p < 1`,
  every `r` and every `δ > 0`, along every increasing sequence of sizes with `Ψ⁻(n_i) ≥ δ` the
  probability of a partition for the frame of type E tends to `1`.
* `S053_psi`: for `0.2514977 ≤ q < 1/2`, `Ψ⁻(n) ≥ 3 · 10⁻⁷` for all large `n` (the content of
  Corollary 53, in the book's terms).

## Not formalised

* **Theorem 52(b) in the book's form** (`Ψ(n_i) ≤ -δ ⇒ π_{n_i} → 0`, and
  `E Y_n ≤ exp (L Ψ(n) + O(log² L))` for all `n`). The Lean proof of 52(b)
  (`Modal.S054.S052b_window`) covers only the sizes with a lattice point in a window
  `[c₁, c₂] ⊂ [1/2, 1)` with `c₁/q ≥ 2` and two further explicit exponent conditions; the book's
  form needs the first-moment analysis (Steps 0–5 of the book's proof) for every position, also
  where `Λ_n` has no point in `[1/2, 1)` (for example `q = 0.03` with `0.4 ∈ Λ_n`, where
  `Ψ ≈ -0.95`). That analysis is not done here.

By an AI session (26 December 2026), not reviewed by a person.
-/

namespace Modal.S052P

open Modal.Random Modal.S045 Modal.S052 Modal.S054 Modal.S052B Modal.S053R Modal.S053F Finset
  Filter Topology

/-! ## A lattice of ratio `q` -/

/-- The lattice `{x q^i : i ∈ ℤ}`. -/
noncomputable def s052L (x q : ℝ) : Set ℝ := Set.range fun i : ℤ => x * q ^ i

/-- A lattice point in `(q a, a]`. -/
lemma s052L_point {x q a : ℝ} (hx : 0 < x) (hq0 : 0 < q) (hq1 : q < 1) (ha : 0 < a) :
    ∃ i : ℤ, q * a < x * q ^ i ∧ x * q ^ i ≤ a := by
  have hy : 1 < q⁻¹ := (one_lt_inv₀ hq0).2 hq1
  obtain ⟨m, hm1, hm2⟩ := exists_mem_Ico_zpow (div_pos ha hx) hy
  have e1 : q⁻¹ ^ m = q ^ (-m) := inv_zpow' q m
  have e2 : q⁻¹ ^ (m + 1) = q ^ (-m) / q := by
    rw [inv_zpow', neg_add, zpow_add₀ hq0.ne', zpow_neg_one, div_eq_mul_inv]
  rw [e1, le_div_iff₀ hx] at hm1
  rw [e2, div_lt_iff₀ hx] at hm2
  refine ⟨-m, ?_, by linarith⟩
  have h3 : q * a < q * (q ^ (-m) / q * x) := mul_lt_mul_of_pos_left hm2 hq0
  have e3 : q * (q ^ (-m) / q * x) = x * q ^ (-m) := by field_simp
  linarith

/-- In a lattice of ratio `q < 1`, a point above `γ₀` is at least `γ₀ / q`. -/
lemma s052L_gap {x q γ γ0 : ℝ} (hx : 0 < x) (hq0 : 0 < q) (hq1 : q < 1) (hγ : γ ∈ s052L x q)
    (hγ0 : γ0 ∈ s052L x q) (h : γ0 < γ) : γ0 / q ≤ γ := by
  obtain ⟨i, rfl⟩ := hγ
  obtain ⟨i0, rfl⟩ := hγ0
  have h1 : q ^ i0 < q ^ i := lt_of_mul_lt_mul_left h hx.le
  have h2 : i < i0 := (zpow_lt_zpow_iff_right_of_lt_one₀ hq0 hq1).1 h1
  have h3 : q ^ (i0 - 1) ≤ q ^ i :=
    (zpow_le_zpow_iff_right_of_lt_one₀ hq0 hq1).2 (by omega)
  rw [zpow_sub_one₀ hq0.ne'] at h3
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (by rwa [div_eq_mul_inv]) hx.le

lemma s052L_div {x q γ : ℝ} (hq0 : 0 < q) (hγ : γ ∈ s052L x q) : γ / q ∈ s052L x q := by
  obtain ⟨i, rfl⟩ := hγ
  refine ⟨i - 1, ?_⟩
  show x * q ^ (i - 1) = x * q ^ i / q
  rw [zpow_sub_one₀ hq0.ne']; field_simp

lemma s052L_pos {x q γ : ℝ} (hx : 0 < x) (hq0 : 0 < q) (hγ : γ ∈ s052L x q) : 0 < γ := by
  obtain ⟨i, rfl⟩ := hγ; positivity

/-! ## The shapes of `Φ₁`, `Φ₂`, `G` -/

lemma s052_Φ2_mono {β β' : ℝ} (h0 : 0 < β) (h : β ≤ β') (h2 : β' ≤ 1 / 2) :
    s054Φ2 β ≤ s054Φ2 β' := by
  have := s054Φ2e_mono (ε := 0) h0 h (by linarith)
  rwa [s054Φ2e_zero, s054Φ2e_zero] at this

lemma s052_Φ2_anti {β β' : ℝ} (h2 : 1 / 2 ≤ β) (h : β ≤ β') : s054Φ2 β' ≤ s054Φ2 β := by
  unfold s054Φ2
  have hb : 0 < β := by linarith
  have h1 : Real.log β' - Real.log β ≤ β' / β - 1 := by
    rw [← Real.log_div (by linarith) hb.ne']
    exact Real.log_le_sub_one_of_pos (div_pos (by linarith) hb)
  have h3 : β' / β - 1 ≤ 2 * (β' - β) := by
    rw [div_sub_one hb.ne', div_le_iff₀ hb]; nlinarith
  linarith

/-- The book's `G`: `Φ₂(β)` for `β ≤ 1`, `-β` for `β ≥ 1`. -/
noncomputable def s052G (β : ℝ) : ℝ := if β ≤ 1 then s054Φ2 β else -β

lemma s052G_mono {β β' : ℝ} (h0 : 0 < β) (h : β ≤ β') (h2 : β' ≤ 1 / 2) :
    s052G β ≤ s052G β' := by
  unfold s052G
  rw [if_pos (by linarith), if_pos (by linarith)]
  exact s052_Φ2_mono h0 h h2

lemma s052G_anti {β β' : ℝ} (h2 : 1 / 2 ≤ β) (h : β ≤ β') : s052G β' ≤ s052G β := by
  unfold s052G
  by_cases h1 : β' ≤ 1
  · rw [if_pos h1, if_pos (h.trans h1)]; exact s052_Φ2_anti h2 h
  · rw [if_neg h1]
    by_cases hb : β ≤ 1
    · rw [if_pos hb]
      have := s052_Φ2_anti h2 hb
      have e : s054Φ2 1 = -1 := by unfold s054Φ2; simp; norm_num
      linarith
    · rw [if_neg hb]; linarith

/-! ## The maxima are attained -/

/-- The largest value of `Φ₁` on a lattice. -/
lemma s052_isGreatest_Φ1 {x q : ℝ} (hx : 0 < x) (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ γ0, γ0 ∈ s052L x q ∧ 2 * q < γ0 ∧ γ0 ≤ 2 ∧
      IsGreatest (s054Φ1 '' s052L x q) (max (s054Φ1 γ0) (s054Φ1 (γ0 / q))) := by
  obtain ⟨i, h1, h2⟩ := s052L_point (a := 2) hx hq0 hq1 two_pos
  refine ⟨x * q ^ i, ⟨i, rfl⟩, by linarith, h2, ?_, ?_⟩
  · rcases le_total (s054Φ1 (x * q ^ i)) (s054Φ1 (x * q ^ i / q)) with h | h
    · rw [max_eq_right h]; exact ⟨_, s052L_div hq0 ⟨i, rfl⟩, rfl⟩
    · rw [max_eq_left h]; exact ⟨_, ⟨i, rfl⟩, rfl⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    have hγ0 := s052L_pos hx hq0 hγ
    rcases le_or_gt γ (x * q ^ i) with h | h
    · exact (s054Φ1_mono hγ0 h h2).trans (le_max_left _ _)
    · have h3 := s052L_gap hx hq0 hq1 hγ ⟨i, rfl⟩ h
      have h4 : 2 ≤ x * q ^ i / q := by rw [le_div_iff₀ hq0]; linarith
      exact (s054Φ1_anti h4 h3).trans (le_max_right _ _)

/-- The largest value of `G` on a lattice. -/
lemma s052_isGreatest_G {x q : ℝ} (hx : 0 < x) (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ β0, β0 ∈ s052L x q ∧ q / 2 < β0 ∧ β0 ≤ 1 / 2 ∧
      IsGreatest (s052G '' s052L x q) (max (s052G β0) (s052G (β0 / q))) := by
  obtain ⟨i, h1, h2⟩ := s052L_point (a := 1 / 2) hx hq0 hq1 (by norm_num)
  refine ⟨x * q ^ i, ⟨i, rfl⟩, by linarith, h2, ?_, ?_⟩
  · rcases le_total (s052G (x * q ^ i)) (s052G (x * q ^ i / q)) with h | h
    · rw [max_eq_right h]; exact ⟨_, s052L_div hq0 ⟨i, rfl⟩, rfl⟩
    · rw [max_eq_left h]; exact ⟨_, ⟨i, rfl⟩, rfl⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    have hγ0 := s052L_pos hx hq0 hγ
    rcases le_or_gt γ (x * q ^ i) with h | h
    · exact (s052G_mono hγ0 h h2).trans (le_max_left _ _)
    · have h3 := s052L_gap hx hq0 hq1 hγ ⟨i, rfl⟩ h
      have h4 : 1 / 2 ≤ x * q ^ i / q := by rw [le_div_iff₀ hq0]; linarith
      exact (s052G_anti h4 h3).trans (le_max_right _ _)

/-- The largest value of `Φ₂` on the lattice points `≤ 1`: attained at `β₀ ∈ (q/2, 1/2]` or, if
`β₀ / q ≤ 1`, possibly at `β₀ / q`. -/
lemma s052_isGreatest_Φ2 {x q : ℝ} (hx : 0 < x) (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ β0, β0 ∈ s052L x q ∧ q / 2 < β0 ∧ β0 ≤ 1 / 2 ∧ ∃ M,
      IsGreatest (s054Φ2 '' (s052L x q ∩ Set.Iic 1)) M ∧
      (M = s054Φ2 β0 ∨ (β0 / q ≤ 1 ∧ M = s054Φ2 (β0 / q))) := by
  obtain ⟨i, h1, h2⟩ := s052L_point (a := 1 / 2) hx hq0 hq1 (by norm_num)
  set β0 := x * q ^ i with hβ0
  have hb0 : β0 ∈ s052L x q := ⟨i, rfl⟩
  have hβpos : 0 < β0 := s052L_pos hx hq0 hb0
  have hhalf : 1 / 2 ≤ β0 / q := by rw [le_div_iff₀ hq0]; linarith
  refine ⟨β0, hb0, by linarith, h2, ?_⟩
  -- every admissible point is below one of the two candidates
  have key : ∀ γ ∈ s052L x q ∩ Set.Iic 1,
      s054Φ2 γ ≤ s054Φ2 β0 ∨ (β0 / q ≤ 1 ∧ s054Φ2 γ ≤ s054Φ2 (β0 / q)) := by
    rintro γ ⟨hγ, hγ1⟩
    have hγ0 := s052L_pos hx hq0 hγ
    rcases le_or_gt γ β0 with h | h
    · exact Or.inl (s052_Φ2_mono hγ0 h h2)
    · have h3 := s052L_gap hx hq0 hq1 hγ hb0 h
      exact Or.inr ⟨h3.trans hγ1, s052_Φ2_anti hhalf h3⟩
  by_cases hc : β0 / q ≤ 1 ∧ s054Φ2 β0 ≤ s054Φ2 (β0 / q)
  · refine ⟨s054Φ2 (β0 / q), ⟨⟨_, ⟨s052L_div hq0 hb0, hc.1⟩, rfl⟩, ?_⟩, Or.inr ⟨hc.1, rfl⟩⟩
    rintro _ ⟨γ, hγ, rfl⟩
    rcases key γ hγ with h | h
    · exact h.trans hc.2
    · exact h.2
  · refine ⟨s054Φ2 β0, ⟨⟨_, ⟨hb0, show β0 ≤ 1 by linarith⟩, rfl⟩, ?_⟩, Or.inl rfl⟩
    rintro _ ⟨γ, hγ, rfl⟩
    rcases key γ hγ with h | h
    · exact h
    · by_contra hcon
      push Not at hcon
      exact hc ⟨h.1, by linarith [h.2]⟩

/-! ## `Ψ` and `Ψ⁻` -/

/-- The lattice `Λ_n = {n q^i / L : i ∈ ℤ}`, `q = 1 - p`, `L = log_{1/q} n`. -/
noncomputable def s052Lat (p : ℝ) (n : ℕ) : Set ℝ := s052L ((n : ℝ) / coverL p n) (1 - p)

/-- `Ψ(n) = max_{γ ∈ Λ_n} Φ₁(γ) + max_{β ∈ Λ_n} G(β)`. -/
noncomputable def s052Psi (p : ℝ) (n : ℕ) : ℝ :=
  sSup (s054Φ1 '' s052Lat p n) + sSup (s052G '' s052Lat p n)

/-- `Ψ⁻(n) = max_{γ ∈ Λ_n} Φ₁(γ) + max_{β ∈ Λ_n, β ≤ 1} Φ₂(β)`. -/
noncomputable def s052PsiM (p : ℝ) (n : ℕ) : ℝ :=
  sSup (s054Φ1 '' s052Lat p n) + sSup (s054Φ2 '' (s052Lat p n ∩ Set.Iic 1))

lemma s052_lat_nat {p : ℝ} {n : ℕ} (k : ℕ) :
    (n : ℝ) * (1 - p) ^ k / coverL p n ∈ s052Lat p n :=
  ⟨k, by show (n : ℝ) / coverL p n * (1 - p) ^ (k : ℤ) = _; rw [zpow_natCast]; ring⟩

/-- `Ψ⁻ ≤ Ψ` (for `n ≥ 1` with `L > 0`). -/
lemma s052_psiM_le_psi {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {n : ℕ} (hn : 0 < n)
    (hL : 0 < coverL p n) : s052PsiM p n ≤ s052Psi p n := by
  have hx : 0 < (n : ℝ) / coverL p n := div_pos (by exact_mod_cast hn) hL
  obtain ⟨_, -, -, -, hG⟩ := s052_isGreatest_G hx (by linarith : 0 < 1 - p) (by linarith)
  obtain ⟨_, -, -, -, M, hM, -⟩ := s052_isGreatest_Φ2 hx (by linarith : 0 < 1 - p)
    (by linarith)
  unfold s052PsiM s052Psi s052Lat
  rw [hM.csSup_eq]
  have : M ≤ sSup (s052G '' s052L ((n : ℝ) / coverL p n) (1 - p)) := by
    obtain ⟨γ, ⟨hγ, hγ1⟩, rfl⟩ := hM.1
    have e : s052G γ = s054Φ2 γ := by unfold s052G; rw [if_pos (Set.mem_Iic.1 hγ1)]
    rw [← e]
    exact le_csSup hG.bddAbove ⟨γ, hγ, rfl⟩
  linarith

/-- **The equivalence.** For `L ≥ 1` and `n > 2L/q`: `n ∈ s052bPsiSet p δ ↔ δ ≤ Ψ⁻(n)`. -/
theorem s052_psiSet_iff {p δ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {n : ℕ}
    (hL : 1 ≤ coverL p n) (hn : 2 * coverL p n / (1 - p) < n) :
    n ∈ s052bPsiSet p δ ↔ δ ≤ s052PsiM p n := by
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  set q := 1 - p with hq
  set L := coverL p n with hLdef
  have hL0 : 0 < L := by linarith
  have hnpos : (0 : ℝ) < n := lt_trans (by positivity) hn
  have hx : 0 < (n : ℝ) / L := div_pos hnpos hL0
  obtain ⟨γ0, hγ0, hγ1, hγ2, hG1⟩ := s052_isGreatest_Φ1 hx hq0 hq1
  obtain ⟨β0, hβ0, hβ1, hβ2, M, hM, hMc⟩ := s052_isGreatest_Φ2 hx hq0 hq1
  have hsup1 : sSup (s054Φ1 '' s052L ((n : ℝ) / L) q) = max (s054Φ1 γ0) (s054Φ1 (γ0 / q)) :=
    hG1.csSup_eq
  have hsup2 : sSup (s054Φ2 '' (s052L ((n : ℝ) / L) q ∩ Set.Iic 1)) = M := hM.csSup_eq
  unfold s052PsiM s052Lat
  rw [← hq, ← hLdef, hsup1, hsup2]
  -- lattice points `≤ 1/(2q) · ...` below `n/L` have natural exponents
  have hnat : ∀ γ ∈ s052L ((n : ℝ) / L) q, γ < n / L →
      ∃ k : ℕ, γ = (n : ℝ) * q ^ k / L := by
    rintro γ ⟨i, rfl⟩ h
    have h1 : q ^ i < 1 := by
      have := lt_of_mul_lt_mul_left (by simpa using h : (n : ℝ) / L * q ^ i < n / L * 1) hx.le
      exact this
    have h2 : 0 < i := by
      have := (zpow_lt_zpow_iff_right_of_lt_one₀ hq0 hq1 (m := i) (n := 0)).1
        (by simpa using h1)
      exact this
    refine ⟨i.toNat, ?_⟩
    rw [← zpow_natCast, Int.toNat_of_nonneg h2.le]; ring
  have hbig : 2 / q < (n : ℝ) / L := by
    rw [div_lt_div_iff₀ hq0 hL0]; rw [div_lt_iff₀ hq0] at hn; linarith
  constructor
  · rintro ⟨k, c, hc, hδ⟩
    have h1 : s054Φ1 ((n : ℝ) * q ^ k / L) ≤ max (s054Φ1 γ0) (s054Φ1 (γ0 / q)) :=
      hG1.2 ⟨_, s052_lat_nat k, rfl⟩
    have h2 : s054Φ2 ((n : ℝ) * q ^ c / L) ≤ M :=
      hM.2 ⟨_, ⟨s052_lat_nat c, by rw [Set.mem_Iic, div_le_one hL0]; exact hc⟩, rfl⟩
    linarith
  · intro hδ
    -- the maximiser of `Φ₁`
    obtain ⟨γm, hγm, hγmeq⟩ : ∃ γm ∈ s052L ((n : ℝ) / L) q,
        s054Φ1 γm = max (s054Φ1 γ0) (s054Φ1 (γ0 / q)) ∧ γm ≤ 2 / q := by
      rcases le_total (s054Φ1 γ0) (s054Φ1 (γ0 / q)) with h | h
      · refine ⟨γ0 / q, s052L_div hq0 hγ0, (max_eq_right h).symm, ?_⟩
        exact div_le_div_of_nonneg_right hγ2 hq0.le
      · refine ⟨γ0, hγ0, (max_eq_left h).symm, ?_⟩
        rw [le_div_iff₀ hq0]; nlinarith
    obtain ⟨k, hk⟩ := hnat γm hγm (by linarith [hγmeq.2])
    -- the maximiser of `Φ₂`
    obtain ⟨βm, hβm, hβm1, hβmeq⟩ : ∃ βm ∈ s052L ((n : ℝ) / L) q, βm ≤ 1 ∧ s054Φ2 βm = M := by
      rcases hMc with h | ⟨h1, h2⟩
      · exact ⟨β0, hβ0, by linarith, h.symm⟩
      · exact ⟨β0 / q, s052L_div hq0 hβ0, h1, h2.symm⟩
    obtain ⟨c, hc⟩ := hnat βm hβm (by
      have : (1 : ℝ) < 2 / q := by rw [lt_div_iff₀ hq0]; linarith
      linarith)
    refine ⟨k, c, ?_, ?_⟩
    · rw [hc, div_le_one hL0] at hβm1; exact hβm1
    · rw [← hk, ← hc, hγmeq.1, hβmeq]; exact hδ

/-- For all large `n` the equivalence holds. -/
lemma s052_ev_iff {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (δ : ℝ) :
    ∀ᶠ n : ℕ in atTop, (n ∈ s052bPsiSet p δ ↔ δ ≤ s052PsiM p n) := by
  have hq0 : 0 < 1 - p := by linarith
  have hZ1 : 1 < (1 - p)⁻¹ := (one_lt_inv₀ hq0).2 (by linarith)
  have hZ0 : 0 < (1 - p)⁻¹ := inv_pos.2 hq0
  filter_upwards [(tendsto_coverL hp0 hp1).eventually (s052b_ev_real hZ1 (1 / (1 - p)))]
    with n hn
  obtain ⟨h16, h8, -⟩ := hn
  have hnpos : 0 < n := pos_of_coverL (by linarith)
  have hnL : (n : ℝ) = (1 - p)⁻¹ ^ coverL p n := by
    rw [coverL, one_div, Real.rpow_logb hZ0 hZ1.ne' (by exact_mod_cast hnpos)]
  rw [← hnL] at h8
  refine s052_psiSet_iff hp0 hp1 (by linarith) ?_
  have hL0 : 0 < coverL p n := by linarith
  have e : 2 * coverL p n / (1 - p) < 8 * (1 / (1 - p)) * coverL p n := by
    rw [div_lt_iff₀ hq0]
    have : 8 * (1 / (1 - p)) * coverL p n * (1 - p) = 8 * coverL p n := by field_simp
    rw [this]; linarith
  linarith

/-- **Theorem 52(a) in the book's form**: for every `0 < p < 1`, every frame of type E and every
`δ > 0`, the probability of a partition tends to `1` along the sizes with `Ψ⁻(n) ≥ δ`. -/
theorem S052a_book {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (r : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (s071pi p (typeE r)) (atTop ⊓ 𝓟 {n : ℕ | δ ≤ s052PsiM p n}) (𝓝 1) := by
  refine (S052a hp0 hp1 r hδ).mono_left (le_inf inf_le_left ?_)
  rw [le_principal_iff]
  obtain ⟨N, hN⟩ := eventually_atTop.1 (s052_ev_iff hp0 hp1 δ)
  refine mem_of_superset (inter_mem_inf (Ici_mem_atTop N) (mem_principal_self _)) ?_
  rintro n ⟨hn1, hn2⟩
  exact (hN n hn1).2 hn2

/-- **Theorem 52(a)**, the book's statement: if `(n_i)` is increasing and `Ψ⁻(n_i) ≥ δ > 0` for
all `i`, then `Pr(G_{n_i} ↠ ℱ) → 1`. -/
theorem S052a_book_seq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (r : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (ns : ℕ → ℕ) (hns : StrictMono ns) (h : ∀ i, δ ≤ s052PsiM p (ns i)) :
    Tendsto (fun i => s071pi p (typeE r) (ns i)) atTop (𝓝 1) :=
  (S052a_book hp0 hp1 r hδ).comp
    (tendsto_inf.2 ⟨hns.tendsto_atTop, tendsto_principal.2 (Eventually.of_forall h)⟩)

/-- **Corollary 53 in the book's terms**: for `0.2514977 ≤ q < 1/2`, `Ψ⁻(n) ≥ 3 · 10⁻⁷` for all
large `n`. -/
theorem S053_psi {p : ℝ} (hp : 1 / 2 < p) (hp' : p ≤ 1 - 0.2514977) :
    ∀ᶠ n : ℕ in atTop, s053δ ≤ s052PsiM p n := by
  filter_upwards [s053_psi_ev hp hp', s052_ev_iff (by linarith) (by linarith) s053δ] with n h1 h2
  exact h2.1 h1

end Modal.S052P
