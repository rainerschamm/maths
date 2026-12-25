import Maths.Statements.S200Simple
import Maths.Statements.S197

/-!
# S200, the count with abstract parameters (monograph Theorem 10.49)

With the notation of `Maths/Statements/S199cOmega.lean` to `S200Simple.lean`; `t` is the point
`s`, `z = u_1` the point `0`.

* `s200_γ_le`: `γ(a_t) ≤ 1` if no second-layer pattern is `a_t` (the book: "choose the vectors
  `c_j` different from `a_t`").
* `s200_pr_ΩT_ge`: `pr(Ω ∧ T) ≥ 2^{-k} pr(Ω)`.
* `s200_pr_simple`: `pr(Ω ∧ T ∧ simple) ≥ (1 - δ - s k 2^{-m₀} - (1/10 + 2^{-κ₀}) - 1/31) pr(Ω ∧ T)`
  with `δ = 2^h 2^{m₀+1} e^{-(k-s)/(4·4^h)} + 2^{κ₀+1} e^{-(k-s)/32}`.
* `s200_add`: `s198Frame` of `e` with the arrow `(0, t)` set is `s197Add (s198Frame e) z t`.
* `s200_rigid`: for a simple frame with (F0), (E2) and (T), adding the arrow `z → t` gives a
  frame that is rigid, not simple, and an axiom frame for every `0 < p < 1` (Theorem 197(a),
  `S197a_rigid`, `S197a_axiom`: (T) is hypothesis (N), and the point `1` is a third point).
* `s200R k`: the number of labelled frames with `k` non-central points that are rigid, not
  simple, and axiom frames for every `0 < p < 1`.
* `s200_count`: `s200R k ≥ (1 - δ - s k 2^{-m₀} - (1/10 + 2^{-κ₀}) - 1/31)
  2^{k²} 2^{-k} 2^{-k} 2^{-(s-1)} τ^{k-s}`, as different simple frames give different frames
  (the arrow `z → t` is absent in them by (F0)).

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Modal.Random Modal.S225 Real

variable {k s h : ℕ} {cvB : ℕ → Fin h → Bool}

/-- `γ(a_t) ≤ 1`. -/
lemma s200_γ_le (hh : 2 ≤ h) (hcvt : ∀ i ∈ Ico (h + 1) s, cvB i ≠ s200a h) :
    s199cγ s h cvB (s200a h) ≤ 1 := by
  classical
  unfold s199cγ
  refine (card_le_card (t := {1}) fun i hi => ?_).trans (card_singleton 1).le
  obtain ⟨hi1, hin⟩ := mem_filter.1 hi
  have hi1' := mem_Ico.1 hi1
  rw [mem_singleton]
  unfold s199cIn at hin
  split_ifs at hin with hih
  · by_contra hne
    have := hin ⟨1, by omega⟩ (by simp only; omega)
    simp [s200a] at this
  · exact absurd hin.symm (hcvt i (mem_Ico.2 ⟨by omega, hi1'.2⟩))

/-- **`pr(Ω ∧ T) ≥ 2^{-k} pr(Ω)`.** -/
lemma s200_pr_ΩT_ge (hk : h ≤ k) (hs : s ≤ k) (hhs : h < s) (hh : 2 ≤ h) (hsk : s < k)
    (hcvt : ∀ i ∈ Ico (h + 1) s, cvB i ≠ s200a h) :
    (1 / 2 : ℝ) ^ k * pr (1 / 2) (s199cΩ s cvB hk) ≤
      pr (1 / 2) (fun e => s199cΩ s cvB hk e ∧ s200T s hk hsk e) := by
  have h1 := s200_pr_ΩT (cvB := cvB) hk hs hhs hsk (fun _ => True) (fun _ _ _ => Iff.rfl)
  have h5 : pr (1 / 2) (fun e => s199cΩ s cvB hk e ∧ True) = pr (1 / 2) (s199cΩ s cvB hk) :=
    pr_congr fun e => by simp
  have h6 : pr (1 / 2) (fun e => s199cΩ s cvB hk e ∧ s200T s hk hsk e ∧ True) =
      pr (1 / 2) (fun e => s199cΩ s cvB hk e ∧ s200T s hk hsk e) :=
    pr_congr fun e => by simp
  rw [h5, h6] at h1
  have hτ1 : s199cτ s h cvB ≤ 1 := s199c_τ_le
  have hP : 0 ≤ pr (1 / 2) (fun e => s199cΩ s cvB hk e ∧ s200T s hk hsk e) :=
    pr_nonneg (by norm_num) (by norm_num) _
  have hΩ : 0 ≤ pr (1 / 2) (s199cΩ s cvB hk) := pr_nonneg (by norm_num) (by norm_num) _
  have hw : (1 / 2 : ℝ) ^ k ≤ s200w s h cvB (s200a h) * (1 / 2 : ℝ) ^ (k - h - 1) := by
    unfold s200w
    have hγ : (1 / 2 : ℝ) ^ 1 ≤ (1 / 2 : ℝ) ^ s199cγ s h cvB (s200a h) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (s200_γ_le hh hcvt)
    calc (1 / 2 : ℝ) ^ k = (1 / 2) ^ h * (1 / 2) ^ 1 * (1 / 2) ^ (k - h - 1) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
      _ ≤ _ := by gcongr
  calc (1 / 2 : ℝ) ^ k * pr (1 / 2) (s199cΩ s cvB hk)
      ≤ s200w s h cvB (s200a h) * (1 / 2 : ℝ) ^ (k - h - 1) * pr (1 / 2) (s199cΩ s cvB hk) :=
        mul_le_mul_of_nonneg_right hw hΩ
    _ = pr (1 / 2) (fun e => s199cΩ s cvB hk e ∧ s200T s hk hsk e) * s199cτ s h cvB := h1.symm
    _ ≤ _ := mul_le_of_le_one_right hP hτ1

/-- **The probability of the simple frames with (T).** -/
theorem s200_pr_simple (hk : h ≤ k) (hs : s ≤ k) (hhs : h < s) (hh : 2 ≤ h) (hsk : s < k)
    (hc0 : ∀ i, cvB i ⟨0, by omega⟩ = false) (hc1 : ∀ i, cvB i ⟨1, by omega⟩ = true)
    (hinj : ∀ i ∈ Ico (h + 1) s, ∀ i' ∈ Ico (h + 1) s, cvB i = cvB i' → i = i')
    {m₀ κ₀ : ℕ} (hm₀ : 1 ≤ m₀) (hκ : 2 ^ 30 ≤ κ₀)
    (hC1 : ∀ u, 8 * u ≤ k → 32 * k * (k + 1) * 2 ^ h * 4 ^ u ≤ 2 ^ k)
    (hC2 : 2 ^ 13 * (k + 1) ≤ 2 ^ (s - h)) :
    (1 - (2 ^ h * 2 ^ (m₀ + 1) * exp (-((k - s : ℕ) : ℝ) / (4 * 4 ^ h)) +
        2 ^ (κ₀ + 1) * exp (-((k - s : ℕ) : ℝ) / 32)) - (s * k : ℝ) * (1 / 2 : ℝ) ^ m₀ -
        (1 / 10 + (1 / 2 : ℝ) ^ κ₀) - 1 / 31) *
        pr (1 / 2) (fun e => s199cΩ s cvB hk e ∧ s200T s hk hsk e) ≤
      pr (1 / 2) (fun e : Fin k × Fin k → Bool => (s199cΩ s cvB hk e ∧ s200T s hk hsk e) ∧
        S225Simple (s198Frame e) none) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set E := fun e => s199cΩ s cvB hk e ∧ s200T s hk hsk e
  set G := fun e => s200Good s hh hsk m₀ κ₀ (s199cConf s hk e)
  have hng := s200_pr_not_good (cvB := cvB) hk hs hhs hh hsk hinj m₀ κ₀
  have h3 := s200_pr_bad3_avg (cvB := cvB) hk hhs hh hsk hc1 hinj hm₀ κ₀
  have h4 := s200_pr_bad4_avg (cvB := cvB) hk hhs hh hsk m₀ κ₀ hκ
  have hw := s200_pr_wit_avg (cvB := cvB) hk hhs hs hsk hC1 hC2
    (fun c => s200Good s hh hsk m₀ κ₀ c)
  have hsplit1 := s199c_pr_cases E G
  have hsplit2 := s199c_pr_cases (fun e => E e ∧ G e)
    (fun e => s199cBad3 s cvB hk e ∨ s199cBad4 s cvB hk e ∨ s200Wit s h hsk e)
  have hor1 := pr_or_le hp hp1 (fun e => E e ∧ G e ∧ s199cBad3 s cvB hk e)
    (fun e => (E e ∧ G e ∧ s199cBad4 s cvB hk e) ∨ (E e ∧ G e ∧ s200Wit s h hsk e))
  have hor2 := pr_or_le hp hp1 (fun e => E e ∧ G e ∧ s199cBad4 s cvB hk e)
    (fun e => E e ∧ G e ∧ s200Wit s h hsk e)
  have hmono := pr_mono hp hp1 (A := fun e => (E e ∧ G e) ∧
      (s199cBad3 s cvB hk e ∨ s199cBad4 s cvB hk e ∨ s200Wit s h hsk e))
    (B := fun e => (E e ∧ G e ∧ s199cBad3 s cvB hk e) ∨ ((E e ∧ G e ∧ s199cBad4 s cvB hk e) ∨
        (E e ∧ G e ∧ s200Wit s h hsk e)))
    (fun e ⟨⟨h1, h2⟩, h3⟩ => by
      rcases h3 with h3 | h3 | h3
      · exact Or.inl ⟨h1, h2, h3⟩
      · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)
      · exact Or.inr (Or.inr ⟨h1, h2, h3⟩))
  have hgood := pr_mono hp hp1 (A := fun e => (E e ∧ G e) ∧
      ¬ (s199cBad3 s cvB hk e ∨ s199cBad4 s cvB hk e ∨ s200Wit s h hsk e))
    (B := fun e : Fin k × Fin k → Bool => E e ∧ S225Simple (s198Frame e) none)
    (fun e ⟨⟨h1, h2⟩, h3⟩ => by
      rw [not_or, not_or] at h3
      exact ⟨h1, s200_simple hk hs hhs hh hsk hc0 hm₀ h1.1 (s200_good hh hsk h2) h3.1 h3.2.1
        h1.2 h3.2.2⟩)
  linarith

/-- Adding the arrow `z → t` to a labelled frame. -/
lemma s200_add (e : Fin k × Fin k → Bool) (z t : Fin k) :
    s198Frame (Function.update e (z, t) true) = s197Add (s198Frame e) (some z) (some t) := by
  funext a b
  apply propext
  cases a with
  | none => simp [s198Frame, s197Add]
  | some i =>
    cases b with
    | none => simp [s198Frame, s197Add]
    | some j =>
      simp only [s198Frame, s197Add, Option.some.injEq]
      by_cases hij : (i, j) = (z, t)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hij
        simp
      · rw [Function.update_of_ne hij]
        constructor
        · exact Or.inl
        · rintro (h | ⟨rfl, rfl⟩)
          · exact h
          · exact absurd rfl hij

/-- **Theorem 197(a) for the frames of the family with (T).** -/
lemma s200_rigid (hk : h ≤ k) (hhs : h < s) (hh : 2 ≤ h) (hsk : s < k)
    {e : Fin k × Fin k → Bool} (hΩ : s199cΩ s cvB hk e) (hT : s200T s hk hsk e)
    (hsim : S225Simple (s198Frame e) none) :
    let e' := Function.update e (⟨0, by omega⟩, s200t s hsk) true
    s197Rigid (s198Frame e') none ∧ ¬ S225Simple (s198Frame e') none ∧
      ∀ p : ℝ, 0 < p → p < 1 → s168Axiom p (s198Frame e') := by
  intro e'
  set z : Fin k := ⟨0, by omega⟩
  set t := s200t s hsk
  have hadd : s198Frame e' = s197Add (s198Frame e) (some z) (some t) := s200_add e z t
  have hzx : (some z : Option (Fin k)) ≠ none := Option.some_ne_none _
  have hz : ∀ y, y ≠ none → ¬ s198Frame e (some z) y := by
    intro y hy hR
    cases y with
    | none => exact hy rfl
    | some y' =>
      have := hΩ.1.1 (z, y') (mem_product.2 ⟨by simp [s199cZ, z], mem_univ _⟩)
      change e (z, y') = true at hR
      rw [hR] at this; exact Bool.noConfusion this
  have htx : (some t : Option (Fin k)) ≠ none := Option.some_ne_none _
  have htz : (some t : Option (Fin k)) ≠ some z := by
    intro h'; have := congrArg (fun o => o.map Fin.val) h'
    simp [t, z, s200t] at this; omega
  have hN : ∀ y, y ≠ none → y ≠ some z → y ≠ some t → s198Frame e (some t) y := by
    intro y hy hyz hyt
    cases y with
    | none => exact absurd rfl hy
    | some y' =>
      change e (t, y') = true
      have hy0 : y'.val ≠ 0 := fun h0 => hyz (by congr 1; exact Fin.ext h0)
      have hyt : y' ≠ t := fun h' => hyt (by rw [h'])
      by_cases hyh : y'.val < h
      · have := congr_fun hT.1 ⟨y'.val, hyh⟩
        simp only [s199cPat, s200a] at this
        have hc : Fin.castLE hk ⟨y'.val, hyh⟩ = y' := Fin.ext rfl
        rw [hc] at this
        rw [this]; simpa using hy0
      · exact hT.2 y' (mem_filter.2 ⟨mem_univ _, by omega, hyt⟩)
  have hY : ∃ y, y ≠ none ∧ y ≠ some z ∧ y ≠ some t := by
    refine ⟨some ⟨1, by omega⟩, Option.some_ne_none _, fun h' => ?_, fun h' => ?_⟩
    · have := congrArg (fun o => o.map Fin.val) h'; simp [z] at this
    · have := congrArg (fun o => o.map Fin.val) h'; simp [t, s200t] at this; omega
  have hx := s198Frame_central e
  rw [hadd]
  exact ⟨(S197a_rigid hx hsim hzx hz htx htz hN hY).1, (S197a_rigid hx hsim hzx hz htx htz hN hY).2,
    fun p hp0 hp1 => S197a_axiom hp0 hp1 hx hsim hzx hz htx htz hN hY⟩

open Classical in
/-- The number of labelled frames with `k` non-central points that are rigid, not simple, and
axiom frames for every `0 < p < 1`. -/
noncomputable def s200R (k : ℕ) : ℕ :=
  (univ.filter fun e : Fin k × Fin k → Bool => s197Rigid (s198Frame e) none ∧
    ¬ S225Simple (s198Frame e) none ∧ ∀ p : ℝ, 0 < p → p < 1 → s168Axiom p (s198Frame e)).card

/-- **The count with abstract parameters.** -/
theorem s200_count (hk : h ≤ k) (hs : s ≤ k) (hhs : h < s) (hh : 2 ≤ h) (hsk : s < k)
    (hc0 : ∀ i, cvB i ⟨0, by omega⟩ = false) (hc1 : ∀ i, cvB i ⟨1, by omega⟩ = true)
    (hinj : ∀ i ∈ Ico (h + 1) s, ∀ i' ∈ Ico (h + 1) s, cvB i = cvB i' → i = i')
    (hcvt : ∀ i ∈ Ico (h + 1) s, cvB i ≠ s200a h)
    {m₀ κ₀ : ℕ} (hm₀ : 1 ≤ m₀) (hκ : 2 ^ 30 ≤ κ₀)
    (hC1 : ∀ u, 8 * u ≤ k → 32 * k * (k + 1) * 2 ^ h * 4 ^ u ≤ 2 ^ k)
    (hC2 : 2 ^ 13 * (k + 1) ≤ 2 ^ (s - h))
    (hpos : 0 ≤ 1 - (2 ^ h * 2 ^ (m₀ + 1) * exp (-((k - s : ℕ) : ℝ) / (4 * 4 ^ h)) +
        2 ^ (κ₀ + 1) * exp (-((k - s : ℕ) : ℝ) / 32)) - (s * k : ℝ) * (1 / 2 : ℝ) ^ m₀ -
        (1 / 10 + (1 / 2 : ℝ) ^ κ₀) - 1 / 31) :
    (1 - (2 ^ h * 2 ^ (m₀ + 1) * exp (-((k - s : ℕ) : ℝ) / (4 * 4 ^ h)) +
        2 ^ (κ₀ + 1) * exp (-((k - s : ℕ) : ℝ) / 32)) - (s * k : ℝ) * (1 / 2 : ℝ) ^ m₀ -
        (1 / 10 + (1 / 2 : ℝ) ^ κ₀) - 1 / 31) * (2 ^ (k * k) * (1 / 2 : ℝ) ^ k *
        ((1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (s - 1) * s199cτ s h cvB ^ (k - s))) ≤
      (s200R k : ℝ) := by
  classical
  set c := 1 - (2 ^ h * 2 ^ (m₀ + 1) * exp (-((k - s : ℕ) : ℝ) / (4 * 4 ^ h)) +
        2 ^ (κ₀ + 1) * exp (-((k - s : ℕ) : ℝ) / 32)) - (s * k : ℝ) * (1 / 2 : ℝ) ^ m₀ -
        (1 / 10 + (1 / 2 : ℝ) ^ κ₀) - 1 / 31 with hcdef
  have h1 := s200_pr_simple (cvB := cvB) hk hs hhs hh hsk hc0 hc1 hinj hm₀ hκ hC1 hC2
  have h2 := s200_pr_ΩT_ge (cvB := cvB) hk hs hhs hh hsk hcvt
  rw [s199c_pr_Ω hk hs (by omega)] at h2
  set S := univ.filter fun e : Fin k × Fin k → Bool =>
    (s199cΩ s cvB hk e ∧ s200T s hk hsk e) ∧ S225Simple (s198Frame e) none
  have hpr := s198_pr_half (ι := Fin k × Fin k) (fun e => (s199cΩ s cvB hk e ∧
    s200T s hk hsk e) ∧ S225Simple (s198Frame e) none)
  rw [Fintype.card_prod, Fintype.card_fin] at hpr
  have hSc : (S.card : ℝ) = 2 ^ (k * k) * pr (1 / 2) (fun e => (s199cΩ s cvB hk e ∧
      s200T s hk hsk e) ∧ S225Simple (s198Frame e) none) := by
    rw [hpr]; field_simp
    simp only [S]
  -- the injection
  set z : Fin k := ⟨0, by omega⟩
  let f : (Fin k × Fin k → Bool) → (Fin k × Fin k → Bool) :=
    fun e => Function.update e (z, s200t s hsk) true
  have hSR : S.card ≤ s200R k := by
    unfold s200R
    refine card_le_card_of_injOn f (fun e he => ?_) (fun e he e' he' hff => ?_)
    · obtain ⟨⟨hΩ, hT⟩, hsim⟩ := (mem_filter.1 (mem_coe.1 he)).2
      exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, s200_rigid hk hhs hh hsk hΩ hT hsim⟩)
    · have hz : ∀ e'' ∈ S, e'' (z, s200t s hsk) = false := by
        intro e'' he''
        obtain ⟨⟨hΩ, -⟩, -⟩ := (mem_filter.1 he'').2
        exact hΩ.1.1 _ (mem_product.2 ⟨by simp [s199cZ, z], mem_univ _⟩)
      funext p
      by_cases hp : p = (z, s200t s hsk)
      · rw [hp, hz e (mem_coe.1 he), hz e' (mem_coe.1 he')]
      · have := congr_fun hff p
        simp only [f, Function.update_of_ne hp] at this
        exact this
  have hSR' : (S.card : ℝ) ≤ s200R k := by exact_mod_cast hSR
  have hpk : (0 : ℝ) ≤ 2 ^ (k * k) := by positivity
  calc c * (2 ^ (k * k) * (1 / 2 : ℝ) ^ k *
        ((1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (s - 1) * s199cτ s h cvB ^ (k - s)))
      = 2 ^ (k * k) * (c * ((1 / 2 : ℝ) ^ k *
        ((1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (s - 1) * s199cτ s h cvB ^ (k - s)))) := by ring
    _ ≤ 2 ^ (k * k) * (c * pr (1 / 2) (fun e => s199cΩ s cvB hk e ∧ s200T s hk hsk e)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hpos) hpk
    _ ≤ 2 ^ (k * k) * pr (1 / 2) (fun e => (s199cΩ s cvB hk e ∧
        s200T s hk hsk e) ∧ S225Simple (s198Frame e) none) :=
        mul_le_mul_of_nonneg_left h1 hpk
    _ = S.card := hSc.symm
    _ ≤ _ := hSR'

end Modal
