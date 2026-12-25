import Maths.Statements.S200Omega

/-!
# S200, good configurations, (E3) and (E4) with (T) (monograph Theorem 10.49)

With the notation of `Maths/Statements/S199cOmega.lean` to `S199cE4.lean` and
`S200Omega.lean`; `t` is the point `s`, `W₀' = W₀ ∖ {t}`.

* `s200Good m₀ κ₀ c`: as `s199cGood`, with the counts taken among the points of `W₀'` (the
  book's "counted among the points of `W₀ ∖ {t}`"); `s200_good`: it implies `s199cGood`.
* `s200_pr_not_good`: `pr(Ω ∧ T ∧ ¬ good) ≤ δ pr(Ω ∧ T)` with
  `δ = 2^h 2^{m₀+1} e^{-(k-s)/(4·4^h)} + 2^{κ₀+1} e^{-(k-s)/32}` (from `s199c_pr_not_good`
  with `m₀ + 1`, `κ₀ + 1` and `s200_pr_ΩT`).
* `s200_AT_dep`: `Ω_c ∧ T` depends on `K(c)` and the arrows of `Row`.
  `s200_cond_bound`: the averaging over the configurations for `Ω ∧ T`.
* `s200_pr_bad3_avg`: `pr(Ω ∧ T ∧ good ∧ bad (E3)) ≤ s k 2^{-m₀} pr(Ω ∧ T)` for `m₀ ≥ 1`; for
  `v = t` the event is empty, as `t` has an arrow to every point of `W₀'`.
* `s200_pr_bad4_avg`: `pr(Ω ∧ T ∧ good ∧ bad (E4)) ≤ (1/10 + 2^{-κ₀}) pr(Ω ∧ T)` for
  `κ₀ ≥ 2^30`: a set `B` of (E4) is `{t}`, and then every other point of `C_2` has an arrow to
  `t`, or it lies in `C_2 ∖ {t}` (the book's `E*(κ-1) + 2^{-(κ-1)}`, here with `κ₀` counted
  in `W₀'`).

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Modal.Random Real

variable {k s h : ℕ} {cvB : ℕ → Fin h → Bool}

open Classical in
/-- **Good configurations**, counted in `W₀ ∖ {t}`. -/
def s200Good (s : ℕ) (hh : 2 ≤ h) (hsk : s < k) (m₀ κ₀ : ℕ) (c : Fin k → Fin h → Bool) :
    Prop :=
  (∀ a : Fin h → Bool, m₀ ≤ (((s199cW0 s).erase (s200t s hsk)).filter fun v => c v = a).card) ∧
    κ₀ ≤ (((s199cW0 s).erase (s200t s hsk)).filter
      fun v => c v ⟨0, by omega⟩ = false ∧ c v ⟨1, by omega⟩ = true).card

lemma s200_good (hh : 2 ≤ h) (hsk : s < k) {m₀ κ₀ : ℕ} {c : Fin k → Fin h → Bool}
    (hc : s200Good s hh hsk m₀ κ₀ c) : s199cGood s hh m₀ κ₀ c := by
  classical
  refine ⟨fun a => (hc.1 a).trans (card_le_card ?_), hc.2.trans (card_le_card ?_)⟩
  · exact filter_subset_filter _ (erase_subset _ _)
  · exact filter_subset_filter _ (erase_subset _ _)

lemma s200_not_good_imp (hh : 2 ≤ h) (hsk : s < k) {m₀ κ₀ : ℕ} {c : Fin k → Fin h → Bool}
    (hc : ¬ s200Good s hh hsk m₀ κ₀ c) : ¬ s199cGood s hh (m₀ + 1) (κ₀ + 1) c := by
  classical
  intro hg
  apply hc
  refine ⟨fun a => ?_, ?_⟩
  · rw [filter_erase]
    refine le_trans ?_ pred_card_le_card_erase
    have := hg.1 a
    omega
  · rw [filter_erase]
    refine le_trans ?_ pred_card_le_card_erase
    have := hg.2
    omega

lemma s200Good_inv (hh : 2 ≤ h) (hsk : s < k) (m₀ κ₀ : ℕ) (c c' : Fin k → Fin h → Bool)
    (hcc : ∀ v, v ≠ s200t s hsk → c v = c' v) :
    s200Good s hh hsk m₀ κ₀ c ↔ s200Good s hh hsk m₀ κ₀ c' := by
  classical
  have hf : ∀ v ∈ (s199cW0 s).erase (s200t s hsk), c v = c' v :=
    fun v hv => hcc v (ne_of_mem_erase hv)
  unfold s200Good
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun a => ?_, ?_⟩
    · convert h1 a using 2
      exact filter_congr fun v hv => by rw [hf v hv]
    · convert h2 using 2
      exact filter_congr fun v hv => by rw [hf v hv]
  · rintro ⟨h1, h2⟩
    refine ⟨fun a => ?_, ?_⟩
    · convert h1 a using 2
      exact filter_congr fun v hv => by rw [hf v hv]
    · convert h2 using 2
      exact filter_congr fun v hv => by rw [hf v hv]

/-- **Configurations that are not good are rare, with (T).** -/
theorem s200_pr_not_good (hk : h ≤ k) (hs : s ≤ k) (hhs : h < s) (hh : 2 ≤ h) (hsk : s < k)
    (hinj : ∀ i ∈ Ico (h + 1) s, ∀ i' ∈ Ico (h + 1) s, cvB i = cvB i' → i = i') (m₀ κ₀ : ℕ) :
    pr (1 / 2) (fun e => (s199cΩ s cvB hk e ∧ s200T s hk hsk e) ∧
        ¬ s200Good s hh hsk m₀ κ₀ (s199cConf s hk e)) ≤
      (2 ^ h * 2 ^ (m₀ + 1) * exp (-((k - s : ℕ) : ℝ) / (4 * 4 ^ h)) +
        2 ^ (κ₀ + 1) * exp (-((k - s : ℕ) : ℝ) / 32)) *
        pr (1 / 2) (fun e => s199cΩ s cvB hk e ∧ s200T s hk hsk e) := by
  set δ := 2 ^ h * 2 ^ (m₀ + 1) * exp (-((k - s : ℕ) : ℝ) / (4 * 4 ^ h)) +
    2 ^ (κ₀ + 1) * exp (-((k - s : ℕ) : ℝ) / 32)
  have hτ : 0 < s199cτ s h cvB := s199c_τ_pos
  have h1 := s200_pr_ΩT (cvB := cvB) hk hs hhs hsk (fun c => ¬ s200Good s hh hsk m₀ κ₀ c)
    (fun c c' hcc => not_congr (s200Good_inv hh hsk m₀ κ₀ c c' hcc))
  have h2 := s200_pr_ΩT (cvB := cvB) hk hs hhs hsk (fun _ => True) (fun _ _ _ => Iff.rfl)
  have h3 := s199c_pr_not_good (cvB := cvB) hk hs hhs hh hinj (m₀ + 1) (κ₀ + 1)
  have h4 : pr (1 / 2) (fun e => s199cΩ s cvB hk e ∧
      ¬ s200Good s hh hsk m₀ κ₀ (s199cConf s hk e)) ≤
      pr (1 / 2) (fun e => s199cΩ s cvB hk e ∧
        ¬ s199cGood s hh (m₀ + 1) (κ₀ + 1) (s199cConf s hk e)) :=
    pr_mono (by norm_num) (by norm_num) fun e ⟨h1, h2⟩ => ⟨h1, s200_not_good_imp hh hsk h2⟩
  have h5 : pr (1 / 2) (fun e => s199cΩ s cvB hk e ∧ True) = pr (1 / 2) (s199cΩ s cvB hk) :=
    pr_congr fun e => by simp
  have h6 : pr (1 / 2) (fun e => s199cΩ s cvB hk e ∧ s200T s hk hsk e ∧ True) =
      pr (1 / 2) (fun e => s199cΩ s cvB hk e ∧ s200T s hk hsk e) :=
    pr_congr fun e => by simp
  have h7 : pr (1 / 2) (fun e => s199cΩ s cvB hk e ∧ s200T s hk hsk e ∧
      ¬ s200Good s hh hsk m₀ κ₀ (s199cConf s hk e)) =
      pr (1 / 2) (fun e => (s199cΩ s cvB hk e ∧ s200T s hk hsk e) ∧
        ¬ s200Good s hh hsk m₀ κ₀ (s199cConf s hk e)) := pr_congr fun e => and_assoc.symm
  rw [h5, h6] at h2
  rw [h7] at h1
  have hW : 0 ≤ s200w s h cvB (s200a h) * (1 / 2 : ℝ) ^ (k - h - 1) := by
    unfold s200w; positivity
  refine le_of_mul_le_mul_right ?_ hτ
  rw [h1, mul_assoc δ, h2]
  calc _ = s200w s h cvB (s200a h) * (1 / 2 : ℝ) ^ (k - h - 1) *
        pr (1 / 2) (fun e => s199cΩ s cvB hk e ∧
          ¬ s200Good s hh hsk m₀ κ₀ (s199cConf s hk e)) := by ring
    _ ≤ s200w s h cvB (s200a h) * (1 / 2 : ℝ) ^ (k - h - 1) *
        (δ * pr (1 / 2) (s199cΩ s cvB hk)) := mul_le_mul_of_nonneg_left (h4.trans h3) hW
    _ = _ := by ring

/-! ## Configurations with (T) -/

/-- **`Ω_c ∧ T` depends on `K(c)` and the arrows of `Row`.** -/
lemma s200_AT_dep (hk : h ≤ k) (hsk : s < k) (c : Fin k → Fin h → Bool) :
    Random.DependsOn (fun e => s199cA s cvB hk c e ∧ s200T s hk hsk e)
      (s199cK s cvB c ∪ s200Rt h (s200t s hsk)) := by
  intro e e' he
  refine and_congr (s199cA_dep hk c e e' fun q hq => he q (Or.inl hq)) (and_congr ?_ ?_)
  · have : s199cPat hk e (s200t s hsk) = s199cPat hk e' (s200t s hsk) := by
      funext j
      exact he _ (Or.inl (Or.inl (Or.inr ⟨le_rfl, by simp⟩)))
    rw [this]
  · exact s200_row_dep (s200t s hsk) e e' fun q hq => he q (Or.inr hq)

/-- **Averaging over the configurations, with (T).** -/
theorem s200_cond_bound (hk : h ≤ k) (hsk : s < k) (G : (Fin k → Fin h → Bool) → Prop)
    (B : (Fin k × Fin k → Bool) → Prop) {ε : ℝ} (hε : 0 ≤ ε)
    (hc : ∀ c, G c → pr (1 / 2) (fun e => (s199cA s cvB hk c e ∧ s200T s hk hsk e) ∧ B e) ≤
      ε * pr (1 / 2) (fun e => s199cA s cvB hk c e ∧ s200T s hk hsk e)) :
    pr (1 / 2) (fun e => (s199cΩ s cvB hk e ∧ s200T s hk hsk e) ∧ G (s199cConf s hk e) ∧ B e) ≤
      ε * pr (1 / 2) (fun e => s199cΩ s cvB hk e ∧ s200T s hk hsk e) := by
  classical
  rw [s199_pr_partition (s199cConf s hk), s199_pr_partition (s199cConf s hk), mul_sum]
  refine sum_le_sum fun c _ => ?_
  by_cases hG : G c
  · calc pr (1 / 2) (fun e => s199cConf s hk e = c ∧ (s199cΩ s cvB hk e ∧
          s200T s hk hsk e) ∧ G (s199cConf s hk e) ∧ B e)
        = pr (1 / 2) (fun e => (s199cA s cvB hk c e ∧ s200T s hk hsk e) ∧ B e) :=
          pr_congr fun e => ⟨fun ⟨h1, ⟨h2, h2'⟩, _, h4⟩ => ⟨⟨⟨h1, h2⟩, h2'⟩, h4⟩,
            fun ⟨⟨⟨h1, h2⟩, h2'⟩, h4⟩ => ⟨h1, ⟨h2, h2'⟩, h1 ▸ hG, h4⟩⟩
      _ ≤ ε * pr (1 / 2) (fun e => s199cA s cvB hk c e ∧ s200T s hk hsk e) := hc c hG
      _ = _ := by
          congr 1
          exact pr_congr fun e => ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩,
            fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
  · rw [pr_congr (B := fun _ : Fin k × Fin k → Bool => False)
      (fun e => ⟨fun ⟨h1, _, h3, _⟩ => hG (h1 ▸ h3), False.elim⟩), pr_false]
    exact mul_nonneg hε (pr_nonneg (by norm_num) (by norm_num) _)

/-! ## (E3) -/

/-- The arrows of `t` to `W₀ ∖ {t}` are present under (T). -/
lemma s200_t_sees (hhs : h < s) (hk : h ≤ k) (hsk : s < k) {e : Fin k × Fin k → Bool}
    (hT : s200T s hk hsk e) {w : Fin k} (hw : w ∈ s199cW0 s) (hwt : w ≠ s200t s hsk) :
    e (s200t s hsk, w) = true := by
  have hws : s ≤ w.val := (mem_filter.1 hw).2
  exact hT.2 w (mem_filter.2 ⟨mem_univ _, by omega, hwt⟩)

open Classical in
/-- **(E3) for one `i` and one `v`**, with (T). -/
lemma s200_pr_miss (hk : h ≤ k) (hhs : h < s) (hh : 2 ≤ h) (hsk : s < k)
    (hc1 : ∀ i, cvB i ⟨1, by omega⟩ = true)
    (hinj : ∀ i ∈ Ico (h + 1) s, ∀ i' ∈ Ico (h + 1) s, cvB i = cvB i' → i = i')
    {m₀ κ₀ : ℕ} (hm₀ : 1 ≤ m₀) {c : Fin k → Fin h → Bool} (hc : s200Good s hh hsk m₀ κ₀ c)
    {i : ℕ} (hi : i ∈ Ico 1 s) {v : Fin k} (hv : ¬ s199cX h i v) :
    pr (1 / 2) (fun e => (s199cA s cvB hk c e ∧ s200T s hk hsk e) ∧
        ∀ w ∈ s199cCset s cvB hk e i, e (v, w) = false) ≤
      (1 / 2 : ℝ) ^ m₀ * pr (1 / 2) (fun e => s199cA s cvB hk c e ∧ s200T s hk hsk e) := by
  obtain ⟨a, ha, hva⟩ := s199c_wit hh hc1 hinj hi hv
  have hi' := mem_Ico.1 hi
  have hv0 : v.val ≠ 0 := by
    intro h0; unfold s199cX at hv; split_ifs at hv <;> omega
  set t := s200t s hsk
  let T := ((s199cW0 s).erase t).filter fun w => c w = a
  have hT : m₀ ≤ T.card := hc.1 a
  have hsub : ∀ e, s199cA s cvB hk c e → T ⊆ s199cCset s cvB hk e i := by
    intro e he w hw
    obtain ⟨hwW, hwa⟩ := mem_filter.1 hw
    have hwW' := (mem_erase.1 hwW).2
    refine mem_filter.2 ⟨hwW', ?_⟩
    rw [← s199cConf_pat hk e (mem_filter.1 hwW').2, he.1, hwa]
    exact ha
  have hp0 : 0 ≤ pr (1 / 2) (fun e => s199cA s cvB hk c e ∧ s200T s hk hsk e) :=
    pr_nonneg (by norm_num) (by norm_num) _
  by_cases hvt : v = t
  · -- `t` has an arrow into `C_{i+1}`
    obtain ⟨w, hw⟩ := card_pos.1 (lt_of_lt_of_le hm₀ hT)
    rw [pr_congr (B := fun _ : Fin k × Fin k → Bool => False), pr_false]
    · positivity
    · intro e
      refine ⟨fun ⟨⟨he, hTe⟩, hm⟩ => ?_, False.elim⟩
      have hwW := mem_erase.1 (mem_filter.1 hw).1
      have h1 := hm w (hsub e he hw)
      rw [hvt, s200_t_sees hhs hk hsk hTe hwW.2 hwW.1] at h1
      exact Bool.noConfusion h1
  calc pr (1 / 2) (fun e => (s199cA s cvB hk c e ∧ s200T s hk hsk e) ∧
          ∀ w ∈ s199cCset s cvB hk e i, e (v, w) = false)
      ≤ pr (1 / 2) (fun e => (s199cA s cvB hk c e ∧ s200T s hk hsk e) ∧
          ∀ w ∈ T, e ((fun w => (v, w)) w) = false) :=
        pr_mono (by norm_num) (by norm_num) fun e ⟨he, hm⟩ =>
          ⟨he, fun w hw => hm w (hsub e he.1 hw)⟩
    _ = pr (1 / 2) (fun e => s199cA s cvB hk c e ∧ s200T s hk hsk e) * (1 / 2 : ℝ) ^ T.card := by
        rw [pr_and (s200_AT_dep hk hsk c) (K' := {q | q.1 = v ∧ q.2 ∈ T})]
        · rw [s199_pr_forall_single T (fun w => (v, w)) (fun w _ w' _ h => (Prod.mk.inj h).2)]
        · intro e e' he
          refine forall₂_congr fun w hw => ?_
          rw [he _ ⟨rfl, hw⟩]
        · rw [Set.disjoint_left]
          rintro q hq ⟨hq1, hq2⟩
          obtain ⟨hqW, hqa⟩ := mem_filter.1 hq2
          have hqs : s ≤ q.2.val := (mem_filter.1 (mem_erase.1 hqW).2).2
          rcases hq with (((hq | ⟨-, -, hq⟩) | ⟨-, hq⟩) | ⟨hq1', hq2', -, hq⟩) | ⟨hq, -⟩
          · exact hv0 (hq1 ▸ hq)
          · omega
          · omega
          · rw [hqa] at hq
            exact hva (hq1 ▸ hq2') (hq1 ▸ hq)
          · exact hvt (hq1 ▸ hq)
    _ ≤ (1 / 2 : ℝ) ^ m₀ * pr (1 / 2) (fun e => s199cA s cvB hk c e ∧ s200T s hk hsk e) := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) hT)
          hp0

/-- **(E3), averaged, with (T)**: `pr(Ω ∧ T ∧ good ∧ bad (E3)) ≤ s k 2^{-m₀} pr(Ω ∧ T)`. -/
theorem s200_pr_bad3_avg (hk : h ≤ k) (hhs : h < s) (hh : 2 ≤ h) (hsk : s < k)
    (hc1 : ∀ i, cvB i ⟨1, by omega⟩ = true)
    (hinj : ∀ i ∈ Ico (h + 1) s, ∀ i' ∈ Ico (h + 1) s, cvB i = cvB i' → i = i')
    {m₀ : ℕ} (hm₀ : 1 ≤ m₀) (κ₀ : ℕ) :
    pr (1 / 2) (fun e => (s199cΩ s cvB hk e ∧ s200T s hk hsk e) ∧
      s200Good s hh hsk m₀ κ₀ (s199cConf s hk e) ∧ s199cBad3 s cvB hk e) ≤
      (s * k : ℝ) * (1 / 2 : ℝ) ^ m₀ *
        pr (1 / 2) (fun e => s199cΩ s cvB hk e ∧ s200T s hk hsk e) := by
  classical
  refine s200_cond_bound hk hsk _ _ (by positivity) fun c hc => ?_
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set PA := pr (1 / 2) (fun e => s199cA s cvB hk c e ∧ s200T s hk hsk e)
  set X := (1 / 2 : ℝ) ^ m₀ * PA
  have hX : 0 ≤ X := mul_nonneg (by positivity) (pr_nonneg hp hp1 _)
  have h1 : ∀ i ∈ Ico 1 s, pr (1 / 2) (fun e => ∃ v ∈ (univ : Finset (Fin k)),
      (s199cA s cvB hk c e ∧ s200T s hk hsk e) ∧ ¬ s199cX h i v ∧
        ∀ w ∈ s199cCset s cvB hk e i, e (v, w) = false) ≤ k * X := by
    intro i hi
    refine (pr_exists_le hp hp1 _ _).trans ?_
    calc _ ≤ ∑ _v : Fin k, X := sum_le_sum fun v _ => by
          by_cases hv : s199cX h i v
          · rw [pr_congr (B := fun _ : Fin k × Fin k → Bool => False)
              (fun e => ⟨fun ⟨_, h2, _⟩ => h2 hv, False.elim⟩), pr_false]
            exact hX
          · exact (pr_mono hp hp1 fun e ⟨h1, _, h3⟩ => ⟨h1, h3⟩).trans
              (s200_pr_miss hk hhs hh hsk hc1 hinj hm₀ hc hi hv)
      _ = k * X := by simp
  calc pr (1 / 2) (fun e => (s199cA s cvB hk c e ∧ s200T s hk hsk e) ∧ s199cBad3 s cvB hk e)
      ≤ pr (1 / 2) (fun e => ∃ i ∈ Ico 1 s, ∃ v ∈ (univ : Finset (Fin k)),
          (s199cA s cvB hk c e ∧ s200T s hk hsk e) ∧ ¬ s199cX h i v ∧
            ∀ w ∈ s199cCset s cvB hk e i, e (v, w) = false) :=
        pr_mono hp hp1 fun e ⟨he, i, hi, v, hv, h2, h3⟩ => ⟨i, hi, v, hv, he, h2, h3⟩
    _ ≤ ∑ i ∈ Ico 1 s, pr (1 / 2) (fun e => ∃ v ∈ (univ : Finset (Fin k)),
          (s199cA s cvB hk c e ∧ s200T s hk hsk e) ∧ ¬ s199cX h i v ∧
            ∀ w ∈ s199cCset s cvB hk e i, e (v, w) = false) := pr_exists_le hp hp1 _ _
    _ ≤ ∑ _i ∈ Ico 1 s, (k : ℝ) * X := sum_le_sum h1
    _ ≤ (s * k : ℝ) * (1 / 2 : ℝ) ^ m₀ * PA := by
        rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
        have : ((s - 1 : ℕ) : ℝ) ≤ s := by exact_mod_cast Nat.sub_le s 1
        have hkX : 0 ≤ (k : ℝ) * X := mul_nonneg (Nat.cast_nonneg _) hX
        calc ((s - 1 : ℕ) : ℝ) * (k * X) ≤ s * (k * X) := mul_le_mul_of_nonneg_right this hkX
          _ = _ := by simp only [X]; ring

/-! ## (E4) -/

/-- **A set of (E4) with (T)**: it is `{t}`, and then every other point of `C` has an arrow to
`t`, or it lies in `C ∖ {t}`. -/
lemma s200_NK (hhs : h < s) (hk : h ≤ k) (hsk : s < k) {e : Fin k × Fin k → Bool}
    (hT : s200T s hk hsk e) {C : Finset (Fin k)} (hCW : C ⊆ s199cW0 s)
    (hN : s199cNK C e) :
    s199cNK (C.erase (s200t s hsk)) e ∨
      ∀ w ∈ C.erase (s200t s hsk), e (w, s200t s hsk) = true := by
  obtain ⟨B, hBC, hBne, hin, hcl⟩ := hN
  set t := s200t s hsk
  by_cases htB : t ∈ B
  · right
    intro w hw
    obtain ⟨hwt, hwC⟩ := mem_erase.1 hw
    have hsee : ∀ b ∈ C, b ≠ t → e (t, b) = true := fun b hb hbt =>
      s200_t_sees hhs hk hsk hT (hCW hb) hbt
    have hwB : w ∉ B := fun hwB => by
      have := hin t htB w hwB
      rw [hsee w hwC hwt] at this
      exact Bool.noConfusion this
    obtain ⟨b, hb, hwb⟩ := hcl w hwC hwB ⟨t, htB, hsee w hwC hwt⟩
    have hbt : b = t := by
      by_contra hbt
      have := hin t htB b hb
      rw [hsee b (hBC hb) hbt] at this
      exact Bool.noConfusion this
    rw [← hbt]; exact hwb
  · left
    refine ⟨B, fun b hb => mem_erase.2 ⟨fun h => htB (h ▸ hb), hBC hb⟩, hBne, hin,
      fun v hv hvB ha => hcl v (mem_erase.1 hv).2 hvB ha⟩

open Classical in
/-- **(E4) with (T), given a good configuration with `κ₀ ≥ 2^30`.** -/
theorem s200_pr_bad4 (hk : h ≤ k) (hhs : h < s) (hh : 2 ≤ h) (hsk : s < k) {m₀ κ₀ : ℕ}
    (hκ : 2 ^ 30 ≤ κ₀) {c : Fin k → Fin h → Bool} (hc : s200Good s hh hsk m₀ κ₀ c) :
    pr (1 / 2) (fun e => (s199cA s cvB hk c e ∧ s200T s hk hsk e) ∧ s199cBad4 s cvB hk e) ≤
      (1 / 10 + (1 / 2 : ℝ) ^ κ₀) *
        pr (1 / 2) (fun e => s199cA s cvB hk c e ∧ s200T s hk hsk e) := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set t := s200t s hsk
  let C := (s199cW0 (k := k) s).filter fun w => s199cIn h cvB 1 (c w)
  let C' := C.erase t
  have hCW : C ⊆ s199cW0 s := filter_subset _ _
  have hC'W : ∀ w ∈ C', s ≤ w.val ∧ w ≠ t := fun w hw =>
    ⟨(mem_filter.1 (hCW (mem_erase.1 hw).2)).2, (mem_erase.1 hw).1⟩
  have hCc : κ₀ ≤ C'.card := by
    refine hc.2.trans (card_le_card fun w hw => ?_)
    obtain ⟨hwW, h0, -⟩ := mem_filter.1 hw
    obtain ⟨hwt, hwW'⟩ := mem_erase.1 hwW
    refine mem_erase.2 ⟨hwt, mem_filter.2 ⟨hwW', ?_⟩⟩
    unfold s199cIn
    rw [ite_eq_left (by omega)]
    intro j hj
    have : j = ⟨0, by omega⟩ := Fin.ext (by simp only; omega)
    rw [this]; exact h0
  set PA := pr (1 / 2) (fun e => s199cA s cvB hk c e ∧ s200T s hk hsk e)
  have hPA : 0 ≤ PA := pr_nonneg hp hp1 _
  have hNK : pr (1 / 2) (fun e => (s199cA s cvB hk c e ∧ s200T s hk hsk e) ∧
      s199cNK C' e) ≤ PA * (1 / 10) := by
    rw [pr_and (s200_AT_dep hk hsk c) (K' := {q | q.1 ∈ C' ∧ q.2 ∈ C'})]
    · exact mul_le_mul_of_nonneg_left (s199c_pr_NK C' (hκ.trans hCc)) hPA
    · intro e e' he
      unfold s199cNK
      refine exists_congr fun B => and_congr_right fun hB => and_congr_right fun _ => ?_
      refine and_congr ?_ ?_
      · refine forall₂_congr fun a ha => forall₂_congr fun b hb => ?_
        rw [he _ ⟨hB ha, hB hb⟩]
      · refine forall₂_congr fun v hv => imp_congr_right fun _ => imp_congr ?_ ?_
        · exact exists_congr fun a => and_congr_right fun ha => by rw [he _ ⟨hB ha, hv⟩]
        · exact exists_congr fun b => and_congr_right fun hb => by rw [he _ ⟨hv, hB hb⟩]
    · rw [Set.disjoint_left]
      rintro q hq ⟨hq1, hq2⟩
      obtain ⟨h1, h1t⟩ := hC'W q.1 hq1
      have h2 := (hC'W q.2 hq2).1
      rcases hq with (((hq | hq) | hq) | hq) | hq
      · have : q.1.val = 0 := hq; omega
      · have : q.1.val < s := hq.2.1; omega
      · have : q.2.val < h := hq.2; omega
      · have : q.1.val < s := hq.2.1; omega
      · exact h1t hq.1
  have hcol : pr (1 / 2) (fun e => (s199cA s cvB hk c e ∧ s200T s hk hsk e) ∧
      ∀ w ∈ C', e ((fun w => (w, t)) w) = (fun _ => true) w) ≤ PA * (1 / 2 : ℝ) ^ κ₀ := by
    rw [pr_and (s200_AT_dep hk hsk c) (K' := {q | q.1 ∈ C' ∧ q.2 = t})]
    · rw [s199_pr_forall_single C' _ (fun w _ w' _ h => (Prod.mk.inj h).1)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hCc) hPA
    · intro e e' he
      refine forall₂_congr fun w hw => ?_
      rw [he _ ⟨hw, rfl⟩]
    · rw [Set.disjoint_left]
      rintro q hq ⟨hq1, hq2⟩
      obtain ⟨h1, h1t⟩ := hC'W q.1 hq1
      have h2 : q.2.val = s := by rw [hq2]; rfl
      rcases hq with (((hq | hq) | hq) | hq) | hq
      · have : q.1.val = 0 := hq; omega
      · have : q.1.val < s := hq.2.1; omega
      · have : q.2.val < h := hq.2; omega
      · have : q.1.val < s := hq.2.1; omega
      · exact h1t hq.1
  calc pr (1 / 2) (fun e => (s199cA s cvB hk c e ∧ s200T s hk hsk e) ∧ s199cBad4 s cvB hk e)
      ≤ pr (1 / 2) (fun e => ((s199cA s cvB hk c e ∧ s200T s hk hsk e) ∧ s199cNK C' e) ∨
          ((s199cA s cvB hk c e ∧ s200T s hk hsk e) ∧
            ∀ w ∈ C', e ((fun w => (w, t)) w) = (fun _ => true) w)) := by
        refine pr_mono hp hp1 fun e ⟨⟨he, hTe⟩, hb⟩ => ?_
        unfold s199cBad4 at hb
        rw [s199c_Cset_A hk he] at hb
        rcases s200_NK hhs hk hsk hTe hCW hb with h | h
        · exact Or.inl ⟨⟨he, hTe⟩, h⟩
        · exact Or.inr ⟨⟨he, hTe⟩, h⟩
    _ ≤ _ := pr_or_le hp hp1 _ _
    _ ≤ PA * (1 / 10) + PA * (1 / 2 : ℝ) ^ κ₀ := add_le_add hNK hcol
    _ = _ := by ring

open Classical in
/-- **(E4), averaged, with (T)**: `pr(Ω ∧ T ∧ good ∧ bad (E4)) ≤ (1/10 + 2^{-κ₀}) pr(Ω ∧ T)`. -/
theorem s200_pr_bad4_avg (hk : h ≤ k) (hhs : h < s) (hh : 2 ≤ h) (hsk : s < k) (m₀ κ₀ : ℕ)
    (hκ : 2 ^ 30 ≤ κ₀) :
    pr (1 / 2) (fun e => (s199cΩ s cvB hk e ∧ s200T s hk hsk e) ∧
      s200Good s hh hsk m₀ κ₀ (s199cConf s hk e) ∧ s199cBad4 s cvB hk e) ≤
      (1 / 10 + (1 / 2 : ℝ) ^ κ₀) *
        pr (1 / 2) (fun e => s199cΩ s cvB hk e ∧ s200T s hk hsk e) :=
  s200_cond_bound hk hsk _ _ (by positivity) fun _ hc => s200_pr_bad4 hk hhs hh hsk hκ hc

end Modal
