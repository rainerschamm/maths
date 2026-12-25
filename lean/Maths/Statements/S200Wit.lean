import Maths.Statements.S200Conf

/-!
# S200, the congruences in which the special points are blocks, with (T) (Theorem 10.49)

With the notation of `Maths/Statements/S199cTheta.lean` and `S200Conf.lean`. Under (T) the row
of `t` is fixed, so only the witnesses `(U, t)` with `t ∉ U` are used (`s200Wit`): in the final
count `t` is not with `x` and is the least point of its block (the book's `r_P = t`).

* `s200_pr_copy`: for an event `Φ` that does not depend on the arrows from `U` to `Q`,
  `pr(Φ ∧ event of (U, t)) = pr(Φ) 2^{-|U| |Q|}`.
* `s200_pr_wit_avg`: under the hypotheses of `s199c_pr_wit`,
  `pr(Ω ∧ T ∧ G(conf) ∧ some witness with t ∉ U) ≤ pr(Ω ∧ T)/31`.

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Modal.Random

variable {k s h : ℕ} {cvB : ℕ → Fin h → Bool}

/-- Some witness event with `t ∉ U` holds. -/
def s200Wit (s h : ℕ) (hsk : s < k) (e : Fin k × Fin k → Bool) : Prop :=
  ∃ U ∈ (s199cW0 (k := k) s).powerset.filter (fun U => U.Nonempty ∧ s200t s hsk ∉ U),
    ∃ t ∈ s199cT s U, s199cEv h U t e

/-- **The probability of a witness event together with an event on the other arrows.** -/
lemma s200_pr_copy {Φ : (Fin k × Fin k → Bool) → Prop} (U Q : Finset (Fin k))
    (t : Fin k → Option (Fin k)) (ht : ∀ u ∈ U, ∀ r, t u = some r → r ∉ U)
    (hΦ : Random.DependsOn Φ {p | p ∉ U ×ˢ Q}) :
    pr (1 / 2) (fun e => Φ e ∧ ∀ u ∈ U, ∀ q ∈ Q, e (u, q) = (t u).elim true fun r => e (r, q)) =
      pr (1 / 2) Φ * (1 / 2 : ℝ) ^ (U.card * Q.card) := by
  classical
  let g : (Fin k × Fin k → Bool) → (Fin k × Fin k → Bool) :=
    fun e p => if p ∈ U ×ˢ Q then false else e p
  have hge : ∀ e, ∀ p ∉ U ×ˢ Q, g e p = e p := fun e p hp => by
    change (if p ∈ U ×ˢ Q then false else e p) = e p
    rw [ite_eq_right hp]
  have hΦg : ∀ e, Φ e ↔ Φ (g e) := fun e => hΦ e (g e) fun p hp => (hge e p hp).symm
  let val : (Fin k × Fin k → Bool) → Fin k × Fin k → Bool :=
    fun ρ p => (t p.1).elim true fun r => ρ (r, p.2)
  have hgρ : ∀ e, ∀ u ∈ U, ∀ q, (t u).elim true (fun r => e (r, q)) = val (g e) (u, q) := by
    intro e u hu q
    simp only [val]
    cases htu : t u with
    | none => rfl
    | some r =>
      simp only [Option.elim]
      rw [hge e (r, q) fun hp => ht u hu r htu (mem_product.1 hp).1]
  have hgdep : ∀ ρ, Random.DependsOn (fun e => g e = ρ) {p | p ∉ U ×ˢ Q} := by
    intro ρ e e' he
    have : g e = g e' := by
      funext p
      by_cases hp : p ∈ U ×ˢ Q
      · change (if p ∈ U ×ˢ Q then false else e p) = (if p ∈ U ×ˢ Q then false else e' p)
        rw [ite_eq_left hp, ite_eq_left hp]
      · rw [hge e p hp, hge e' p hp]; exact he p hp
    change g e = ρ ↔ g e' = ρ
    rw [this]
  have hterm : ∀ ρ, pr (1 / 2) (fun e => g e = ρ ∧ Φ e ∧
      ∀ u ∈ U, ∀ q ∈ Q, e (u, q) = (t u).elim true fun r => e (r, q)) =
      (if Φ ρ then pr (1 / 2) (fun e => g e = ρ) else 0) * (1 / 2 : ℝ) ^ (U.card * Q.card) := by
    intro ρ
    by_cases hρ : Φ ρ
    · rw [ite_eq_left hρ]
      have hiff : ∀ e, (g e = ρ ∧ Φ e ∧ ∀ u ∈ U, ∀ q ∈ Q,
          e (u, q) = (t u).elim true fun r => e (r, q)) ↔
          (g e = ρ ∧ ∀ p ∈ U ×ˢ Q, e (id p) = val ρ p) := by
        intro e
        constructor
        · rintro ⟨hg, -, hev⟩
          refine ⟨hg, fun p hp => ?_⟩
          obtain ⟨h1, h2⟩ := mem_product.1 hp
          rw [id, hev p.1 h1 p.2 h2, hgρ e p.1 h1, hg]
        · rintro ⟨hg, hev⟩
          refine ⟨hg, by rw [hΦg, hg]; exact hρ, fun u hu q hq => ?_⟩
          rw [hgρ e u hu, hg]
          exact hev (u, q) (mem_product.2 ⟨hu, hq⟩)
      rw [pr_congr hiff, pr_and (hgdep ρ) (K' := ((U ×ˢ Q : Finset _) : Set _))]
      · rw [s199_pr_forall_single (U ×ˢ Q) id (fun _ _ _ _ h => h), card_product]
      · intro e e' he
        refine forall₂_congr fun p hp => ?_
        change e p = _ ↔ e' p = _
        rw [he p hp]
      · rw [Set.disjoint_left]
        intro p hp hp'
        exact hp (mem_coe.1 hp')
    · rw [ite_eq_right hρ, zero_mul,
        pr_congr (B := fun _ : Fin k × Fin k → Bool => False), pr_false]
      intro e
      refine ⟨fun ⟨hg, hΦe, _⟩ => hρ (by rw [← hg, ← hΦg]; exact hΦe), False.elim⟩
  rw [s199_pr_partition g, sum_congr rfl fun ρ _ => hterm ρ, ← sum_mul,
    s199_pr_partition g Φ]
  congr 1
  refine sum_congr rfl fun ρ _ => ?_
  by_cases hρ : Φ ρ
  · rw [ite_eq_left hρ]
    exact pr_congr fun e => ⟨fun hg => ⟨hg, by rw [hΦg, hg]; exact hρ⟩, fun h => h.1⟩
  · rw [ite_eq_right hρ, pr_congr (B := fun _ : Fin k × Fin k → Bool => False), pr_false]
    intro e
    exact ⟨fun ⟨hg, hΦe⟩ => hρ (by rw [← hg, ← hΦg]; exact hΦe), False.elim⟩

/-- **The union bound over the witnesses with `t ∉ U`, with (T)**:
`pr(Ω_c ∧ T ∧ some witness event) ≤ pr(Ω_c ∧ T)/31`. -/
theorem s200_pr_wit (hk : h ≤ k) (hhs : h < s) (hs : s ≤ k) (hsk : s < k)
    (hC1 : ∀ u, 8 * u ≤ k → 32 * k * (k + 1) * 2 ^ h * 4 ^ u ≤ 2 ^ k)
    (hC2 : 2 ^ 13 * (k + 1) ≤ 2 ^ (s - h)) (c : Fin k → Fin h → Bool) :
    pr (1 / 2) (fun e => (s199cA s cvB hk c e ∧ s200T s hk hsk e) ∧ s200Wit s h hsk e) ≤
      1 / 31 * pr (1 / 2) (fun e => s199cA s cvB hk c e ∧ s200T s hk hsk e) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set PA := pr (1 / 2) (fun e => s199cA s cvB hk c e ∧ s200T s hk hsk e)
  have hPA : 0 ≤ PA := pr_nonneg hp hp1 _
  set t0 := s200t s hsk
  let 𝒰 := (s199cW0 (k := k) s).powerset.filter Finset.Nonempty
  let 𝒰' := (s199cW0 (k := k) s).powerset.filter (fun U => U.Nonempty ∧ t0 ∉ U)
  have h𝒰 : 𝒰' ⊆ 𝒰 := fun U hU => by
    obtain ⟨h1, h2, -⟩ := mem_filter.1 hU
    exact mem_filter.2 ⟨h1, h2⟩
  -- one witness
  have hone : ∀ U ∈ 𝒰', ∀ t ∈ s199cT s U, pr (1 / 2) (fun e =>
      (s199cA s cvB hk c e ∧ s200T s hk hsk e) ∧ s199cEv h U t e) =
      PA * (1 / 2 : ℝ) ^ (U.card * (s199cQ h U t).card) := by
    intro U hU t ht
    obtain ⟨hUp, -, ht0⟩ := mem_filter.1 hU
    have hUW : U ⊆ s199cW0 s := mem_powerset.1 hUp
    unfold s199cEv
    refine s200_pr_copy U _ t (fun u hu r hr => (s199c_mem_T ht hu hr).2) ?_
    refine (s200_AT_dep hk hsk c).mono fun p hp hpUQ => ?_
    obtain ⟨h1, h2⟩ := mem_product.1 hpUQ
    have hu : s ≤ p.1.val := (mem_filter.1 (hUW h1)).2
    have hq : h ≤ p.2.val := (mem_filter.1 h2).2.1
    rcases hp with (((hp | hp) | hp) | hp) | hp
    · have : p.1.val = 0 := hp; omega
    · have : p.1.val < s := hp.2.1; omega
    · have : p.2.val < h := hp.2; omega
    · have : p.1.val < s := hp.2.1; omega
    · have hp1 : p.1 = t0 := hp.1
      exact ht0 (hp1 ▸ h1)
  -- the sum for one `U`
  have hU1 : ∀ U ∈ 𝒰', ∑ t ∈ s199cT s U, PA * (1 / 2 : ℝ) ^ (U.card * (s199cQ h U t).card) ≤
      PA * ((k + 1 : ℝ) ^ U.card * (1 / 2 : ℝ) ^ (U.card * max (s - h) (k - h - 2 * U.card))) := by
    intro U hU
    have hUW : U ⊆ s199cW0 s := mem_powerset.1 (mem_filter.1 hU).1
    calc ∑ t ∈ s199cT s U, PA * (1 / 2 : ℝ) ^ (U.card * (s199cQ h U t).card)
        ≤ ∑ _t ∈ s199cT s U, PA * (1 / 2 : ℝ) ^ (U.card * max (s - h) (k - h - 2 * U.card)) := by
          refine sum_le_sum fun t ht => mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.mul_le_mul_left _ ?_)) hPA
          obtain ⟨h1, h2⟩ := s199c_card_Q hhs hs hUW ht
          exact max_le h1 h2
      _ = (s199cT s U).card * (PA * (1 / 2 : ℝ) ^ (U.card * max (s - h) (k - h - 2 * U.card))) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (k + 1 : ℝ) ^ U.card * (PA * (1 / 2 : ℝ) ^ (U.card *
            max (s - h) (k - h - 2 * U.card))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast s199c_card_T U
      _ = _ := by ring
  -- the sum over the sizes
  let G : ℕ → ℝ := fun u => if 1 ≤ u then
    (k + 1 : ℝ) ^ u * (1 / 2 : ℝ) ^ (u * max (s - h) (k - h - 2 * u)) else 0
  have hsumU : ∑ U ∈ 𝒰, (k + 1 : ℝ) ^ U.card *
      (1 / 2 : ℝ) ^ (U.card * max (s - h) (k - h - 2 * U.card)) ≤ 1 / 31 := by
    have h1 : ∑ U ∈ 𝒰, (k + 1 : ℝ) ^ U.card *
        (1 / 2 : ℝ) ^ (U.card * max (s - h) (k - h - 2 * U.card)) =
        ∑ U ∈ (s199cW0 (k := k) s).powerset, G U.card := by
      rw [sum_filter]
      refine sum_congr rfl fun U _ => ?_
      simp only [G, Nat.one_le_iff_ne_zero, ne_eq, card_eq_zero, ← not_nonempty_iff_eq_empty,
        not_not]
    rw [h1, sum_powerset_apply_card, s199c_card_W0]
    have h2 : ∀ u ∈ range (k - s + 1), (k - s).choose u • G u ≤
        if 1 ≤ u then (1 / 32 : ℝ) ^ u else 0 := by
      intro u _
      simp only [G, nsmul_eq_mul]
      split_ifs with hu
      · exact s199c_term hs hC1 hC2 hu _ (le_max_left _ _) (le_max_right _ _)
      · simp
    refine (sum_le_sum h2).trans ?_
    have h3 : ∑ u ∈ range (k - s + 1), (if 1 ≤ u then (1 / 32 : ℝ) ^ u else 0) =
        ∑ u ∈ range (k - s + 1), (1 / 32 : ℝ) ^ u - 1 := by
      rw [sum_range_succ', sum_range_succ']
      simp
    rw [h3, geom_sum_eq (by norm_num)]
    have : (0 : ℝ) ≤ (1 / 32) ^ (k - s + 1) := by positivity
    rw [div_sub_one (by norm_num)]
    rw [div_le_iff_of_neg (by norm_num)]
    nlinarith
  have hsub : ∑ U ∈ 𝒰', (k + 1 : ℝ) ^ U.card *
      (1 / 2 : ℝ) ^ (U.card * max (s - h) (k - h - 2 * U.card)) ≤ 1 / 31 :=
    le_trans (sum_le_sum_of_subset_of_nonneg h𝒰 fun _ _ _ => by positivity) hsumU
  calc pr (1 / 2) (fun e => (s199cA s cvB hk c e ∧ s200T s hk hsk e) ∧ s200Wit s h hsk e)
      ≤ pr (1 / 2) (fun e => ∃ U ∈ 𝒰', ∃ t ∈ s199cT s U,
          (s199cA s cvB hk c e ∧ s200T s hk hsk e) ∧ s199cEv h U t e) :=
        pr_mono hp hp1 fun e ⟨he, U, hU, t, ht, hev⟩ => ⟨U, hU, t, ht, he, hev⟩
    _ ≤ ∑ U ∈ 𝒰', pr (1 / 2) (fun e => ∃ t ∈ s199cT s U,
          (s199cA s cvB hk c e ∧ s200T s hk hsk e) ∧ s199cEv h U t e) :=
        pr_exists_le hp hp1 _ _
    _ ≤ ∑ U ∈ 𝒰', ∑ t ∈ s199cT s U, PA * (1 / 2 : ℝ) ^ (U.card * (s199cQ h U t).card) := by
        refine sum_le_sum fun U hU => (pr_exists_le hp hp1 _ _).trans (le_of_eq ?_)
        exact sum_congr rfl fun t ht => hone U hU t ht
    _ ≤ ∑ U ∈ 𝒰', PA * ((k + 1 : ℝ) ^ U.card *
          (1 / 2 : ℝ) ^ (U.card * max (s - h) (k - h - 2 * U.card))) := sum_le_sum hU1
    _ = PA * ∑ U ∈ 𝒰', (k + 1 : ℝ) ^ U.card *
          (1 / 2 : ℝ) ^ (U.card * max (s - h) (k - h - 2 * U.card)) := by rw [mul_sum]
    _ ≤ PA * (1 / 31) := mul_le_mul_of_nonneg_left hsub hPA
    _ = 1 / 31 * PA := mul_comm _ _

/-- **The witnesses, averaged, with (T)**:
`pr(Ω ∧ T ∧ G(conf) ∧ some witness with t ∉ U) ≤ pr(Ω ∧ T)/31`. -/
theorem s200_pr_wit_avg (hk : h ≤ k) (hhs : h < s) (hs : s ≤ k) (hsk : s < k)
    (hC1 : ∀ u, 8 * u ≤ k → 32 * k * (k + 1) * 2 ^ h * 4 ^ u ≤ 2 ^ k)
    (hC2 : 2 ^ 13 * (k + 1) ≤ 2 ^ (s - h)) (G : (Fin k → Fin h → Bool) → Prop) :
    pr (1 / 2) (fun e => (s199cΩ s cvB hk e ∧ s200T s hk hsk e) ∧ G (s199cConf s hk e) ∧
      s200Wit s h hsk e) ≤
      1 / 31 * pr (1 / 2) (fun e => s199cΩ s cvB hk e ∧ s200T s hk hsk e) :=
  s200_cond_bound hk hsk G _ (by norm_num) fun c _ => s200_pr_wit hk hhs hs hsk hC1 hC2 c

end Modal
