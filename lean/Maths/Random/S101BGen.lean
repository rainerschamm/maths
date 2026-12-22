import Maths.Random.S100T101
import Maths.Random.S041Seeds
import Maths.Random.S200Asym

/-!
# Lemma 101(a), (c): the extension steps and the count, for one `n` (file `S101BGen`)

Statement file `101-three-joins-present.md`; monograph chapter 7 (`st:101`).

For a set `U`, the candidates are the `k`-subsets `S` of `V \ U`.

* `s101b_count`: if `Pr(S independent, not good) ≤ ε q^{k²}` for every candidate, then the number
  of independent good candidates is at most `M/4` (`M = C(|V \ U|, k) q^{k²}`, the expected
  number of independent candidates) with probability at most `Pr(I^U ≤ M/2) + 4ε`
  (Markov for the bad candidates; `I^U` the number of independent candidates).
  `s101b_count_ex`: so an event that every independent good candidate implies fails with at most
  that probability.
* **Frame 5** (`pattern2 5`: `y₁ = some 0`, `y₂ = some 1`; absent `y₁ → y₂` and the loop at
  `y₂`). Good (`s101bG5`): the class `C = Z(S) \ S` has between `m₁` and `m₂` points, is
  disjoint from `U`, and every point sends an arrow into it. `s101b_ext5` (**the extension
  step**): `Pr(S independent, not good) ≤ (ε_C + |U| q^k + n q^{m₁}) q^{k²}` (`ε_C` the
  Chebyshev bound `s055epsC` for the size of the class). `s101b_eqs5`, `s101b_H5`: an
  independent good `S` gives the set equations of frame 5 for `(C, S)`, and `H^β_U`.
* **Frame 221**. Good (`s101bG221`): the conditions of Lemma 31 (`s055Good`), the class has
  between `m₁` and `m₂` points, `C` and `Q = Z(C)` are disjoint from `U`, and
  `|Q| ≤ (3/2) n q^{m₁}`. `s101b_ext221`: `Pr(S independent, not good) ≤
  (ε_C + |U| q^k + ε_2 + |U| q^{m₁}) q^{k²}` (the five steps of Lemma 34, `s055eps2`, and the
  two further exceptional events of the book). `s101b_H221`: an independent good `S` gives
  `H^β_U` for frame 221.
-/

namespace Modal

open Modal.Random Finset Filter Topology Real

set_option linter.style.openClassical false

open scoped Classical

variable {n : ℕ} {p : ℝ}

/-! ## The count -/

/-- **The count of good independent candidates.** -/
theorem s101b_count (hp : 0 ≤ p) (hp1 : p ≤ 1) (W : Finset (Fin n)) (k : ℕ)
    (G : Finset (Fin n) → (Fin n × Fin n → Bool) → Prop) {ε : ℝ}
    (hM : 0 < (W.card.choose k : ℝ) * (1 - p) ^ (k ^ 2))
    (hbad : ∀ S ∈ W.powersetCard k,
      pr p (fun x => s055Ind S x ∧ ¬ G S x) ≤ ε * (1 - p) ^ (k ^ 2)) :
    pr p (fun x => (((W.powersetCard k).filter fun S => s055Ind S x ∧ G S x).card : ℝ) ≤
        (W.card.choose k : ℝ) * (1 - p) ^ (k ^ 2) / 4) ≤
      pr p (fun x => S041.IW W k x ≤ (W.card.choose k : ℝ) * (1 - p) ^ (k ^ 2) / 2) +
        4 * ε := by
  set M := (W.card.choose k : ℝ) * (1 - p) ^ (k ^ 2) with hMdef
  have hIW : ∀ x, S041.IW W k x =
      (((W.powersetCard k).filter fun S => s055Ind S x ∧ G S x).card : ℝ) +
      (((W.powersetCard k).filter fun S => s055Ind S x ∧ ¬ G S x).card : ℝ) := by
    intro x
    have h := Finset.card_filter_add_card_filter_not
      (s := (W.powersetCard k).filter fun S => s055Ind S x) (fun S => G S x)
    rw [Finset.filter_filter, Finset.filter_filter] at h
    unfold S041.IW
    rw [Finset.sum_boole, ← Nat.cast_add, h]
  have hcover : ∀ x, (((W.powersetCard k).filter fun S => s055Ind S x ∧ G S x).card : ℝ) ≤
      M / 4 → S041.IW W k x ≤ M / 2 ∨
      (True ∧ M / 4 ≤ (((W.powersetCard k).filter fun S => s055Ind S x ∧ ¬ G S x).card : ℝ)) := by
    intro x h
    by_contra hcon
    simp only [not_or, true_and, not_le] at hcon
    have := hIW x
    linarith [hcon.1, hcon.2]
  refine (pr_mono hp hp1 hcover).trans ((pr_or_le hp hp1 _ _).trans (add_le_add le_rfl ?_))
  have hex : ex p (fun x => (((W.powersetCard k).filter
      fun S => s055Ind S x ∧ ¬ G S x).card : ℝ)) =
      ∑ S ∈ W.powersetCard k, pr p (fun x => s055Ind S x ∧ ¬ G S x) := by
    rw [← s100_ex_count]
    congr 1
    funext x
    rw [Finset.sum_boole]
  have hmark := s100_markov hp hp1 (fun x => (((W.powersetCard k).filter
      fun S => s055Ind S x ∧ ¬ G S x).card : ℝ)) (fun x => Nat.cast_nonneg _)
      (t := M / 4) (by positivity)
  refine (pr_mono hp hp1 fun x hx => hx.2).trans (hmark.trans ?_)
  rw [hex, div_le_iff₀ (by positivity)]
  have hsum : ∑ S ∈ W.powersetCard k, pr p (fun x => s055Ind S x ∧ ¬ G S x) ≤
      ∑ _S ∈ W.powersetCard k, ε * (1 - p) ^ (k ^ 2) :=
    Finset.sum_le_sum fun S hS => hbad S hS
  refine hsum.trans (le_of_eq ?_)
  rw [Finset.sum_const, card_powersetCard, nsmul_eq_mul, hMdef]
  ring

/-- An event implied by every good independent candidate fails with small probability. -/
theorem s101b_count_ex (hp : 0 ≤ p) (hp1 : p ≤ 1) (W : Finset (Fin n)) (k : ℕ)
    (G : Finset (Fin n) → (Fin n × Fin n → Bool) → Prop) {ε : ℝ}
    (hM : 0 < (W.card.choose k : ℝ) * (1 - p) ^ (k ^ 2))
    (hbad : ∀ S ∈ W.powersetCard k,
      pr p (fun x => s055Ind S x ∧ ¬ G S x) ≤ ε * (1 - p) ^ (k ^ 2))
    (H : (Fin n × Fin n → Bool) → Prop)
    (hH : ∀ S ∈ W.powersetCard k, ∀ x, s055Ind S x → G S x → H x) :
    pr p (fun x => ¬ H x) ≤
      pr p (fun x => S041.IW W k x ≤ (W.card.choose k : ℝ) * (1 - p) ^ (k ^ 2) / 2) +
        4 * ε := by
  refine (pr_mono hp hp1 fun x hx => ?_).trans (s101b_count hp hp1 W k G hM hbad)
  have h0 : ((W.powersetCard k).filter fun S => s055Ind S x ∧ G S x) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    exact fun S hS h => hx (hH S hS x h.1 h.2)
  rw [h0, Finset.card_empty, Nat.cast_zero]
  positivity

/-! ## Dependence on rows -/

lemma s101b_dep_ind (S : Finset (Fin n)) :
    Random.DependsOn (s055Ind S) {i : Fin n × Fin n | i.1 ∈ S ∧ i.2 ∈ S} := fun x y h => by
  unfold s055Ind
  exact forall₂_congr fun u hu => forall₂_congr fun v hv => by rw [h (u, v) ⟨hu, hv⟩]

/-- `S` independent and a point of `U` sends no arrow into `S`. -/
lemma s101b_pr_ind_U (hp : 0 ≤ p) (hp1 : p ≤ 1) (U S : Finset (Fin n)) (hSU : Disjoint S U) :
    pr p (fun x => s055Ind S x ∧ ∃ u ∈ U, ¬ s055Sees x u S) ≤
      (1 - p) ^ (S.card ^ 2) * (U.card * (1 - p) ^ S.card) := by
  have hdep : Random.DependsOn (fun x : Fin n × Fin n → Bool => ∃ u ∈ U, ¬ s055Sees x u S)
      {i : Fin n × Fin n | i.1 ∈ U ∧ i.2 ∈ S} := fun x y h =>
    exists_congr fun u => and_congr_right fun hu => not_congr
      (exists_congr fun v => and_congr_right fun hv => by rw [h (u, v) ⟨hu, hv⟩])
  have hdisj : Disjoint {i : Fin n × Fin n | i.1 ∈ S ∧ i.2 ∈ S}
      {i : Fin n × Fin n | i.1 ∈ U ∧ i.2 ∈ S} :=
    Set.disjoint_left.2 fun i h1 h2 => Finset.disjoint_left.1 hSU h1.1 h2.1
  rw [pr_and (s101b_dep_ind S) hdep hdisj, s055_pr_ind]
  exact mul_le_mul_of_nonneg_left (s055_pr_exists_noSee hp hp1 U S)
    (pow_nonneg (by linarith) _)

/-! ## Frame 5 -/

/-- The good candidates for frame 5. -/
def s101bG5 (U : Finset (Fin n)) (m₁ m₂ : ℕ) (S : Finset (Fin n))
    (x : Fin n × Fin n → Bool) : Prop :=
  (m₁ ≤ (s055cls x S).card ∧ (s055cls x S).card ≤ m₂) ∧ Disjoint (s055cls x S) U ∧
    ∀ w, s055Sees x w (s055cls x S)

/-- **The extension step for frame 5.** -/
theorem s101b_ext5 (hp : 0 ≤ p) (hp1 : p ≤ 1) (U S : Finset (Fin n)) (hSU : Disjoint S U)
    (m₁ m₂ : ℕ) (h1 : (m₁ : ℝ) < (n - S.card) * (1 - p) ^ S.card)
    (h2 : (n - S.card) * (1 - p) ^ S.card < m₂) :
    pr p (fun x => s055Ind S x ∧ ¬ s101bG5 U m₁ m₂ S x) ≤
      (s055epsC p n S.card m₁ m₂ + U.card * (1 - p) ^ S.card + n * (1 - p) ^ m₁) *
        (1 - p) ^ (S.card ^ 2) := by
  have hq0 : 0 ≤ 1 - p := by linarith
  have hcover : ∀ x, s055Ind S x ∧ ¬ s101bG5 U m₁ m₂ S x →
      ((s055Ind S x ∧ ¬ (m₁ ≤ (s055cls x S).card ∧ (s055cls x S).card ≤ m₂)) ∨
        (s055Ind S x ∧ ∃ u ∈ U, ¬ s055Sees x u S)) ∨
      (s055Ind S x ∧ (fun a : Finset (Fin n) => Disjoint a S ∧ m₁ ≤ a.card) (s055cls x S) ∧
        (fun (a : Finset (Fin n)) (x : Fin n × Fin n → Bool) =>
          ∃ w ∈ (univ : Finset (Fin n)), ¬ s055Sees x w a) (s055cls x S) x) := by
    rintro x ⟨hind, hG⟩
    by_cases hr : m₁ ≤ (s055cls x S).card ∧ (s055cls x S).card ≤ m₂
    · by_cases hU : Disjoint (s055cls x S) U
      · refine Or.inr ⟨hind, ⟨?_, hr.1⟩, ?_⟩
        · exact Finset.disjoint_left.2 fun u hu huS => (s055_mem_cls.1 hu).2 huS
        · by_contra hno
          push Not at hno
          exact hG ⟨hr, hU, fun w => hno w (mem_univ _)⟩
      · obtain ⟨u, hu, huU⟩ := Finset.not_disjoint_iff.1 hU
        refine Or.inl (Or.inr ⟨hind, u, huU, ?_⟩)
        exact s055_not_sees_iff.2 (s055_mem_Z.1 (s055_mem_cls.1 hu).1)
    · exact Or.inl (Or.inl ⟨hind, hr⟩)
  refine (pr_mono hp hp1 hcover).trans ((pr_or_le hp hp1 _ _).trans ?_)
  have b1 := s055_pr_ind_range hp hp1 S m₁ m₂ h1 h2
  have b2 := s101b_pr_ind_U hp hp1 U S hSU
  have b3 := s055_pr_condition_mul hp hp1 (K := ({i | i.2 ∈ S} : Set (Fin n × Fin n)))
    (s055Ind S) (s055_dep_ind S) (fun x => s055cls x S) (fun x y h => s055_dep_cls S h)
    (fun a : Finset (Fin n) => Disjoint a S ∧ m₁ ≤ a.card)
    (fun (a : Finset (Fin n)) (x : Fin n × Fin n → Bool) =>
      ∃ w ∈ (univ : Finset (Fin n)), ¬ s055Sees x w a)
    (fun a ha x y h => exists_congr fun w => and_congr_right fun _ => not_congr
      (s055_dep_sees w a x y fun i hi => h i fun hiS => Finset.disjoint_left.1 ha.1 hi hiS))
    (ε := n * (1 - p) ^ m₁) (by positivity)
    (fun a ha => by
      refine (s055_pr_exists_noSee hp hp1 univ a).trans ?_
      rw [Finset.card_univ, Fintype.card_fin]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0 (by linarith) ha.2)
        (Nat.cast_nonneg n))
  have b12 := pr_or_le (p := p) hp hp1
    (fun x => s055Ind S x ∧ ¬ (m₁ ≤ (s055cls x S).card ∧ (s055cls x S).card ≤ m₂))
    (fun x => s055Ind S x ∧ ∃ u ∈ U, ¬ s055Sees x u S)
  rw [s055_pr_ind] at b3
  have e : s055epsC p n S.card m₁ m₂ = ((n : ℝ) - S.card) * (1 - p) ^ S.card /
      (((n : ℝ) - S.card) * (1 - p) ^ S.card - m₁) ^ 2 +
      ((n : ℝ) - S.card) * (1 - p) ^ S.card / (m₂ - ((n : ℝ) - S.card) * (1 - p) ^ S.card) ^ 2 :=
    rfl
  rw [e]
  linarith

lemma s101b_frame5_nR (c t : Fin 2) : ¬ pattern2 5 (some c) (some t) ↔ t = 1 := by
  fin_cases c <;> fin_cases t <;> simp +decide [pattern2]

/-- The clusters of frame 5: `y₁ ↦ C`, `y₂ ↦ S`. -/
def s101bP5 (C S : Finset (Fin n)) (t : Fin 2) : Finset (Fin n) := if t = 0 then C else S

/-- The set equations of frame 5 for `(C, S)`: `Z(C) = ∅`, `Z(S) = C ∪ S`. -/
lemma s101b_eqs5 {C S : Finset (Fin n)} {x : Fin n × Fin n → Bool}
    (hZ : ∀ w, (∀ v ∈ S, x (w, v) = false) ↔ w ∈ C ∨ w ∈ S)
    (hsee : ∀ w, ∃ v ∈ C, x (w, v) = true) : s100Eqs (pattern2 5) (s101bP5 C S) x := by
  intro t w
  simp only [s101b_frame5_nR, s100InZ]
  fin_cases t
  · simp only [s101bP5, Fin.zero_eta, Fin.isValue, ↓reduceIte, zero_ne_one, false_and,
      exists_false, iff_false, not_forall]
    obtain ⟨v, hv, hx⟩ := hsee w
    exact ⟨v, hv, by rw [hx]; simp⟩
  · simp only [s101bP5, Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, true_and]
    rw [hZ w]
    constructor
    · rintro (h | h)
      · exact ⟨0, by simpa using h⟩
      · exact ⟨1, by simpa using h⟩
    · rintro ⟨c, hc⟩
      fin_cases c
      · left; simpa using hc
      · right; simpa using hc

lemma s101b_Z_iff {S : Finset (Fin n)} {x : Fin n × Fin n → Bool} (hind : s055Ind S x)
    (w : Fin n) : (∀ v ∈ S, x (w, v) = false) ↔ w ∈ s055cls x S ∨ w ∈ S := by
  rw [s055_mem_cls, s055_mem_Z]
  constructor
  · intro h
    by_cases hw : w ∈ S
    · exact Or.inr hw
    · exact Or.inl ⟨h, hw⟩
  · rintro (h | h)
    · exact h.1
    · exact hind w h

lemma s101b_fam5 {C S : Finset (Fin n)} (hC : C.Nonempty) (hS : S.Nonempty)
    (hd : Disjoint C S) : s100Fam (s101bP5 C S) := by
  refine ⟨fun t => ?_, fun t t' htt => ?_⟩
  · fin_cases t
    · exact hC
    · exact hS
  · fin_cases t <;> fin_cases t'
    · exact absurd rfl htt
    · exact hd
    · exact hd.symm
    · exact absurd rfl htt

/-- An independent good candidate gives `H^β_U` for frame 5. -/
lemma s101b_H5 {U S : Finset (Fin n)} {m₁ m₂ β : ℕ} {x : Fin n × Fin n → Bool}
    (hSU : Disjoint S U) (hS : 1 ≤ S.card) (hm₁ : 1 ≤ m₁) (hβ : S.card + m₂ ≤ β)
    (hind : s055Ind S x) (hG : s101bG5 U m₁ m₂ S x) : s100H (pattern2 5) β U x := by
  obtain ⟨⟨hr1, hr2⟩, hCU, hsee⟩ := hG
  have hd : Disjoint (s055cls x S) S :=
    Finset.disjoint_left.2 fun u hu huS => (s055_mem_cls.1 hu).2 huS
  refine ⟨s101bP5 (s055cls x S) S, s101b_fam5 (card_pos.1 (by omega)) (card_pos.1 (by omega)) hd,
    fun t => ?_, ?_, s101b_eqs5 (s101b_Z_iff hind) hsee⟩
  · fin_cases t
    · exact hCU
    · exact hSU
  · have : univ.biUnion (s101bP5 (s055cls x S) S) ⊆ S ∪ s055cls x S := fun v hv => by
      obtain ⟨t, -, ht⟩ := mem_biUnion.1 hv
      fin_cases t
      · exact mem_union_right _ ht
      · exact mem_union_left _ ht
    exact (card_le_card this).trans ((card_union_le _ _).trans (by omega))

/-! ## Frame 221 -/

/-- The good candidates for frame 221. -/
def s101bG221 (p : ℝ) (U : Finset (Fin n)) (m₁ m₂ : ℕ) (S : Finset (Fin n))
    (x : Fin n × Fin n → Bool) : Prop :=
  s055Good x S ∧ (m₁ ≤ (s055cls x S).card ∧ (s055cls x S).card ≤ m₂) ∧
    Disjoint (s055cls x S) U ∧ Disjoint (s055Z x (s055cls x S)) U ∧
    ((s055Z x (s055cls x S)).card : ℝ) ≤ 3 / 2 * (n * (1 - p) ^ m₁)

/-- Outside the failure event of Lemma 34, `Z(a)` is the pool `Q_a`, of less than `3μ/2`
points. -/
lemma s101b_Z_eq {x : Fin n × Fin n → Bool} {S a : Finset (Fin n)}
    (hF : ¬ s055Fail p S a x) :
    s055Z x a = s055Qa S a x ∧ ((s055Qa S a x).card : ℝ) < 3 / 2 * s055mu p S a := by
  simp only [s055Fail, not_or, not_exists, not_and, not_not] at hF
  obtain ⟨h2, h3, -⟩ := hF
  refine ⟨?_, ?_⟩
  · ext u
    simp only [s055_mem_Z, s055Qa, mem_filter, mem_compl]
    constructor
    · intro hu
      exact ⟨fun hmem => s055_not_sees_iff.2 hu (h2 u hmem), hu⟩
    · exact fun h => h.2
  · have := lt_of_not_ge h3
    rw [abs_lt] at this
    linarith [this.2]

/-- **The extension step for frame 221** (Lemma 34 with the two further exceptional events). -/
theorem s101b_ext221 (hp0 : 0 < p) (hp1 : p < 1) (U S : Finset (Fin n)) (hSU : Disjoint S U)
    (hS : 1 ≤ S.card) (m₁ m₂ : ℕ) (hm₁ : 1 ≤ m₁)
    (h1 : (m₁ : ℝ) < (n - S.card) * (1 - p) ^ S.card)
    (h2 : (n - S.card) * (1 - p) ^ S.card < m₂)
    (hlo : 0 < ((n : ℝ) - S.card - m₂) * (1 - p) ^ m₂) :
    pr p (fun x => s055Ind S x ∧ ¬ s101bG221 p U m₁ m₂ S x) ≤
      (s055epsC p n S.card m₁ m₂ + U.card * (1 - p) ^ S.card +
        (s055eps2 p n S.card m₁ m₂ + U.card * (1 - p) ^ m₁)) * (1 - p) ^ (S.card ^ 2) := by
  have hp := hp0.le
  have hp1' := hp1.le
  have hq0 : 0 < 1 - p := by linarith
  have hSne : S.Nonempty := card_pos.1 (by omega)
  have hcover : ∀ x, s055Ind S x ∧ ¬ s101bG221 p U m₁ m₂ S x →
      ((s055Ind S x ∧ ¬ (m₁ ≤ (s055cls x S).card ∧ (s055cls x S).card ≤ m₂)) ∨
        (s055Ind S x ∧ ∃ u ∈ U, ¬ s055Sees x u S)) ∨
      (s055Ind S x ∧
        (fun a : Finset (Fin n) => Disjoint a S ∧ m₁ ≤ a.card ∧ a.card ≤ m₂) (s055cls x S) ∧
        (fun (a : Finset (Fin n)) (x : Fin n × Fin n → Bool) =>
          s055Fail p S a x ∨ ∃ u ∈ U, ¬ s055Sees x u a) (s055cls x S) x) := by
    rintro x ⟨hind, hG⟩
    by_cases hr : m₁ ≤ (s055cls x S).card ∧ (s055cls x S).card ≤ m₂
    · by_cases hU : Disjoint (s055cls x S) U
      · have hd : Disjoint (s055cls x S) S :=
          Finset.disjoint_left.2 fun u hu huS => (s055_mem_cls.1 hu).2 huS
        refine Or.inr ⟨hind, ⟨hd, hr⟩, ?_⟩
        by_contra hno
        simp only [not_or] at hno
        obtain ⟨hF, hUa⟩ := hno
        obtain ⟨hZ, hcard⟩ := s101b_Z_eq hF
        refine hG ⟨s055_good_of_not_fail hp1' hSne hind rfl (card_pos.1 (by omega)) hF, hr, hU,
          ?_, ?_⟩
        · refine Finset.disjoint_left.2 fun u hu huU => hUa ⟨u, huU, ?_⟩
          exact s055_not_sees_iff.2 (s055_mem_Z.1 hu)
        · rw [hZ]
          have hmu : s055mu p S (s055cls x S) ≤ n * (1 - p) ^ m₁ := by
            unfold s055mu
            refine mul_le_mul ?_ (pow_le_pow_of_le_one hq0.le (by linarith) hr.1)
              (pow_nonneg hq0.le _) (Nat.cast_nonneg n)
            have := Finset.card_le_univ (S ∪ s055cls x S)ᶜ
            rw [Fintype.card_fin] at this
            exact_mod_cast this
          linarith
      · obtain ⟨u, hu, huU⟩ := Finset.not_disjoint_iff.1 hU
        refine Or.inl (Or.inr ⟨hind, u, huU, ?_⟩)
        exact s055_not_sees_iff.2 (s055_mem_Z.1 (s055_mem_cls.1 hu).1)
    · exact Or.inl (Or.inl ⟨hind, hr⟩)
  refine (pr_mono hp hp1' hcover).trans ((pr_or_le hp hp1' _ _).trans ?_)
  have hε2 : 0 ≤ s055eps2 p n S.card m₁ m₂ := by
    unfold s055eps2
    have : 0 < ((n : ℝ) - S.card - m₂) * (1 - p) ^ m₂ := hlo
    have : (0 : ℝ) ≤ S.card + m₂ := by positivity
    positivity
  have b1 := s055_pr_ind_range hp hp1' S m₁ m₂ h1 h2
  have b2 := s101b_pr_ind_U hp hp1' U S hSU
  have b3 := s055_pr_condition_mul hp hp1' (K := ({i | i.2 ∈ S} : Set (Fin n × Fin n)))
    (s055Ind S) (s055_dep_ind S) (fun x => s055cls x S) (fun x y h => s055_dep_cls S h)
    (fun a : Finset (Fin n) => Disjoint a S ∧ m₁ ≤ a.card ∧ a.card ≤ m₂)
    (fun (a : Finset (Fin n)) (x : Fin n × Fin n → Bool) =>
      s055Fail p S a x ∨ ∃ u ∈ U, ¬ s055Sees x u a)
    (fun a ha x y h => or_congr (s055_dep_fail S a ha.1 x y h)
      (exists_congr fun w => and_congr_right fun _ => not_congr
        (s055_dep_sees w a x y fun i hi => h i fun hiS => Finset.disjoint_left.1 ha.1 hi hiS)))
    (ε := s055eps2 p n S.card m₁ m₂ + U.card * (1 - p) ^ m₁)
    (add_nonneg hε2 (by positivity))
    (fun a ha => by
      refine (pr_or_le hp hp1' _ _).trans (add_le_add
        (s055_pr_fail_le_eps2 hp0 hp1 S a m₁ m₂ ha.1 ha.2.1 ha.2.2 hlo) ?_)
      refine (s055_pr_exists_noSee hp hp1' U a).trans ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0.le (by linarith) ha.2.1)
        (Nat.cast_nonneg _))
  have b12 := pr_or_le (p := p) hp hp1'
    (fun x => s055Ind S x ∧ ¬ (m₁ ≤ (s055cls x S).card ∧ (s055cls x S).card ≤ m₂))
    (fun x => s055Ind S x ∧ ∃ u ∈ U, ¬ s055Sees x u S)
  rw [s055_pr_ind] at b3
  have e : s055epsC p n S.card m₁ m₂ = ((n : ℝ) - S.card) * (1 - p) ^ S.card /
      (((n : ℝ) - S.card) * (1 - p) ^ S.card - m₁) ^ 2 +
      ((n : ℝ) - S.card) * (1 - p) ^ S.card / (m₂ - ((n : ℝ) - S.card) * (1 - p) ^ S.card) ^ 2 :=
    rfl
  rw [e]
  linarith

lemma s101b_frame221_nR (c t : Fin 3) :
    ¬ frame221 (some c) (some t) ↔ (c = 0 ∧ t = 1) ∨ (c = 1 ∧ t = 2) ∨ (c = 2 ∧ t = 2) := by
  rw [frame221_iff, not_not]
  simp

/-- The clusters of frame 221: `y₁ ↦ Q = Z(C)`, `y₂ ↦ C`, `y₃ ↦ S`. -/
def s101bP221 (Q C S : Finset (Fin n)) (t : Fin 3) : Finset (Fin n) :=
  if t = 0 then Q else if t = 1 then C else S

/-- An independent good candidate gives `H^β_U` for frame 221. -/
lemma s101b_H221 {U S : Finset (Fin n)} {m₁ m₂ β : ℕ} {x : Fin n × Fin n → Bool}
    (hSU : Disjoint S U)
    (hβ : (S.card : ℝ) + m₂ + 3 / 2 * (n * (1 - p) ^ m₁) ≤ β)
    (hG : s101bG221 p U m₁ m₂ S x) : s100H frame221 β U x := by
  obtain ⟨⟨hSne, hind, hCne, hCC, hQne, hQall, -⟩, ⟨-, hr2⟩, hCU, hQU, hQcard⟩ := hG
  set C := s055cls x S with hCdef
  set Q := s055Z x C with hQdef
  have hCS : Disjoint C S := Finset.disjoint_left.2 fun u hu huS => (s055_mem_cls.1 hu).2 huS
  have hQout : ∀ u ∈ Q, u ∉ S ∧ u ∉ C := by
    intro u hu
    have hno : ¬ s055Sees x u C := s055_not_mem_Z.not.1 (not_not.2 hu)
    exact ⟨fun h => hno (hCC u (mem_union_left _ h)),
      fun h => hno (hCC u (mem_union_right _ h))⟩
  have hQS : Disjoint Q S := Finset.disjoint_left.2 fun u hu => (hQout u hu).1
  have hQC : Disjoint Q C := Finset.disjoint_left.2 fun u hu => (hQout u hu).2
  refine ⟨s101bP221 Q C S, ⟨fun t => ?_, fun t t' htt => ?_⟩, fun t => ?_, ?_, fun t w => ?_⟩
  · fin_cases t
    · exact hQne
    · exact hCne
    · exact hSne
  · fin_cases t <;> fin_cases t'
    · exact absurd rfl htt
    · exact hQC
    · exact hQS
    · exact hQC.symm
    · exact absurd rfl htt
    · exact hCS
    · exact hQS.symm
    · exact hCS.symm
    · exact absurd rfl htt
  · fin_cases t
    · exact hQU
    · exact hCU
    · exact hSU
  · have hsub : univ.biUnion (s101bP221 Q C S) ⊆ S ∪ C ∪ Q := fun v hv => by
      obtain ⟨t, -, ht⟩ := mem_biUnion.1 hv
      fin_cases t
      · exact mem_union_right _ ht
      · exact mem_union_left _ (mem_union_right _ ht)
      · exact mem_union_left _ (mem_union_left _ ht)
    have h1 := (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    have h2 : ((S.card + C.card + Q.card : ℕ) : ℝ) ≤ β := by
      have : (C.card : ℝ) ≤ m₂ := by exact_mod_cast hr2
      push_cast
      linarith
    have h3 : S.card + C.card + Q.card ≤ β := by exact_mod_cast h2
    exact h1.trans h3
  · have hP0 : s101bP221 Q C S 0 = Q := rfl
    have hP1 : s101bP221 Q C S 1 = C := rfl
    have hP2 : s101bP221 Q C S 2 = S := rfl
    have hQmem : ∀ w, w ∈ Q ↔ ∀ v ∈ C, x (w, v) = false := fun w => s055_mem_Z
    -- `Z(Q) = ∅`
    have e0 : s100InZ x (s101bP221 Q C S 0) w ↔
        ∃ c, ¬ frame221 (some c) (some 0) ∧ w ∈ s101bP221 Q C S c := by
      simp only [s101b_frame221_nR, s100InZ]
      rw [hP0]
      constructor
      · intro hz
        obtain ⟨v, hv, hx⟩ := hQall w
        rw [hz v hv] at hx; exact absurd hx (by simp)
      · rintro ⟨c, hc, -⟩
        exact absurd hc (by simp)
    -- `Z(C) = Q`
    have e1 : s100InZ x (s101bP221 Q C S 1) w ↔
        ∃ c, ¬ frame221 (some c) (some 1) ∧ w ∈ s101bP221 Q C S c := by
      simp only [s101b_frame221_nR, s100InZ]
      rw [hP1, ← hQmem]
      constructor
      · intro h
        exact ⟨0, by simp, by rw [hP0]; exact h⟩
      · rintro ⟨c, hc, hw⟩
        have hc0 : c = 0 := by simpa using hc
        rw [hc0, hP0] at hw; exact hw
    -- `Z(S) = C ∪ S`
    have e2 : s100InZ x (s101bP221 Q C S 2) w ↔
        ∃ c, ¬ frame221 (some c) (some 2) ∧ w ∈ s101bP221 Q C S c := by
      simp only [s101b_frame221_nR, s100InZ]
      rw [hP2, s101b_Z_iff hind w]
      constructor
      · rintro (h | h)
        · exact ⟨1, by simp, by rw [hP1]; exact h⟩
        · exact ⟨2, by simp, by rw [hP2]; exact h⟩
      · rintro ⟨c, hc, hw⟩
        have hc' : c = 1 ∨ c = 2 := by simpa using hc
        rcases hc' with rfl | rfl
        · left; rw [hP1] at hw; exact hw
        · right; rw [hP2] at hw; exact hw
    fin_cases t
    · exact e0
    · exact e1
    · exact e2

end Modal
