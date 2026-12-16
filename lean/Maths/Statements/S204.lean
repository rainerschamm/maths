import Maths.Statements.S097
import Maths.Statements.S096
import Maths.Statements.S073

/-!
# S204 (monograph Proposition 3.6): formulae with a first-order frame condition

`P_n(φ)` is the probability that `𝒢_n` validates `φ`; a first-order sentence is a sentence in the
language of one binary relation (`s204FO`: atoms `x_i R x_j`, `x_i = x_j`, `⊥`, `→`, `∀x_i`;
variables `ℕ`; `s204Sentence α`: no free variables; `s204Models R α`).

**(F1), proved here** (`s204_zero_one`): for `0 < p < 1` and every first-order sentence `α`, the
probability that `𝒢_n ⊨ α` tends to `1` if the frames with the extension property satisfy `α` and
to `0` otherwise. Proof: frames with the extension axioms for sets of at most `K` points agree on
the sentences of quantifier depth at most `K` (`s204_agree`, an Ehrenfeucht–Fraïssé style
induction with partial isomorphisms), and `𝒢_n` has these axioms with probability tending to `1`
(`s097_tendsto_not_KExt`). In particular all frames with the extension property agree on every
sentence (`s204_EP_agree`), so "`ℱ^r ⊨ α`" is unambiguous without the uniqueness of `ℱ^r`.

**Statement (S204) and formal versions.** Let `φ` be a modal formula and `α` a first-order
sentence.
* (a) `S204a`: if `ℱ ⊨ φ ⟺ ℱ ⊨ α` for every finite frame `ℱ` (here: every frame on `Fin n`, i.e.
  every `𝒢_n`-configuration), then there is `c ∈ {0, 1}` with `P_n(φ) → c` for every `0 < p < 1`.
* (b) `S204b`: if moreover `ℱ ⊨ φ ⟺ ℱ ⊨ α` for the countable frames with the extension property
  (the Lean stand-in for `ℱ^r`), then for every `0 < p < 1`: `P_n(φ) → 1` iff `φ ∈ ML^r`, and
  `φ ∈ ML^as ⟺ φ ∈ ML^r`, `φ ∈ ML^d ⟺ φ ∈ ML^r`, `φ ∈ ML^as_A ⟺ φ ∈ ML^r` for infinite `A`.
* (c) `S204c`: in particular (b) holds for every formula that defines the first-order condition
  `α` on all frames. **Not formalised:** the Sahlqvist case (Sahlqvist's theorem).
* (d) `S204d_MLas`: no formula of `ML^as \ ML^r` has such a condition; `S204d_chi`: in particular
  not `χ_ℱ` for an absent `ℱ` with a central point. `S204d_nolimit`: a formula without a limiting
  probability at some `p` has no first-order condition on the finite frames;
  `S204d_oscillating`: in particular `χ_ℱ` for an oscillating `ℱ`, and `S204d_four`: for the four
  frames of Corollary 74 (13111, 14139, 15159, 30077, at `p = 1/2`). `S204d_p`: a formula whose
  limits at two values of `p` differ has none. **Not formalised:** the examples of Corollary 94,
  Theorem 147 and frames 215/221 (their oscillation is not in Lean).
-/

namespace Modal

open Modal.Random Finset Filter Topology Formula

/-! ## First-order logic over one binary relation -/

/-- First-order formulae with variables `x_0, x_1, …`. -/
inductive s204FO where
  | rel (i j : ℕ)
  | eq (i j : ℕ)
  | falsum
  | imp (φ ψ : s204FO)
  | all (i : ℕ) (φ : s204FO)

namespace s204FO

/-- Truth under an assignment. -/
def Holds {W : Type*} (R : W → W → Prop) : (ℕ → W) → s204FO → Prop
  | s, rel i j => R (s i) (s j)
  | s, eq i j => s i = s j
  | _, falsum => False
  | s, imp φ ψ => Holds R s φ → Holds R s ψ
  | s, all i φ => ∀ a, Holds R (Function.update s i a) φ

/-- Free variables. -/
def fv : s204FO → Finset ℕ
  | rel i j => {i, j}
  | eq i j => {i, j}
  | falsum => ∅
  | imp φ ψ => fv φ ∪ fv ψ
  | all i φ => (fv φ).erase i

/-- Quantifier depth. -/
def qd : s204FO → ℕ
  | imp φ ψ => max (qd φ) (qd ψ)
  | all _ φ => qd φ + 1
  | _ => 0

end s204FO

open s204FO

/-- A sentence: no free variables. -/
def s204Sentence (α : s204FO) : Prop := α.fv = ∅

/-- A frame satisfies a sentence (under every assignment). -/
def s204Models {W : Type*} (R : W → W → Prop) (α : s204FO) : Prop := ∀ s : ℕ → W, Holds R s α

section agree

variable {W W' : Type*} {R : W → W → Prop} {R' : W' → W' → Prop}

/-- A partial isomorphism on the variables `X`. -/
def s204PI (R : W → W → Prop) (R' : W' → W' → Prop) (X : Finset ℕ) (s : ℕ → W) (s' : ℕ → W') :
    Prop :=
  ∀ x ∈ X, ∀ y ∈ X, (s x = s y ↔ s' x = s' y) ∧ (R (s x) (s y) ↔ R' (s' x) (s' y))

lemma s204PI.symm {X : Finset ℕ} {s : ℕ → W} {s' : ℕ → W'} (h : s204PI R R' X s s') :
    s204PI R' R X s' s := fun x hx y hy => ⟨(h x hx y hy).1.symm, (h x hx y hy).2.symm⟩

/-- **The forth step.** -/
lemma s204_forth {K : ℕ} (hB : s097KExt K R') {X : Finset ℕ} (hX : X.card ≤ K) {s : ℕ → W}
    {s' : ℕ → W'} (h : s204PI R R' X s s') (i : ℕ) (a : W) :
    ∃ b, s204PI R R' (insert i X) (Function.update s i a) (Function.update s' i b) := by
  classical
  set Y := X.erase i
  have hY : ∀ y ∈ Y, y ≠ i ∧ y ∈ X := fun y hy => ⟨Finset.ne_of_mem_erase hy, mem_of_mem_erase hy⟩
  -- membership in `insert i X`: `i` or a point of `Y`
  have hcases : ∀ x ∈ insert i X, x = i ∨ x ∈ Y := fun x hx => by
    rcases mem_insert.1 hx with rfl | hx
    · exact Or.inl rfl
    · by_cases hxi : x = i
      · exact Or.inl hxi
      · exact Or.inr (mem_erase.2 ⟨hxi, hx⟩)
  -- the requirements on `b`
  suffices H : ∃ b, (∀ y ∈ Y, (a = s y ↔ b = s' y) ∧ (R a (s y) ↔ R' b (s' y)) ∧
      (R (s y) a ↔ R' (s' y) b)) ∧ (R a a ↔ R' b b) by
    obtain ⟨b, hb, hl⟩ := H
    refine ⟨b, fun x hx z hz => ?_⟩
    rcases hcases x hx with rfl | hxY <;> rcases hcases z hz with rfl | hzY
    · simp [hl]
    · have hzi := (hY z hzY).1
      simp only [Function.update_self, Function.update_of_ne hzi]
      exact ⟨(hb z hzY).1, (hb z hzY).2.1⟩
    · have hxi := (hY x hxY).1
      simp only [Function.update_self, Function.update_of_ne hxi]
      exact ⟨by rw [eq_comm, (hb x hxY).1, eq_comm], (hb x hxY).2.2⟩
    · have hxi := (hY x hxY).1
      have hzi := (hY z hzY).1
      simp only [Function.update_of_ne hxi, Function.update_of_ne hzi]
      exact h x (hY x hxY).2 z (hY z hzY).2
  by_cases ha : ∃ y ∈ Y, a = s y
  · obtain ⟨y₀, hy₀, rfl⟩ := ha
    refine ⟨s' y₀, fun y hy => ?_, (h y₀ (hY y₀ hy₀).2 y₀ (hY y₀ hy₀).2).2⟩
    have := h y₀ (hY y₀ hy₀).2 y (hY y hy).2
    exact ⟨this.1, this.2, (h y (hY y hy).2 y₀ (hY y₀ hy₀).2).2⟩
  · push Not at ha
    let U₁ := (Y.filter fun y => R a (s y)).image s'
    let U₃ := (Y.filter fun y => ¬ R a (s y)).image s'
    let U₂ := (Y.filter fun y => R (s y) a).image s'
    let U₄ := (Y.filter fun y => ¬ R (s y) a).image s'
    have hc : ∀ (P : ℕ → Prop) [DecidablePred P], ((Y.filter P).image s').card ≤ K :=
      fun P _ => card_image_le.trans ((card_filter_le _ _).trans
        ((card_le_card (erase_subset i X)).trans hX))
    have hdisj : ∀ (P : ℕ → Prop) [DecidablePred P], (∀ y ∈ Y, ∀ y' ∈ Y, s y = s y' →
        (P y ↔ P y')) → Disjoint ((Y.filter P).image s') ((Y.filter fun y => ¬ P y).image s') := by
      intro P _ hP
      rw [Finset.disjoint_left]
      intro w hw hw'
      simp only [mem_image, mem_filter] at hw hw'
      obtain ⟨y, ⟨hy, hPy⟩, rfl⟩ := hw
      obtain ⟨y', ⟨hy', hPy'⟩, he⟩ := hw'
      have : s y' = s y := (h y' (hY y' hy').2 y (hY y hy).2).1.2 he
      exact hPy' ((hP y' hy' y hy this).2 hPy)
    obtain ⟨b, n1, n2, n3, n4, a1, a2, a3, a4, al⟩ :=
      hB U₁ U₂ U₃ U₄ (hc _) (hc _) (hc _) (hc _)
        (hdisj _ fun y _ y' _ he => by rw [he]) (hdisj _ fun y _ y' _ he => by rw [he])
        (decide (R a a))
    refine ⟨b, fun y hy => ⟨?_, ?_, ?_⟩, by simpa using al.symm⟩
    · constructor
      · intro he; exact absurd he (ha y hy)
      · intro he
        exfalso
        by_cases hr : R a (s y)
        · exact n1 (mem_image.2 ⟨y, mem_filter.2 ⟨hy, hr⟩, he.symm⟩)
        · exact n3 (mem_image.2 ⟨y, mem_filter.2 ⟨hy, hr⟩, he.symm⟩)
    · constructor
      · intro hr; exact a1 _ (mem_image.2 ⟨y, mem_filter.2 ⟨hy, hr⟩, rfl⟩)
      · intro hr
        by_contra hn
        exact a3 _ (mem_image.2 ⟨y, mem_filter.2 ⟨hy, hn⟩, rfl⟩) hr
    · constructor
      · intro hr; exact a2 _ (mem_image.2 ⟨y, mem_filter.2 ⟨hy, hr⟩, rfl⟩)
      · intro hr
        by_contra hn
        exact a4 _ (mem_image.2 ⟨y, mem_filter.2 ⟨hy, hn⟩, rfl⟩) hr

/-- **Agreement.** Two frames with the extension axioms for sets of at most `K` points agree on a
formula `φ` under assignments that are partially isomorphic on `X ⊇ fv φ`, when
`|X| + qd φ ≤ K`. -/
lemma s204_agree {K : ℕ} (hA : s097KExt K R) (hB : s097KExt K R') (φ : s204FO) :
    ∀ (X : Finset ℕ), φ.fv ⊆ X → X.card + φ.qd ≤ K → ∀ (s : ℕ → W) (s' : ℕ → W'),
      s204PI R R' X s s' → (Holds R s φ ↔ Holds R' s' φ) := by
  induction φ with
  | rel i j =>
    intro X hX _ s s' h
    have hi : i ∈ X := hX (by simp [fv])
    have hj : j ∈ X := hX (by simp [fv])
    exact (h i hi j hj).2
  | eq i j =>
    intro X hX _ s s' h
    have hi : i ∈ X := hX (by simp [fv])
    have hj : j ∈ X := hX (by simp [fv])
    exact (h i hi j hj).1
  | falsum => intro _ _ _ _ _ _; exact Iff.rfl
  | imp φ ψ ih1 ih2 =>
    intro X hX hK s s' h
    simp only [fv, union_subset_iff] at hX
    simp only [qd] at hK
    simp only [Holds]
    rw [ih1 X hX.1 (by omega) s s' h, ih2 X hX.2 (by omega) s s' h]
  | all i φ ih =>
    intro X hX hK s s' h
    simp only [fv] at hX
    simp only [qd] at hK
    have hX' : φ.fv ⊆ insert i X := fun x hx => by
      by_cases hxi : x = i
      · exact hxi ▸ mem_insert_self _ _
      · exact mem_insert_of_mem (hX (mem_erase.2 ⟨hxi, hx⟩))
    have hK' : (insert i X).card + φ.qd ≤ K := by have := card_insert_le i X; omega
    have hXK : X.card ≤ K := by omega
    simp only [Holds]
    constructor
    · intro H b
      obtain ⟨a, ha⟩ := s204_forth hA hXK h.symm i b
      exact (ih _ hX' hK' _ _ ha.symm).1 (H a)
    · intro H a
      obtain ⟨b, hb⟩ := s204_forth hB hXK h i a
      exact (ih _ hX' hK' _ _ hb).2 (H b)

lemma s204KExt_nonempty {K : ℕ} (h : s097KExt K R) : Nonempty W := by
  obtain ⟨z, -⟩ := h ∅ ∅ ∅ ∅ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) true
  exact ⟨z⟩

/-- Two frames with the extension axioms for sets of at most `qd α` points agree on the sentence
`α`. -/
theorem s204_agree_sentence {α : s204FO} (hα : s204Sentence α) {K : ℕ} (hK : α.qd ≤ K)
    (hA : s097KExt K R) (hB : s097KExt K R') : s204Models R α ↔ s204Models R' α := by
  have hne := s204KExt_nonempty hA
  have hne' := s204KExt_nonempty hB
  have key : ∀ (s : ℕ → W) (s' : ℕ → W'), Holds R s α ↔ Holds R' s' α := fun s s' =>
    s204_agree hA hB α ∅ (by rw [hα]) (by simpa using hK) s s' (by simp [s204PI])
  obtain ⟨w⟩ := hne
  obtain ⟨w'⟩ := hne'
  constructor
  · intro h s'; exact (key (fun _ => w) s').1 (h _)
  · intro h s; exact (key s (fun _ => w')).2 (h _)

/-- All frames with the extension property agree on every sentence. -/
theorem s204_EP_agree {α : s204FO} (hα : s204Sentence α) (hA : ExtensionProperty R)
    (hB : ExtensionProperty R') : s204Models R α ↔ s204Models R' α :=
  s204_agree_sentence hα le_rfl (hA.s097KExt _) (hB.s097KExt _)

end agree

/-! ## (F1): the zero-one law for first-order sentences -/

/-- A fixed countable frame with the extension property (`ℱ^r`). -/
noncomputable def s204H : ℕ → ℕ → Prop :=
  (exists_extension_mapsOnto (S := Unit) (RF := fun _ _ => True) (x := ())
    ⟨trivial, fun _ => ⟨trivial, trivial⟩⟩).choose

lemma s204H_ep : ExtensionProperty s204H :=
  (exists_extension_mapsOnto (S := Unit) (RF := fun _ _ => True) (x := ())
    ⟨trivial, fun _ => ⟨trivial, trivial⟩⟩).choose_spec.1

open Classical in
/-- **(F1)**: for `0 < p < 1` and a sentence `α`, `Pr(𝒢_n ⊨ α) → 1` if `ℱ^r ⊨ α` and `→ 0`
otherwise. -/
theorem s204_zero_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {α : s204FO} (hα : s204Sentence α) :
    Tendsto (fun n => prob p (fun E : Config n => s204Models (rel E) α)) atTop
      (𝓝 (if s204Models s204H α then 1 else 0)) := by
  have ht := s097_tendsto_not_KExt hp0 hp1 α.qd
  have hagree : ∀ n (E : Config n), s097KExt α.qd (rel E) →
      (s204Models (rel E) α ↔ s204Models s204H α) := fun n E hE =>
    s204_agree_sentence hα le_rfl hE (s204H_ep.s097KExt _)
  split_ifs with hH
  · -- `Pr(⊨ α) ≥ 1 - Pr(¬ KExt)`
    have hlow : ∀ n, 1 - prob p (fun E : Config n => ¬ s097KExt α.qd (rel E)) ≤
        prob p (fun E : Config n => s204Models (rel E) α) := fun n => by
      have hs := prob_add_not (p := p) (fun E : Config n => s097KExt α.qd (rel E))
      have : prob p (fun E : Config n => s097KExt α.qd (rel E)) ≤
          prob p (fun E : Config n => s204Models (rel E) α) :=
        prob_mono hp0.le hp1.le fun E hE => (hagree n E hE).2 hH
      linarith
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ht) tendsto_const_nhds hlow
      (fun n => prob_le_one hp0.le hp1.le _)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun n => prob_nonneg hp0.le hp1.le _) fun n => prob_mono hp0.le hp1.le fun E hE hK => ?_
    exact hH ((hagree n E hK).1 hE)

/-! ## Proposition 204 -/

section prop

variable {β : Type*}

lemma s204_Pn_eq {φ : Formula β} {α : s204FO}
    (hfin : ∀ n (E : Config n), ValidOn (rel E) φ ↔ s204Models (rel E) α) (p : ℝ) (n : ℕ) :
    Pn p n φ = prob p (fun E : Config n => s204Models (rel E) α) := by
  unfold Pn; congr 1; funext E; exact propext (hfin n E)

open Classical in
/-- **S204(a)**: a formula with a first-order condition on the finite frames has the limit `0` or
`1`, the same for every `0 < p < 1`. -/
theorem S204a (φ : Formula β) {α : s204FO} (hα : s204Sentence α)
    (hfin : ∀ n (E : Config n), ValidOn (rel E) φ ↔ s204Models (rel E) α) :
    ∃ c : ℝ, (c = 0 ∨ c = 1) ∧
      ∀ p : ℝ, 0 < p → p < 1 → Tendsto (fun n => Pn p n φ) atTop (𝓝 c) := by
  refine ⟨if s204Models s204H α then 1 else 0, by split_ifs <;> simp, fun p hp0 hp1 => ?_⟩
  have := s204_zero_one hp0 hp1 hα
  simp only [s204_Pn_eq hfin p]
  exact this

lemma s204_atTop_inf_neBot {A : Set ℕ} (hA : A.Infinite) : (atTop ⊓ 𝓟 A).NeBot := by
  rw [← frequently_iff_neBot]
  exact Nat.frequently_atTop_iff_infinite.2 hA

lemma s204_densityFilter_neBot : densityFilter.NeBot := by
  rw [neBot_iff]
  intro h
  have h0 : (∅ : Set ℕ) ∈ densityFilter := by rw [h]; exact Filter.mem_bot
  rw [mem_densityFilter, Set.compl_empty] at h0
  have h1 : ∀ n : ℕ, 1 ≤ n → densityFrac Set.univ n = 1 := fun n hn => by
    unfold densityFrac
    have : (Set.univ ∩ Set.Iio n : Set ℕ) = ↑(Finset.range n) := by ext; simp
    rw [this, Set.ncard_coe_finset, Finset.card_range]
    have : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    field_simp
  have h2 : Tendsto (densityFrac Set.univ) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' (by filter_upwards [eventually_ge_atTop 1] with n hn using
      (h1 n hn).symm)
  have := tendsto_nhds_unique h0 h2
  norm_num at this

/-- **S204(b)**: with the condition also on the frames with the extension property, `P_n(φ) → 1`
iff `φ ∈ ML^r`, and `ML^as`, `ML^d`, `ML^as_A` (`A` infinite) contain `φ` iff `ML^r` does. -/
theorem S204b (φ : Formula β) {α : s204FO} (hα : s204Sentence α)
    (hfin : ∀ n (E : Config n), ValidOn (rel E) φ ↔ s204Models (rel E) α)
    (hEP : ∀ (W : Type) (R : W → W → Prop), Countable W → ExtensionProperty R →
      (ValidOn R φ ↔ s204Models R α))
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (Tendsto (fun n => Pn p n φ) atTop (𝓝 1) ↔ φ ∈ MLr β) ∧ (φ ∈ MLas p β ↔ φ ∈ MLr β) ∧
      (φ ∈ MLd p β ↔ φ ∈ MLr β) ∧ ∀ A : Set ℕ, A.Infinite → (φ ∈ MLasA p A β ↔ φ ∈ MLr β) := by
  classical
  have hr : φ ∈ MLr β ↔ s204Models s204H α := by
    constructor
    · intro h; exact (hEP ℕ s204H inferInstance s204H_ep).1 (h ℕ s204H inferInstance s204H_ep)
    · intro h W R hW hR
      exact (hEP W R hW hR).2 ((s204_EP_agree hα hR s204H_ep).2 h)
  have hlim := s204_zero_one hp0 hp1 hα
  simp only [← s204_Pn_eq hfin p] at hlim
  by_cases hH : s204Models s204H α
  · simp only [hH, ↓reduceIte] at hlim
    have hm : φ ∈ MLas p β := hlim
    have hrr : φ ∈ MLr β := hr.2 hH
    exact ⟨⟨fun _ => hrr, fun _ => hlim⟩, ⟨fun _ => hrr, fun _ => hm⟩,
      ⟨fun _ => hrr, fun _ => MLas_subset_MLd hp0.le hp1.le hm⟩,
      fun A _ => ⟨fun _ => hrr, fun _ => MLas_subset_MLasA A hm⟩⟩
  · simp only [hH, ↓reduceIte] at hlim
    have hnr : φ ∉ MLr β := fun h => hH (hr.1 h)
    have no1 : ∀ L : Filter ℕ, L.NeBot → L ≤ atTop → ¬ Tendsto (fun n => Pn p n φ) L (𝓝 1) :=
      fun L _ hL h => by
        have := tendsto_nhds_unique h (hlim.mono_left hL)
        norm_num at this
    refine ⟨⟨fun h => absurd h (no1 atTop inferInstance le_rfl), fun h => absurd h hnr⟩,
      ⟨fun h => absurd h (no1 atTop inferInstance le_rfl), fun h => absurd h hnr⟩,
      ⟨fun h => ?_, fun h => absurd h hnr⟩, fun A hA => ⟨fun h => ?_, fun h => absurd h hnr⟩⟩
    · rw [MLd_eq hp0.le hp1.le] at h
      exact absurd h (@no1 densityFilter s204_densityFilter_neBot densityFilter_le_atTop)
    · exact absurd h (@no1 _ (s204_atTop_inf_neBot hA) inf_le_left)

/-- **S204(c)**: (b) holds for every formula that defines a first-order condition on all frames.
-/
theorem S204c (φ : Formula β) {α : s204FO} (hα : s204Sentence α)
    (hall : ∀ (W : Type) (R : W → W → Prop), ValidOn R φ ↔ s204Models R α)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (Tendsto (fun n => Pn p n φ) atTop (𝓝 1) ↔ φ ∈ MLr β) ∧ (φ ∈ MLas p β ↔ φ ∈ MLr β) ∧
      (φ ∈ MLd p β ↔ φ ∈ MLr β) ∧ ∀ A : Set ℕ, A.Infinite → (φ ∈ MLasA p A β ↔ φ ∈ MLr β) :=
  S204b φ hα (fun _ _ => hall _ _) (fun W R _ _ => hall W R) hp0 hp1

/-- A first-order frame condition on the finite frames and on the frames with the extension
property. -/
def s204FOCond (φ : Formula β) : Prop :=
  ∃ α : s204FO, s204Sentence α ∧ (∀ n (E : Config n), ValidOn (rel E) φ ↔ s204Models (rel E) α) ∧
    ∀ (W : Type) (R : W → W → Prop), Countable W → ExtensionProperty R →
      (ValidOn R φ ↔ s204Models R α)

/-- A first-order frame condition on the finite frames. -/
def s204FOCondFin (φ : Formula β) : Prop :=
  ∃ α : s204FO, s204Sentence α ∧ ∀ n (E : Config n), ValidOn (rel E) φ ↔ s204Models (rel E) α

/-- **S204(d)**, first item: no formula of `ML^as \ ML^r` has a first-order condition on the finite
frames together with `ℱ^r`. -/
theorem S204d_MLas {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {φ : Formula β} (h1 : φ ∈ MLas p β)
    (h2 : φ ∉ MLr β) : ¬ s204FOCond φ := by
  rintro ⟨α, hα, hfin, hEP⟩
  exact h2 ((S204b φ hα hfin hEP hp0 hp1).2.1.1 h1)

/-- In particular for `χ_ℱ`, `ℱ` absent with a central point. -/
theorem S204d_chi {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {S : Type*} [Fintype S]
    {RF : S → S → Prop} {x : S} (hx : IsCentral RF x) (hA : Absent p RF) :
    ¬ s204FOCond (chi RF) :=
  S204d_MLas hp0 hp1 ((chi_mem_MLas_iff_absent hp0 hp1.le RF).2 hA)
    ((chi_notMem_MLr_iff RF).2 ⟨x, hx⟩)

/-- **S204(d)**, second item: a formula without a limiting probability at some `0 < p < 1` has no
first-order condition on the finite frames. -/
theorem S204d_nolimit {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {φ : Formula β}
    (h : ¬ ∃ c, Tendsto (fun n => Pn p n φ) atTop (𝓝 c)) : ¬ s204FOCondFin φ := by
  rintro ⟨α, hα, hfin⟩
  obtain ⟨c, -, hc⟩ := S204a φ hα hfin
  exact h ⟨c, hc p hp0 hp1⟩

/-- **S204(d)**, third item: a formula whose limits at two values of `p` differ has no
first-order condition on the finite frames. -/
theorem S204d_p {p₁ p₂ : ℝ} (h1 : 0 < p₁) (h1' : p₁ < 1) (h2 : 0 < p₂) (h2' : p₂ < 1)
    {φ : Formula β} {c₁ c₂ : ℝ} (hc : c₁ ≠ c₂) (t1 : Tendsto (fun n => Pn p₁ n φ) atTop (𝓝 c₁))
    (t2 : Tendsto (fun n => Pn p₂ n φ) atTop (𝓝 c₂)) : ¬ s204FOCondFin φ := by
  rintro ⟨α, hα, hfin⟩
  obtain ⟨c, -, hc'⟩ := S204a φ hα hfin
  exact hc ((tendsto_nhds_unique t1 (hc' p₁ h1 h1')).trans
    (tendsto_nhds_unique t2 (hc' p₂ h2 h2')).symm)

/-- For an oscillating finite frame (no limit of `Pr(𝒢_n ↠ ℱ)`), `P_n(χ_ℱ)` has no limit. -/
lemma s204_chi_nolimit {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {S : Type*} [Fintype S]
    (RF : S → S → Prop) (hosc : s071Oscillating p RF) :
    ¬ ∃ c, Tendsto (fun n => Pn p n (chi RF)) atTop (𝓝 c) := by
  rintro ⟨c, hc⟩
  apply hosc
  set a : ℕ → ℝ := fun n => prob p (fun E : Config n => ¬ ValidOn (rel E) (chi RF))
  set b : ℕ → ℝ := s071pi p RF
  set t : ℕ → ℝ := fun n => prob p (fun E : Config n => ¬ TwoStepComplete (rel E))
  have ht : Tendsto t atTop (𝓝 0) := tendsto_prob_not_twoStep hp0.le hp1 hp0
  have ha : Tendsto a atTop (𝓝 (1 - c)) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub hc
    refine this.congr fun n => ?_
    have := prob_add_not (p := p) (fun E : Config n => ValidOn (rel E) (chi RF))
    simp only [Pn, a]; linarith
  have hle : ∀ n, 1 ≤ n → |b n - a n| ≤ t n := fun n hn => by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have h1 : b n ≤ a n + t n := (prob_mono hp0.le hp1 fun E h => by
        by_cases h2 : TwoStepComplete (rel E)
        · exact Or.inl ((lemma_2_2 (rel E) h2 RF).2 h)
        · exact Or.inr h2).trans (prob_or_le hp0.le hp1 _ _)
    have h2 : a n ≤ b n + t n := (prob_mono hp0.le hp1 fun E h => by
        by_cases h2 : TwoStepComplete (rel E)
        · exact Or.inl ((lemma_2_2 (rel E) h2 RF).1 h)
        · exact Or.inr h2).trans (prob_or_le hp0.le hp1 _ _)
    rw [abs_le]; constructor <;> linarith
  refine ⟨1 - c, ?_⟩
  have hd : Tendsto (fun n => b n - a n) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Real.norm_eq_abs]; exact hle n hn
  simpa using hd.add ha

/-- In particular `χ_ℱ` of an oscillating frame has no first-order condition on the finite
frames. -/
theorem S204d_oscillating {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {S : Type*} [Fintype S]
    (RF : S → S → Prop) (hosc : s071Oscillating p RF) : ¬ s204FOCondFin (chi RF) :=
  S204d_nolimit hp0 hp1 (s204_chi_nolimit hp0 hp1.le RF hosc)

/-- The four frames of Corollary 74 (at `p = 1/2`). -/
theorem S204d_four :
    ¬ s204FOCondFin (chi (s017codeFrame 4 13111)) ∧ ¬ s204FOCondFin (chi (s017codeFrame 4 14139)) ∧
      ¬ s204FOCondFin (chi (s017codeFrame 4 15159)) ∧
      ¬ s204FOCondFin (chi (s017codeFrame 4 30077)) := by
  obtain ⟨h1, h2, h3, h4⟩ := S074_four_oscillating
  have hp0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) < 1 := by norm_num
  exact ⟨S204d_oscillating hp0 hp1 _ h1, S204d_oscillating hp0 hp1 _ h2,
    S204d_oscillating hp0 hp1 _ h3, S204d_oscillating hp0 hp1 _ h4⟩

end prop

end Modal
