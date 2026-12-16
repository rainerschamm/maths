import Maths.Random.S236Types
import Maths.Random.S236Prob
import Maths.Random.S236Sum
import Maths.Statements.S237.Main

/-!
# S236 (monograph Theorem 13.21) and S237(a) (Theorem 13.24(a)) in general; S221 as a corollary

One variable `x`; types as in `Maths/Random/S236Types.lean` (colour `true` = `1`). The 1-types
`g₀ = (0,{0,1})`, `g₁ = (1,{0,1})`, `d₁ = (1,{0})`, `e₀ = (0,{0})`, and
`S⁻_u = {g₀,g₁,d₁,e₀} \ {u}`. For a 3-type `τ = (c, T)`:

* (i) each of `g₁, d₁, e₀` *occurs* in `τ`: as an element of some `S_σ` (`σ ∈ T`), as the 1-type
  `t(σ) = (c_σ, col S_σ)` of some `σ ∈ T`, or as the 1-type `(c, col T)` of the point itself;
* (ii') none of `(0,S⁻_{g₁})`, `(0,S⁻_{d₁})`, `(0,S⁻_{e₀})` is in `T`;
* (iii) `g₀ ∈ S_σ` for every `σ ∈ T`.

(`Hyp236`.) S221 has (ii) in place of (ii'): `(0,S⁻_{g₁}) ∉ T` and, for `u ∈ {d₁,e₀}`, neither
`(0,S⁻_u)` nor `(1,S⁻_u)` is in `T` (`Hyp221`); `hyp221_imp_hyp236`.

## Verified (every `0 < p < 1`, so S237(a) in general; `p = 1/2` is S236)

* `S236_tendsto`: `p_n(τ) → 0` for every `τ` with (i), (ii'), (iii);
* `negHat_mem_MLas`: `¬τ̂ ∈ ML^as_p`; `S221_negHat_mem_MLas`: the same under the hypotheses of S221;
* `S236_absent`: every frame (finite) on which `τ` is realised is absent at `p`;
* `S236_bound`: `p_n(τ) ≤ n·S(k₀)·S(3)·n·(1 - p⁵q^{k₀})^{n-k₀-5} + C(n,k₀+1)³ q^{4(k₀+1)²}`,
  `k₀ = ⌊(7/8) log_{1/q} n⌋`, `S(k) = ∑_{j≤k} C(n,j)`;
* the colour-0 step on its own: `s236_colour_zero` (one more point `z` of type `d₁` with `z → v`
  forces `v` to have colour 0), and the step that all three blocks are large (`s236_big`).
* `decide`: `τ‡ = (1,{A^e})` of S237 and `τ† = (1,{A^e,B,C'})` of S217 satisfy the hypotheses of
  S221 (hence S236), and so does `(0,{A^e})`; `(1,{A^e,(1,S⁻_{d₁})})` satisfies S236's but not
  S221's; `(1,{A^e,(0,S⁻_{d₁})})` satisfies neither.
* Re-derivations: `S237.tauHat` and `S217.tauHat` define exactly the types `τ‡`, `τ†`
  (`sat_tauDD_iff`, `sat_tauDagger_iff`), so `phi_mem_MLas'` re-derives `S237.phi_mem_MLas`, and
  `phiDagger_mem_MLas` gives `φ† ∈ ML^as_p` for **every** `0 < p < 1` (S217 in Lean: `p = 1/2`).

## Proof (as in the book, with one change of order)

On the event that the lemma holds (`¬ NoWit k₀`, `Maths/Random/S236Prob.lean`), a point of type
`τ` gives three disjoint blocks `G, D, E` of `k₀ + 1` points of types `g₁, d₁, e₀` with the
`4(k₀+1)²` absent arrows of S237's `B2`. Fact (3) of the book (every point has one of the four
1-types) is obtained from the lemma itself (with `X = Y = ∅` and `z` of type `d₁` it gives a common
successor of any point and `z`, which has colour 0), so no separate event for common successors is
needed. Only the limit is verified, not the rate `exp(-(7/16+o(1))(ln n)²/ln(1/q))`.

## Not verified

* The counts (8,192 normal forms, 2,048 for S221, 5,248 new): no enumeration (no `native_decide`).
* (b) of S236/S237: `¬τ̂ ∉ L_p` for the general type (needs Theorem 225, not in Lean); it is in
  Lean for `τ‡` (`S237.conjecture_4_5_fails_every_p`) and for `τ†`, now for every `p`
  (`conjecture_4_5_fails_every_p_dagger`: S217(e)'s frames `ℛ_k` with `p` general).
* The rate of decay, and the "`o(1)`" form of the bound (only `p_n(τ) → 0`).
-/

namespace Modal.S236

open Formula Finset Modal.Random Filter Topology

/-! ## The four 1-types and the hypotheses -/

def g0 : T1 := (false, {false, true})
def g1 : T1 := (true, {false, true})
def d1 : T1 := (true, {false})
def e0 : T1 := (false, {false})

def four : Finset T1 := {g0, g1, d1, e0}

/-- `S⁻_u`. -/
def Sminus (u : T1) : Finset T1 := four.erase u

/-- The 2-type `A^e = (0, {g₀,g₁,d₁,e₀})`. -/
def Ae : T2 := (false, four)

/-- `u` occurs in `τ = (c, T)`: in some `S_σ`, as `t(σ)`, or as `(c, col T)`. -/
def Occurs (τ : T3) (u : T1) : Prop :=
  (∃ σ ∈ τ.2, u ∈ σ.2) ∨ (∃ σ ∈ τ.2, t1of σ = u) ∨ t1of τ = u

/-- The hypotheses (i), (ii'), (iii) of S236. -/
def Hyp236 (τ : T3) : Prop :=
  (Occurs τ g1 ∧ Occurs τ d1 ∧ Occurs τ e0) ∧
  ((false, Sminus g1) ∉ τ.2 ∧ (false, Sminus d1) ∉ τ.2 ∧ (false, Sminus e0) ∉ τ.2) ∧
  ∀ σ ∈ τ.2, g0 ∈ σ.2

/-- The hypotheses (i), (ii), (iii) of S221. -/
def Hyp221 (τ : T3) : Prop :=
  (Occurs τ g1 ∧ Occurs τ d1 ∧ Occurs τ e0) ∧
  ((false, Sminus g1) ∉ τ.2 ∧ (∀ c : Bool, (c, Sminus d1) ∉ τ.2) ∧
    ∀ c : Bool, (c, Sminus e0) ∉ τ.2) ∧
  ∀ σ ∈ τ.2, g0 ∈ σ.2

instance (τ : T3) (u : T1) : Decidable (Occurs τ u) := by unfold Occurs; infer_instance
set_option synthInstance.maxSize 1024 in
instance : DecidablePred Hyp236 := fun τ => by unfold Hyp236; infer_instance
set_option synthInstance.maxSize 1024 in
instance : DecidablePred Hyp221 := fun τ => by unfold Hyp221; infer_instance

/-- The hypotheses of S221 imply those of S236. -/
theorem hyp221_imp_hyp236 {τ : T3} (h : Hyp221 τ) : Hyp236 τ :=
  ⟨h.1, ⟨h.2.1.1, h.2.1.2.1 false, h.2.1.2.2 false⟩, h.2.2⟩

/-- A 1-type with a successor of colour 0 is one of the four. -/
lemma mem_four_of_false_mem : ∀ t : T1, false ∈ t.2 → t ∈ four := by decide

lemma four_mem : g0 ∈ four ∧ g1 ∈ four ∧ d1 ∈ four ∧ e0 ∈ four := by decide

/-! ## The deterministic part -/

section deterministic

variable {n : ℕ} {k₀ : ℕ} {E : Config n}

/-- The lemma, on the event `¬ NoWit k₀`. -/
lemma s236_wit (hE : ¬ NoWit k₀ E) (r z : Fin n) (X Y : Finset (Fin n)) (hX : X.card ≤ k₀)
    (hY : Y.card ≤ 3) (hXY : Disjoint X Y) :
    ∃ v, v ∉ X ∧ rel E r v ∧ (∀ x ∈ X, ¬ rel E v x) ∧ (∀ y ∈ Y, rel E v y) ∧ rel E z v := by
  by_contra h
  exact hE ⟨r, X, Y, z, hX, hY, hXY, fun v hvX _ _ _ ⟨h1, h2, h3, h4⟩ =>
    h ⟨v, hvX, h1, fun x hx => by simp [rel, h2 x hx], h3, h4⟩⟩

variable {W : Type*} {R : W → W → Prop} {V : ℕ → Set W}

/-- **One more point forces colour 0**: a successor of a point of type `d₁` has colour `0`. -/
lemma s236_colour_zero {z v : W} (hz : tp1 R V z = d1) (h : R z v) : col V v = false := by
  have : col V v ∈ (tp1 R V z).2 := (mem_tp1 z _).2 ⟨v, h, rfl⟩
  rw [hz] at this
  simpa [d1] using this

lemma s236_colour_zero_e0 {z v : W} (hz : tp1 R V z = e0) (h : R z v) : col V v = false := by
  have : col V v ∈ (tp1 R V z).2 := (mem_tp1 z _).2 ⟨v, h, rfl⟩
  rw [hz] at this
  simpa [e0] using this

lemma s236_col_of_tp1 {w : W} {t : T1} (h : tp1 R V w = t) : col V w = t.1 := by
  rw [← h]; rfl

/-- Fact (1): a 1-type that occurs in the type of `r` is the type of some point. -/
lemma s236_occurs_exists {r : W} {τ : T3} (hr : tp3 R V r = τ) {u : T1} (h : Occurs τ u) :
    ∃ w, tp1 R V w = u := by
  rcases h with ⟨σ, hσ, hu⟩ | ⟨σ, hσ, hu⟩ | hu
  · rw [← hr, mem_tp3] at hσ
    obtain ⟨v, -, rfl⟩ := hσ
    obtain ⟨w, -, hw⟩ := (mem_tp2 v u).1 hu
    exact ⟨w, hw⟩
  · rw [← hr, mem_tp3] at hσ
    obtain ⟨v, -, rfl⟩ := hσ
    exact ⟨v, (t1of_tp2 v).symm.trans hu⟩
  · exact ⟨r, (t1of_tp3 r).symm.trans (hr ▸ hu)⟩

end deterministic

section random

variable {n : ℕ} {k₀ : ℕ} {E : Config n} {V : ℕ → Set (Fin n)} {r : Fin n} {τ : T3}

/-- Facts (1) and (4): each of the four 1-types is the type of some point. -/
lemma s236_exists_type (hE : ¬ NoWit k₀ E) (hr : tp3 (rel E) V r = τ) (hτ : Hyp236 τ) :
    ∀ t ∈ four, ∃ w, tp1 (rel E) V w = t := by
  intro t ht
  simp only [four, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · obtain ⟨v, -, hrv, -⟩ := s236_wit hE r r ∅ ∅ (by simp) (by simp) (by simp)
    have hσ : tp2 (rel E) V v ∈ τ.2 := by rw [← hr, mem_tp3]; exact ⟨v, hrv, rfl⟩
    obtain ⟨w, -, hw⟩ := (mem_tp2 v _).1 (hτ.2.2 _ hσ)
    exact ⟨w, hw⟩
  · exact s236_occurs_exists hr hτ.1.1
  · exact s236_occurs_exists hr hτ.1.2.1
  · exact s236_occurs_exists hr hτ.1.2.2

/-- Fact (3): given a point of type `d₁`, every point has one of the four 1-types. -/
lemma s236_mem_four (hE : ¬ NoWit k₀ E) {d : Fin n} (hd : tp1 (rel E) V d = d1) (w : Fin n) :
    tp1 (rel E) V w ∈ four := by
  obtain ⟨m, -, hwm, -, -, hdm⟩ := s236_wit hE w d ∅ ∅ (by simp) (by simp) (by simp)
  exact mem_four_of_false_mem _ ((mem_tp1 w false).2 ⟨m, hwm, s236_colour_zero hd hdm⟩)

lemma s236_Sminus_card {u : T1} (hu : u = g1 ∨ u = d1 ∨ u = e0) : (Sminus u).card ≤ 3 := by
  rcases hu with rfl | rfl | rfl <;> decide

/-- **All three sets are large**: on the event `¬ NoWit k₀`, the points of each of the types
`g₁, d₁, e₀` are more than `k₀`. -/
theorem s236_big (hE : ¬ NoWit k₀ E) (hr : tp3 (rel E) V r = τ) (hτ : Hyp236 τ) {u : T1}
    (hu : u = g1 ∨ u = d1 ∨ u = e0) :
    k₀ < (univ.filter fun w => tp1 (rel E) V w = u).card := by
  classical
  by_contra hsmall
  push Not at hsmall
  have : Nonempty (Fin n) := ⟨r⟩
  choose! pt hpt using s236_exists_type hE hr hτ
  set B := univ.filter fun w => tp1 (rel E) V w = u with hB
  set Y := (Sminus u).image pt with hY
  have hYc : Y.card ≤ 3 := Finset.card_image_le.trans (s236_Sminus_card hu)
  have hBY : Disjoint B Y := by
    rw [Finset.disjoint_left]
    intro w hwB hwY
    simp only [hB, Finset.mem_filter, Finset.mem_univ, true_and] at hwB
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hwY
    have := hpt t (Finset.mem_of_mem_erase ht)
    exact Finset.ne_of_mem_erase ht (this.symm.trans hwB)
  have hz : tp1 (rel E) V (pt d1) = d1 := hpt d1 four_mem.2.2.1
  obtain ⟨v, -, hrv, hvB, hvY, hzv⟩ := s236_wit hE r (pt d1) B Y hsmall hYc hBY
  have hcol : col V v = false := s236_colour_zero hz hzv
  have htp2 : tp2 (rel E) V v = (false, Sminus u) := by
    refine Prod.ext hcol (Finset.ext fun t => ?_)
    rw [mem_tp2]
    constructor
    · rintro ⟨w, hvw, rfl⟩
      refine Finset.mem_erase.2 ⟨fun h => hvB w ?_ hvw, s236_mem_four hE hz w⟩
      simp [hB, h]
    · intro ht
      exact ⟨pt t, hvY _ (Finset.mem_image_of_mem pt ht), hpt t (Finset.mem_of_mem_erase ht)⟩
  have hmem : (false, Sminus u) ∈ τ.2 := by
    rw [← hr, ← htp2, mem_tp3]; exact ⟨v, hrv, rfl⟩
  rcases hu with rfl | rfl | rfl
  · exact hτ.2.1.1 hmem
  · exact hτ.2.1.2.1 hmem
  · exact hτ.2.1.2.2 hmem

/-- **A realisation of `τ` gives the failure of the lemma or three blocks with the `4k²` absent
arrows** (S237's event `B2`). -/
theorem s236_realise_imp (k₀ : ℕ) (E : Config n) (hτ : Hyp236 τ)
    (h : ∃ V : ℕ → Set (Fin n), ∃ w, tp3 (rel E) V w = τ) :
    NoWit k₀ E ∨ Modal.S237.B2 (k₀ + 1) E := by
  classical
  obtain ⟨V, r, hr⟩ := h
  by_contra hno
  rw [not_or] at hno
  obtain ⟨hE, hB2⟩ := hno
  have hG := s236_big hE hr hτ (u := g1) (Or.inl rfl)
  have hD := s236_big hE hr hτ (u := d1) (Or.inr (Or.inl rfl))
  have hF := s236_big hE hr hτ (u := e0) (Or.inr (Or.inr rfl))
  obtain ⟨G, hGs, hGc⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hG)
  obtain ⟨D, hDs, hDc⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hD)
  obtain ⟨F, hFs, hFc⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hF)
  have mG : ∀ u ∈ G, tp1 (rel E) V u = g1 := fun u hu => by simpa using hGs hu
  have mD : ∀ u ∈ D, tp1 (rel E) V u = d1 := fun u hu => by simpa using hDs hu
  have mF : ∀ u ∈ F, tp1 (rel E) V u = e0 := fun u hu => by simpa using hFs hu
  have hf : ∀ {a b : Fin n}, ¬ rel E a b → E a b = false := fun h => by simpa [rel] using h
  have col1 : ∀ {b : Fin n} {t : T1}, tp1 (rel E) V b = t → t.1 = true → col V b = true :=
    fun h ht => (s236_col_of_tp1 h).trans ht
  apply hB2
  refine ⟨G, D, F, hGc, hDc, hFc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.disjoint_left.2 fun u hu hu' => by
      exact absurd ((mG u hu).symm.trans (mD u hu')) (by decide)
  · exact Finset.disjoint_left.2 fun u hu hu' => by
      exact absurd ((mG u hu).symm.trans (mF u hu')) (by decide)
  · exact Finset.disjoint_left.2 fun u hu hu' => by
      exact absurd ((mD u hu).symm.trans (mF u hu')) (by decide)
  · exact fun a ha b hb => hf fun h => by
      have := s236_colour_zero (mD a ha) h; rw [col1 (mD b hb) rfl] at this
      exact absurd this (by simp)
  · exact fun a ha b hb => hf fun h => by
      have := s236_colour_zero (mD a ha) h; rw [col1 (mG b hb) rfl] at this
      exact absurd this (by simp)
  · exact fun a ha b hb => hf fun h => by
      have := s236_colour_zero_e0 (mF a ha) h; rw [col1 (mG b hb) rfl] at this
      exact absurd this (by simp)
  · exact fun a ha b hb => hf fun h => by
      have := s236_colour_zero_e0 (mF a ha) h; rw [col1 (mD b hb) rfl] at this
      exact absurd this (by simp)

end random

/-! ## The probability -/

variable {p : ℝ}

/-- `τ` is realised in the random frame: some point has type `τ` under some valuation. -/
def Realises {n : ℕ} (τ : T3) (E : Config n) : Prop :=
  ∃ V : ℕ → Set (Fin n), ∃ w, tp3 (rel E) V w = τ

/-- The bound of the book's lemma and first moment. -/
noncomputable def s236Bound (p : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * (∑ j ∈ Finset.range (k0 p n + 1), (n.choose j : ℝ)) *
    (∑ j ∈ Finset.range 4, (n.choose j : ℝ)) * n *
      (1 - p ^ 5 * (1 - p) ^ k0 p n) ^ (n - k0 p n - 5) +
  (n.choose (k0 p n + 1) : ℝ) ^ 3 * (1 - p) ^ (4 * (k0 p n + 1) ^ 2)

/-- **S236 / S237(a), the bound**: `p_n(τ) ≤ s236Bound p n`. -/
theorem S236_bound (hp0 : 0 < p) (hp1 : p < 1) {τ : T3} (hτ : Hyp236 τ) (n : ℕ) :
    prob p (Realises (n := n) τ) ≤ s236Bound p n :=
  ((prob_mono hp0.le hp1.le fun E h => s236_realise_imp (k0 p n) E hτ h).trans
    (prob_or_le hp0.le hp1.le _ _)).trans
    (add_le_add (prob_NoWit_le hp0 hp1 _) (Modal.S237.prob_B2_le hp0 hp1 _))

theorem s236Bound_tendsto (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (s236Bound p) atTop (𝓝 0) := by
  have := (s236_lemma_tendsto hp0 hp1).add (first_moment_tendsto hp0 hp1)
  rw [add_zero] at this
  exact this

/-- **S236 / S237(a)**: for every `0 < p < 1`, `p_n(τ) → 0`. -/
theorem S236_tendsto (hp0 : 0 < p) (hp1 : p < 1) {τ : T3} (hτ : Hyp236 τ) :
    Tendsto (fun m => prob p (Realises (n := m) τ)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (s236Bound_tendsto hp0 hp1)
    (fun _ => prob_nonneg hp0.le hp1.le _) (S236_bound hp0 hp1 hτ)

/-- A frame refutes `¬τ̂` iff it realises `τ`. -/
lemma validOn_neg_hat3_iff {W : Type*} (R : W → W → Prop) (τ : T3) :
    ValidOn R (neg (hat3 τ)) ↔ ¬ ∃ V : ℕ → Set W, ∃ w, tp3 R V w = τ := by
  simp only [ValidOn, sat_neg, sat_hat3, not_exists]

/-- **S236 / S237(a)**: `¬τ̂ ∈ ML^as_p` for every `0 < p < 1`. -/
theorem negHat_mem_MLas (hp0 : 0 < p) (hp1 : p < 1) {τ : T3} (hτ : Hyp236 τ) :
    neg (hat3 τ) ∈ MLas p ℕ := by
  refine mem_MLas_of_lower hp0.le hp1.le (fun n => 1 - prob p (Realises (n := n) τ)) ?_
    fun n => ?_
  · simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (S236_tendsto hp0 hp1 hτ)
  · have hsplit := prob_add_not (p := p) (Realises (n := n) τ)
    have : Pn p n (neg (hat3 τ)) = prob p (fun E : Config n => ¬ Realises τ E) := by
      unfold Pn
      congr 1
      funext E
      exact propext (validOn_neg_hat3_iff _ τ)
    rw [this]
    linarith

/-- **S221** (corollary): the same under the hypotheses of S221. -/
theorem S221_negHat_mem_MLas (hp0 : 0 < p) (hp1 : p < 1) {τ : T3} (hτ : Hyp221 τ) :
    neg (hat3 τ) ∈ MLas p ℕ :=
  negHat_mem_MLas hp0 hp1 (hyp221_imp_hyp236 hτ)

/-- Every frame on which `τ` is realised is absent at `p`. -/
theorem S236_absent (hp0 : 0 < p) (hp1 : p < 1) {τ : T3} (hτ : Hyp236 τ) {S : Type*}
    {RF : S → S → Prop} {V : ℕ → Set S} {t : S} (ht : tp3 RF V t = τ) : Absent p RF := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (S236_tendsto hp0 hp1 hτ)
    (fun n => prob_nonneg hp0.le hp1.le _) fun n => prob_mono hp0.le hp1.le fun E h => ?_
  obtain ⟨f, hs, hf⟩ := h
  obtain ⟨w, rfl⟩ := hs t
  refine ⟨fun a => f ⁻¹' V a, w, ?_⟩
  rw [← sat_hat3]
  exact (hf.sat_iff V (hat3 τ) w).2 ((sat_hat3 τ (f w)).2 ht)

/-! ## Explicit types -/

/-- `τ‡ = (1, {A^e})` of S237. -/
def tauDD : T3 := (true, {Ae})

/-- `B = (1, {g₀, g₁})`, `C' = (0, {g₀})` and `τ† = (1, {A^e, B, C'})` of S217. -/
def Bty : T2 := (true, {g0, g1})
def Cty : T2 := (false, {g0})
def tauDagger : T3 := (true, {Ae, Bty, Cty})

set_option maxRecDepth 100000 in
example : Hyp221 tauDD := by decide
set_option maxRecDepth 100000 in
example : Hyp236 tauDD := by decide
set_option maxRecDepth 100000 in
example : Hyp221 tauDagger := by decide
set_option maxRecDepth 100000 in
example : Hyp236 ((false, {Ae}) : T3) := by decide
set_option maxRecDepth 100000 in
/-- S236 is strictly more general than S221. -/
example : Hyp236 ((true, {Ae, (true, Sminus d1)}) : T3) ∧
    ¬ Hyp221 ((true, {Ae, (true, Sminus d1)}) : T3) := by decide
set_option maxRecDepth 100000 in
example : ¬ Hyp236 ((true, {Ae, (false, Sminus d1)}) : T3) := by decide

/-! ## The witnesses of S237 and S217 as types; re-derivations -/

section witnesses

variable {W : Type*} {R : W → W → Prop} {V : ℕ → Set W}

lemma tpOf_eq_list {α : Type*} [Fintype α] [DecidableEq α] (f : W → α) (u : W) (c : Bool)
    (l : List α) :
    tpOf R V f u = (c, l.toFinset) ↔
      col V u = c ∧ (∀ a ∈ l, ∃ w, R u w ∧ f w = a) ∧ ∀ w, R u w → f w ∈ l := by
  rw [Prod.ext_iff, tpOf_fst, Finset.ext_iff]
  simp only [mem_tpOf, List.mem_toFinset]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun a ha => (h2 a).2 ha, fun w hw => (h2 _).1 ⟨w, hw, rfl⟩⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun a => ⟨?_, h2 a⟩⟩
    rintro ⟨w, hw, rfl⟩
    exact h3 w hw

lemma tp1_eq_iff (u : W) (c : Bool) (K : Finset Bool) :
    tp1 R V u = (c, K) ↔ col V u = c ∧ ∀ b, b ∈ K ↔ ∃ w, R u w ∧ col V w = b := by
  rw [Prod.ext_iff, Finset.ext_iff]
  simp only [tp1_fst, mem_tp1]
  exact and_congr Iff.rfl (forall_congr' fun b => Iff.comm)

lemma sat_S237_gG0 (u : W) : Sat R V Modal.S237.gG0 u ↔ tp1 R V u = g0 := by
  rw [g0, tp1_eq_iff]
  simp [Modal.S237.gG0, Modal.S237.X, col_eq_false, col_eq_true]
  exact fun _ => and_comm

lemma sat_S237_gG1 (u : W) : Sat R V Modal.S237.gG1 u ↔ tp1 R V u = g1 := by
  rw [g1, tp1_eq_iff]
  simp [Modal.S237.gG1, Modal.S237.X, col_eq_false, col_eq_true]
  exact fun _ => and_comm

lemma sat_S237_gD1 (u : W) : Sat R V Modal.S237.gD1 u ↔ tp1 R V u = d1 := by
  rw [d1, tp1_eq_iff]
  simp only [Modal.S237.gD1, Modal.S237.X, sat_bigAnd, List.mem_cons, List.mem_nil_iff,
    or_false, forall_eq_or_imp, forall_eq, sat_var, sat_dia, sat_top, and_true, sat_box,
    sat_neg, Bool.forall_bool, Finset.mem_singleton, col_eq_false, col_eq_true, true_iff,
    Bool.true_eq_false, false_iff, not_exists, not_and, col_eq_true]
  constructor
  · rintro ⟨h1, ⟨w, hw⟩, h3⟩
    exact ⟨h1, ⟨w, hw, h3 w hw⟩, fun w hw h => h3 w hw h⟩
  · rintro ⟨h1, ⟨w, hw, -⟩, h3⟩
    exact ⟨h1, ⟨w, hw⟩, fun w hw h => h3 w hw h⟩

lemma sat_S237_gE0 (u : W) : Sat R V Modal.S237.gE0 u ↔ tp1 R V u = e0 := by
  rw [e0, tp1_eq_iff]
  simp only [Modal.S237.gE0, Modal.S237.X, sat_bigAnd, List.mem_cons, List.mem_nil_iff,
    or_false, forall_eq_or_imp, forall_eq, sat_var, sat_dia, sat_top, and_true, sat_box,
    sat_neg, Bool.forall_bool, Finset.mem_singleton, col_eq_false, col_eq_true, true_iff,
    Bool.true_eq_false, false_iff, not_exists, not_and, col_eq_true]
  constructor
  · rintro ⟨h1, ⟨w, hw⟩, h3⟩
    exact ⟨h1, ⟨w, hw, h3 w hw⟩, fun w hw h => h3 w hw h⟩
  · rintro ⟨h1, ⟨w, hw, -⟩, h3⟩
    exact ⟨h1, ⟨w, hw⟩, fun w hw h => h3 w hw h⟩

lemma four_eq_list : four = [g0, g1, d1, e0].toFinset := by decide

lemma sat_S237_alpha (u : W) : Sat R V Modal.S237.alpha u ↔ tp2 R V u = Ae := by
  rw [Ae, four_eq_list, tp2, tpOf_eq_list]
  simp only [Modal.S237.alpha, Modal.S237.X, sat_bigAnd, sat_bigOr, List.mem_cons,
    List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq, sat_neg, sat_var, sat_dia,
    sat_box, exists_eq_or_imp, exists_eq_left, sat_S237_gG0, sat_S237_gG1, sat_S237_gD1,
    sat_S237_gE0, col_eq_false]
  tauto

/-- `S237.tauHat` defines exactly the type `τ‡ = (1, {A^e})`. -/
lemma sat_tauDD_iff (u : W) : Sat R V Modal.S237.tauHat u ↔ tp3 R V u = tauDD := by
  rw [tauDD, show ({Ae} : Finset T2) = [Ae].toFinset from rfl, tp3, tpOf_eq_list]
  simp only [Modal.S237.tauHat, Modal.S237.X, sat_bigAnd, List.mem_cons, List.mem_nil_iff,
    or_false, forall_eq_or_imp, forall_eq, sat_var, sat_dia, sat_top, and_true, sat_box,
    sat_S237_alpha, col_eq_true]
  constructor
  · rintro ⟨h1, ⟨w, hw⟩, h3⟩
    exact ⟨h1, ⟨w, hw, h3 w hw⟩, h3⟩
  · rintro ⟨h1, ⟨w, hw, -⟩, h3⟩
    exact ⟨h1, ⟨w, hw⟩, h3⟩

lemma sat_S217_gD1 (u : W) : Sat R V Modal.S217.gD1 u ↔ tp1 R V u = d1 := by
  rw [d1, tp1_eq_iff]
  simp only [Modal.S217.gD1, Modal.S217.P, sat_bigAnd, List.mem_cons, List.mem_nil_iff,
    or_false, forall_eq_or_imp, forall_eq, sat_var, sat_dia, sat_box,
    sat_neg, Bool.forall_bool, Finset.mem_singleton, col_eq_false, col_eq_true, true_iff,
    Bool.true_eq_false, false_iff, not_exists, not_and]

lemma sat_S217_gE0 (u : W) : Sat R V Modal.S217.gE0 u ↔ tp1 R V u = e0 := by
  rw [e0, tp1_eq_iff]
  simp only [Modal.S217.gE0, Modal.S217.P, sat_bigAnd, List.mem_cons, List.mem_nil_iff,
    or_false, forall_eq_or_imp, forall_eq, sat_var, sat_dia, sat_box,
    sat_neg, Bool.forall_bool, Finset.mem_singleton, col_eq_false, col_eq_true, true_iff,
    Bool.true_eq_false, false_iff, not_exists, not_and]

lemma sat_S217_gG0 (u : W) : Sat R V Modal.S217.gG0 u ↔ tp1 R V u = g0 := by
  rw [g0, tp1_eq_iff]
  simp [Modal.S217.gG0, Modal.S217.P, col_eq_false, col_eq_true]
  exact fun _ => and_comm

lemma sat_S217_gG1 (u : W) : Sat R V Modal.S217.gG1 u ↔ tp1 R V u = g1 := by
  rw [g1, tp1_eq_iff]
  simp [Modal.S217.gG1, Modal.S217.P, col_eq_false, col_eq_true]
  exact fun _ => and_comm

lemma sat_S217_alpha (u : W) : Sat R V Modal.S217.alpha u ↔ tp2 R V u = Ae := by
  rw [Ae, four_eq_list, tp2, tpOf_eq_list]
  simp only [Modal.S217.alpha, Modal.S217.P, sat_bigAnd, sat_bigOr, List.mem_cons,
    List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq, sat_neg, sat_var, sat_dia,
    sat_box, exists_eq_or_imp, exists_eq_left, sat_S217_gG0, sat_S217_gG1, sat_S217_gD1,
    sat_S217_gE0, col_eq_false]
  tauto

lemma sat_S217_beta (u : W) : Sat R V Modal.S217.beta u ↔ tp2 R V u = Bty := by
  rw [Bty, show ({g0, g1} : Finset T1) = [g0, g1].toFinset by decide, tp2, tpOf_eq_list]
  simp only [Modal.S217.beta, Modal.S217.P, sat_bigAnd, sat_bigOr, List.mem_cons,
    List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq, sat_var, sat_dia,
    sat_box, sat_S217_gG0, sat_S217_gG1, col_eq_true, or_and_right, exists_or, exists_eq_left]
  tauto

lemma sat_S217_zeta (u : W) : Sat R V Modal.S217.zeta u ↔ tp2 R V u = Cty := by
  rw [Cty, show ({g0} : Finset T1) = [g0].toFinset from rfl, tp2, tpOf_eq_list]
  simp only [Modal.S217.zeta, Modal.S217.P, sat_bigAnd, List.mem_cons,
    List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq, sat_neg, sat_var, sat_dia,
    sat_box, sat_S217_gG0, col_eq_false]

/-- `S217.tauHat` defines exactly the type `τ† = (1, {A^e, B, C'})`. -/
lemma sat_tauDagger_iff (u : W) : Sat R V Modal.S217.tauHat u ↔ tp3 R V u = tauDagger := by
  rw [tauDagger, show ({Ae, Bty, Cty} : Finset T2) = [Ae, Bty, Cty].toFinset by decide, tp3,
    tpOf_eq_list]
  simp only [Modal.S217.tauHat, Modal.S217.P, sat_bigAnd, sat_bigOr, List.mem_cons,
    List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq, sat_var, sat_dia,
    sat_box, sat_S217_alpha, sat_S217_beta, sat_S217_zeta, col_eq_true, or_and_right,
    exists_or, exists_eq_left]
  tauto

end witnesses

lemma s236_mem_MLas_congr {φ ψ : Formula ℕ}
    (h : ∀ (n : ℕ) (R : Fin n → Fin n → Prop) (V : ℕ → Set (Fin n)) u,
      Sat R V φ u ↔ Sat R V ψ u) (hψ : ψ ∈ MLas p ℕ) : φ ∈ MLas p ℕ := by
  have : ∀ n, Pn p n φ = Pn p n ψ := fun n => by
    unfold Pn
    congr 1
    funext E
    exact propext (forall_congr' fun V => forall_congr' fun u => h n _ V u)
  simpa only [MLas, Set.mem_ofPred_eq, this] using hψ

set_option maxRecDepth 100000 in
/-- **S237's `phi_mem_MLas` re-derived** from the general criterion. -/
theorem phi_mem_MLas' (hp0 : 0 < p) (hp1 : p < 1) : Modal.S237.phi ∈ MLas p ℕ :=
  s236_mem_MLas_congr (fun _ _ _ u => by
      simp only [Modal.S237.phi, sat_neg, sat_tauDD_iff, sat_hat3])
    (negHat_mem_MLas hp0 hp1 (by decide : Hyp236 tauDD))

set_option maxRecDepth 100000 in
/-- **`φ† ∈ ML^as_p` for every `0 < p < 1`** (S217's formula; S217 in Lean has `p = 1/2`). -/
theorem phiDagger_mem_MLas (hp0 : 0 < p) (hp1 : p < 1) : Modal.S217.phiDagger ∈ MLas p ℕ :=
  s236_mem_MLas_congr (fun _ _ _ u => by
      simp only [Modal.S217.phiDagger, sat_neg, sat_tauDagger_iff, sat_hat3])
    (negHat_mem_MLas hp0 hp1 (by decide : Hyp236 tauDagger))

/-- `φ† ∉ L_p` for every `0 < p < 1` (S217(e)'s proof with `p` general: the frames `ℛ_k`). -/
theorem phiDagger_notMem_Lp (hp0 : 0 < p) (hp1 : p < 1) :
    Modal.S217.phiDagger ∉ Modal.S237.Lp p := by
  classical
  intro hd
  obtain ⟨Γ₀, hΓ₀, hd₀⟩ := Derives.compact hd
  let size : Formula ℕ → ℕ := fun ψ =>
    if h : ∃ (m : ℕ) (RF : Fin m → Fin m → Prop), Absent p RF ∧ ψ = chiNat RF
    then h.choose else 0
  set k := Γ₀.sup size + 1
  refine Modal.S217.Rk_refutes k (Derives.sound ?_ hd₀)
  intro ψ hψ
  rcases hΓ₀ hψ with hψ' | ⟨m, RF, habs, rfl⟩
  · exact validOn_MLr (Modal.S217.Rk_central k) hψ'
  · have hex : ∃ (m' : ℕ) (RF' : Fin m' → Fin m' → Prop),
        Absent p RF' ∧ chiNat RF = chiNat RF' := ⟨m, RF, habs, rfl⟩
    obtain ⟨RF', habs', heq⟩ := hex.choose_spec
    have hsz : size (chiNat RF) = hex.choose := by simp only [size, hex, ↓reduceDIte]
    have hle : hex.choose ≤ Γ₀.sup size := hsz ▸ Finset.le_sup (f := size) hψ
    rw [heq]
    refine Modal.S217.Rk_valid_chi k _ RF' (by omega) fun ⟨h1, hl⟩ => ?_
    exact Modal.S217.one_point_loop_not_absent hp0 hp1.le RF'
      (by rw [Fintype.card_fin]; exact h1) hl habs'

/-- **Conjecture 4.5 fails for every `p` also with `φ†`**: `φ† ∈ ML^as_p \ L_p`. -/
theorem conjecture_4_5_fails_every_p_dagger (hp0 : 0 < p) (hp1 : p < 1) :
    Modal.S217.phiDagger ∈ MLas p ℕ ∧ Modal.S217.phiDagger ∉ Modal.S237.Lp p :=
  ⟨phiDagger_mem_MLas hp0 hp1, phiDagger_notMem_Lp hp0 hp1⟩

end Modal.S236
