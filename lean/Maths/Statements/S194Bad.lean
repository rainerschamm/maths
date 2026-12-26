import Maths.Statements.S194Count
import Maths.Statements.S193Arith

/-!
# S194(b), the congruences (monograph Theorem 10.36(b))

Notation of `Maths/Statements/S194a.lean`, `S194Count.lean`, and the labellings of
`Maths/Statements/S189Frame.lean` (`s189Label θ`: a point of `W` is a block of its own (`Q`),
the least point of a larger pure block, or anchored at the point `y` of its block).

* `s194_card_rel`: an event `P` that fixes the coordinates in `T` by functions of the other
  coordinates, inside an event `Ω` that does not depend on the coordinates in `T`:
  `|Ω ∧ P| · 2^{|T|} ≤ |Ω|`.
* `s194P RF ℓ e`: every anchored point agrees with its anchor on the points of `Q` (the blocks of
  their own in `W`); `s194_card_P`: `|Ω ∧ P_ℓ| ≤ |Ω| (1/2)^{na · |Q|}` when the special points are
  in `Q` (so their fixed arrows are not among the coordinates of `P_ℓ`). Only the arrows into
  `Q` are used, not those into `V` (they are fixed by the pattern), so `σ = |Q| = n - d`, as in
  the book.
* `s194_bad`: a frame of `𝒜` that is not simple has a labelling with `D ≠ ∅`, the special points
  in `Q`, and `P_ℓ` (from (a), `S194a`).
* `s194_cong_count`: `∑_ℓ |Ω ∧ P_ℓ| ≤ |Ω| 2^{-k/8}` over these labellings, for `k ≥ 2^10`,
  `4r ≤ k` and `2^14 k ≤ 2^s`: the weights of regime 1 of Theorem 189(b) with `σ = |Q|`
  (`|Q| ≥ k/2` when `4d ≤ k`, `|Q| ≥ s` always), summed by `s189_sumA`, `s189_sumB`, and
  bounded by `s193_regime1`. This is the book's "as there".

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

set_option linter.unusedSectionVars false

namespace Modal

open Finset Modal.S225

/-- **A relative count**: `|Ω ∧ P| · 2^{|T|} ≤ |Ω|`. -/
theorem s194_card_rel {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Finset ι)
    (g : ι → (ι → Bool) → Bool)
    (hg : ∀ j ∈ T, ∀ x y : ι → Bool, (∀ i, i ∉ T → x i = y i) → g j x = g j y)
    (Ω P : (ι → Bool) → Prop) [DecidablePred Ω] [DecidablePred P]
    (hΩ : ∀ x y : ι → Bool, (∀ i, i ∉ T → x i = y i) → Ω x → Ω y)
    (hP : ∀ x, P x → ∀ j ∈ T, x j = g j x) :
    (univ.filter fun x => Ω x ∧ P x).card * 2 ^ T.card ≤ (univ.filter Ω).card := by
  let φ : (ι → Bool) × ({i // i ∈ T} → Bool) → (ι → Bool) := fun xb i =>
    if h : i ∈ T then xb.2 ⟨i, h⟩ else xb.1 i
  have hoff : ∀ xb : (ι → Bool) × ({i // i ∈ T} → Bool), ∀ i, i ∉ T → xb.1 i = φ xb i := by
    intro xb i hi
    simp [φ, hi]
  have h := card_le_card_of_injOn φ
    (s := (univ.filter fun x => Ω x ∧ P x) ×ˢ (univ : Finset ({i // i ∈ T} → Bool)))
    (t := univ.filter Ω) ?_ ?_
  · rw [card_product, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at h
    exact h
  · intro xb hxb
    have h1 := (mem_filter.1 (mem_product.1 hxb).1).2.1
    exact mem_filter.2 ⟨mem_univ _, hΩ xb.1 (φ xb) (hoff xb) h1⟩
  · intro xb hxb xb' hxb' hφ
    have hP1 := (mem_filter.1 (mem_product.1 hxb).1).2.2
    have hP2 := (mem_filter.1 (mem_product.1 hxb').1).2.2
    have hagree : ∀ i, i ∉ T → xb.1 i = xb'.1 i := by
      intro i hi
      rw [hoff xb i hi, hoff xb' i hi, hφ]
    have h1 : xb.1 = xb'.1 := by
      funext i
      by_cases hi : i ∈ T
      · rw [hP xb.1 hP1 i hi, hP xb'.1 hP2 i hi, hg i hi _ _ hagree]
      · exact hagree i hi
    have h2 : xb.2 = xb'.2 := by
      funext ⟨i, hi⟩
      have := congrFun hφ i
      simpa [φ, hi] using this
    exact Prod.ext h1 h2

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [LinearOrder W] {s : ℕ}

/-- The event of a labelling: every anchored point agrees with its anchor on `Q`. -/
def s194P (RF : Option V → Option V → Prop) (ℓ : W → s189Lab V W)
    (e : W × (V ⊕ W) → Bool) : Prop :=
  ∀ w y, ℓ w = some (some y) → ∀ t, ℓ t = none →
    (e (w, .inr t) = true ↔ s189G RF e y (some (.inr t)))

/-- The coordinates of `P_ℓ`: the arrows from the anchored points to `Q`. -/
def s194T (ℓ : W → s189Lab V W) : Finset (W × (V ⊕ W)) :=
  univ.filter fun j => s189IsAnc (ℓ j.1) = true ∧ ∃ t, j.2 = .inr t ∧ ℓ t = none

lemma s194_T_card (ℓ : W → s189Lab V W) : (s194T ℓ).card = s189na ℓ * s189Q ℓ := by
  unfold s194T
  have hp := s189_card_prod_filter (fun (w : W) (c : V ⊕ W) =>
    s189IsAnc (ℓ w) = true ∧ ∃ t, c = .inr t ∧ ℓ t = none)
  beta_reduce at hp
  rw [hp]
  have hQ : (univ.filter fun c : V ⊕ W => ∃ t, c = .inr t ∧ ℓ t = none).card = s189Q ℓ := by
    rw [s189_card_sum_filter]
    simp [s189Q]
  have : ∀ w, (univ.filter fun c : V ⊕ W => s189IsAnc (ℓ w) = true ∧
      ∃ t, c = .inr t ∧ ℓ t = none).card = if s189IsAnc (ℓ w) = true then s189Q ℓ else 0 := by
    intro w
    split_ifs with h
    · rw [← hQ]; simp [h]
    · simp [h]
  rw [sum_congr rfl fun w _ => this w, sum_ite, sum_const_zero, add_zero, sum_const,
    smul_eq_mul]
  rfl

open Classical in
/-- **The count of a labelling** inside `Ω`: `|Ω ∧ P_ℓ| ≤ |Ω| (1/2)^{na |Q|}`. -/
theorem s194_card_P (RF : Option V → Option V → Prop) (u : Fin s → W) (a : Fin s → V → Bool)
    (ℓ : W → s189Lab V W) (hv : s189Valid ℓ) (hsp : ∀ j, ℓ (u j) = none) :
    ((univ.filter fun e => s194Ω u a e ∧ s194P RF ℓ e).card : ℝ) ≤
      (univ.filter fun e => s194Ω u a e).card * (1 / 2) ^ (s189na ℓ * s189Q ℓ) := by
  have hnotT : ∀ r c, ℓ r = some none → (r, c) ∉ s194T ℓ := by
    intro r c hr h
    have := (mem_filter.1 h).2.1
    simp [hr, s189IsAnc] at this
  have h := s194_card_rel (s194T ℓ) (s189g1 RF ℓ) ?_ (fun e => s194Ω u a e)
    (fun e => s194P RF ℓ e) ?_ ?_
  · rw [s194_T_card] at h
    have h' : ((univ.filter fun e => s194Ω u a e ∧ s194P RF ℓ e).card : ℝ) *
        2 ^ (s189na ℓ * s189Q ℓ) ≤ (univ.filter fun e => s194Ω u a e).card := by
      exact_mod_cast h
    have hpos : (0 : ℝ) < 2 ^ (s189na ℓ * s189Q ℓ) := by positivity
    rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ hpos]
    exact h'
  · intro j hj x x' hxx'
    obtain ⟨w, c⟩ := j
    obtain ⟨-, t, rfl, -⟩ := (mem_filter.1 hj).2
    unfold s189g1
    simp only
    rcases hl : ℓ w with _ | _ | y
    · rfl
    · rfl
    · rcases y with _ | v | r
      · rfl
      · rfl
      · have hr := hv.1 w r hl
        have hx : x (r, .inr t) = x' (r, .inr t) := hxx' _ (hnotT r _ hr)
        rw [Bool.eq_iff_iff]
        simp only [decide_eq_true_iff]
        simp only [s189G, hx]
  · intro x y hxy hx
    have hV : ∀ w v, x (w, .inl v) = y (w, .inl v) := fun w v => hxy _ (fun h => by
      obtain ⟨-, t, ht, -⟩ := (mem_filter.1 h).2
      exact Sum.inl_ne_inr ht)
    have hpat : ∀ t, s194Pat x t = s194Pat y t := fun t => funext fun v => hV t v
    refine ⟨fun w => ?_, fun j t ht => ?_⟩
    · have := hx.1 w
      simp only [hV] at this
      exact this
    · have hsj : (u j, (.inr t : V ⊕ W)) ∉ s194T ℓ := by
        intro h
        have := (mem_filter.1 h).2.1
        simp [hsp j, s189IsAnc] at this
      rw [← hxy _ hsj]
      exact hx.2 j t (by rw [hpat]; exact ht)
  · intro x hx j hj
    obtain ⟨w, c⟩ := j
    obtain ⟨h1, t, rfl, ht⟩ := (mem_filter.1 hj).2
    simp only at h1
    unfold s189g1
    simp only
    rcases hl : ℓ w with _ | _ | y
    · rw [hl] at h1; simp [s189IsAnc] at h1
    · rw [hl] at h1; simp [s189IsAnc] at h1
    · have := hx w y hl t ht
      simp only [← this]
      cases x (w, .inr t) <;> simp

/-- **Weight A** with `σ = |Q|` (`4d ≤ k`, `4r ≤ k`): `(1/2)^{na |Q|} ≤ (c₀^k)^d`. -/
theorem s194_wA (ℓ : W → s189Lab V W) (hv : s189Valid ℓ)
    (h4 : 4 * s189d ℓ ≤ Fintype.card V + Fintype.card W)
    (hr4 : 4 * Fintype.card V ≤ Fintype.card V + Fintype.card W)
    {c0 : ℝ} (hc0 : 0 ≤ c0) (hc1 : c0 ≤ 1) (hc4 : c0 ^ 4 = 1 / 2) :
    (1 / 2 : ℝ) ^ (s189na ℓ * s189Q ℓ) ≤ (c0 ^ (Fintype.card V + Fintype.card W)) ^ s189d ℓ := by
  have hd := s189_d_eq ℓ
  have hq := s189_Q_add_d ℓ
  have hnr := s189_nr_le ℓ hv
  set k := Fintype.card V + Fintype.card W
  have h2s : k ≤ 2 * s189Q ℓ := by omega
  have h2a : s189d ℓ ≤ 2 * s189na ℓ := by omega
  have hkey : k * s189d ℓ ≤ 4 * (s189na ℓ * s189Q ℓ) := by
    calc k * s189d ℓ ≤ (2 * s189Q ℓ) * (2 * s189na ℓ) := Nat.mul_le_mul h2s h2a
      _ = 4 * (s189na ℓ * s189Q ℓ) := by ring
  rw [← hc4, ← pow_mul, ← pow_mul]
  exact pow_le_pow_of_le_one hc0 hc1 (by linarith)

/-- **Weight B** with `σ = |Q|` (`k < 4d`, `|Q| ≥ K₁`). -/
theorem s194_wB (ℓ : W → s189Lab V W) (hv : s189Valid ℓ)
    (h4 : Fintype.card V + Fintype.card W < 4 * s189d ℓ) {K1 : ℕ} (hK : K1 ≤ s189Q ℓ) :
    (1 / 2 : ℝ) ^ (s189na ℓ * s189Q ℓ) ≤
      (1 / 2) ^ (Fintype.card V + Fintype.card W) * (1 / 8) ^ s189nr ℓ *
        (2 ^ 11 * (1 / 2) ^ K1) ^ s189na ℓ := by
  have hd := s189_d_eq ℓ
  have hnr := s189_nr_le ℓ hv
  set k := Fintype.card V + Fintype.card W
  have h1 : (1 / 2 : ℝ) ^ (s189na ℓ * s189Q ℓ) ≤ (1 / 2) ^ (K1 * s189na ℓ) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith)
  refine h1.trans ?_
  have hexp : k + 3 * s189nr ℓ ≤ 11 * s189na ℓ := by omega
  exact s189_wB_real hexp

open Classical in
/-- The labellings of the union bound: valid, `D ≠ ∅`, the special points in `Q`. -/
noncomputable def s194L (u : Fin s → W) : Finset (W → s189Lab V W) :=
  univ.filter fun ℓ => s189Valid ℓ ∧ (∃ w, ℓ w ≠ none) ∧ ∀ j, ℓ (u j) = none

open Classical in
/-- **The union bound over the labellings**: `∑_ℓ |Ω ∧ P_ℓ| ≤ |Ω| 2^{-k/8}`. -/
theorem s194_cong_count (RF : Option V → Option V → Prop) {u : Fin s → W}
    (hu : Function.Injective u) (a : Fin s → V → Bool)
    (hk : 1024 ≤ Fintype.card V + Fintype.card W)
    (hr4 : 4 * Fintype.card V ≤ Fintype.card V + Fintype.card W)
    (hs : 2 ^ 14 * (Fintype.card V + Fintype.card W) ≤ 2 ^ s) :
    ∑ ℓ ∈ s194L u, ((univ.filter fun e => s194Ω u a e ∧ s194P RF ℓ e).card : ℝ) ≤
      (univ.filter fun e => s194Ω u a e).card *
        (2 : ℝ) ^ (-(((Fintype.card V + Fintype.card W : ℕ) : ℝ) / 8)) := by
  set m := Fintype.card V
  set n := Fintype.card W
  set k := m + n
  set Om := ((univ.filter fun e : W × (V ⊕ W) → Bool => s194Ω u a e).card : ℝ)
  have hOm : 0 ≤ Om := Nat.cast_nonneg _
  set c0 := s189c0
  set b : ℝ := 2 ^ 11 * (1 / 2) ^ s
  have hQ : ∀ ℓ ∈ s194L (V := V) u, s ≤ s189Q ℓ := by
    intro ℓ hℓ
    have hsp := (mem_filter.1 hℓ).2.2.2
    have : (univ.image u) ⊆ univ.filter fun t => ℓ t = none := by
      intro t ht
      obtain ⟨j, -, rfl⟩ := mem_image.1 ht
      simp [hsp j]
    have h := card_le_card this
    rw [card_image_of_injective _ hu, card_univ, Fintype.card_fin] at h
    exact h
  have hsplit : ∀ ℓ ∈ s194L (V := V) u,
      ((univ.filter fun e => s194Ω u a e ∧ s194P RF ℓ e).card : ℝ) ≤
      Om * ((if 1 ≤ s189d ℓ then (c0 ^ k) ^ s189d ℓ else 0) +
        (1 / 2) ^ k * ((1 / 8) ^ s189nr ℓ * b ^ s189na ℓ)) := by
    intro ℓ hℓ
    obtain ⟨hv, ⟨w, hw⟩, hsp⟩ := (mem_filter.1 hℓ).2
    have hd1 : 1 ≤ s189d ℓ := by
      unfold s189d
      exact card_pos.2 ⟨w, by simp [hw]⟩
    refine (s194_card_P RF u a ℓ hv hsp).trans (mul_le_mul_of_nonneg_left ?_ hOm)
    rw [ite_eq_left hd1]
    by_cases h4 : 4 * s189d ℓ ≤ k
    · have := s194_wA ℓ hv h4 hr4 s189c0_nonneg s189c0_le_one s189c0_pow
      have h0 : (0 : ℝ) ≤ (1 / 2) ^ k * ((1 / 8) ^ s189nr ℓ * b ^ s189na ℓ) := by positivity
      linarith
    · have := s194_wB ℓ hv (by omega) (hQ ℓ hℓ)
      have h0 : (0 : ℝ) ≤ (c0 ^ k) ^ s189d ℓ := pow_nonneg (pow_nonneg s189c0_nonneg _) _
      rw [mul_assoc] at this
      exact this.trans (le_add_of_nonneg_left h0)
  have hnn : ∀ ℓ : W → s189Lab V W, (0 : ℝ) ≤
      (if 1 ≤ s189d ℓ then (c0 ^ k) ^ s189d ℓ else 0) +
        (1 / 2) ^ k * ((1 / 8) ^ s189nr ℓ * b ^ s189na ℓ) := by
    intro ℓ
    have : (0 : ℝ) ≤ if 1 ≤ s189d ℓ then (c0 ^ k) ^ s189d ℓ else 0 := by
      split_ifs
      · exact pow_nonneg (pow_nonneg s189c0_nonneg _) _
      · exact le_rfl
    positivity
  calc ∑ ℓ ∈ s194L u, ((univ.filter fun e => s194Ω u a e ∧ s194P RF ℓ e).card : ℝ)
      ≤ ∑ ℓ ∈ s194L u, Om * ((if 1 ≤ s189d ℓ then (c0 ^ k) ^ s189d ℓ else 0) +
          (1 / 2) ^ k * ((1 / 8) ^ s189nr ℓ * b ^ s189na ℓ)) := sum_le_sum hsplit
    _ ≤ ∑ ℓ : W → s189Lab V W, Om * ((if 1 ≤ s189d ℓ then (c0 ^ k) ^ s189d ℓ else 0) +
          (1 / 2) ^ k * ((1 / 8) ^ s189nr ℓ * b ^ s189na ℓ)) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun ℓ _ _ =>
          mul_nonneg hOm (hnn ℓ)
    _ = Om * (((1 + (m + n + 2) * c0 ^ k) ^ n - 1) +
          (1 / 2) ^ k * (1 + 1 / 8 + (m + n + 1) * b) ^ n) := by
        rw [← mul_sum, sum_add_distrib, ← mul_sum, s189_sumA, s189_sumB]
    _ ≤ Om * (2 : ℝ) ^ (-(((m + n : ℕ) : ℝ) / 8)) := by
        refine mul_le_mul_of_nonneg_left ?_ hOm
        exact s193_regime1 hk hs

open Classical in
/-- **A frame of `𝒜` that is not simple** has a labelling of `s194L` with `P_ℓ`. -/
theorem s194_bad [Nonempty V] {RF : Option V → Option V → Prop} (hc : IsCentral RF none)
    (hs : S225Simple RF none)
    (hN : ∀ v, Fintype.card V - 3 ≤ (univ.filter fun u => ¬ RF (some v) (some u)).card)
    {u : Fin s → W} {a : Fin s → V → Bool} (ha1 : ∀ j, a j ≠ fun _ => true)
    {e : W × (V ⊕ W) → Bool} (he : s194A u a e) (hns : ¬ S225Simple (s189G RF e) none) :
    ∃ ℓ ∈ s194L u, s194P RF ℓ e := by
  have hθex : ∃ θ : Setoid (Option (V ⊕ W)), IsCongruence (s189G RF e) θ ∧
      ¬ (∀ u v, θ u v) ∧ ¬ (∀ u v, θ u v → u = v) := by
    by_contra hno
    apply hns
    refine ⟨s189G_noSink hs, fun θ hθ => ?_⟩
    by_cases h : ∀ u v, θ u v
    · exact Or.inl h
    · right
      by_contra h'
      exact hno ⟨θ, hθ, h, h'⟩
  obtain ⟨θ, hθ, hall, hdisc⟩ := hθex
  have htwo : ∃ a b, ¬ θ a b := by
    by_contra h
    push Not at h
    exact hall h
  obtain ⟨-, hsp⟩ := S194a hc hs hN ha1 he hθ htwo
  have hd := s189_restrict hc hs hθ hall
  refine ⟨s189Label θ, mem_filter.2 ⟨mem_univ _, s189Label_valid, ?_, fun j => ?_⟩, ?_⟩
  · by_contra hno
    push Not at hno
    apply hdisc
    intro u v huv
    rcases v with _ | v | t
    · rcases u with _ | u | w
      · rfl
      · exact absurd (hd (some u) none huv) (by simp)
      · exact (s189Label_none (hno w) none (θ.symm huv)).symm
    · rcases u with _ | u | w
      · exact absurd (hd none (some v) huv) (by simp)
      · have := hd (some u) (some v) huv
        simp only [Option.some.injEq] at this
        rw [this]
      · exact (s189Label_none (hno w) _ (θ.symm huv)).symm
    · exact s189Label_none (hno t) u huv
  · have h1 : ¬ θ (some (.inr (u j))) none := fun h => by
      have := hsp j none (θ.symm h)
      exact absurd this (by simp)
    have h2 : ¬ ∃ v, θ (some (.inr (u j))) (some (.inl v)) := fun ⟨v, h⟩ => by
      have := hsp j _ (θ.symm h)
      simp at this
    unfold s189Label
    rw [ite_eq_right h1, dite_eq_right h2, ite_eq_left (hsp j)]
  · intro w y hy t ht
    exact s189_single hθ (s189Label_anchor hy) (s189Label_none ht)

end Modal
