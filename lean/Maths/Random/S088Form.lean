import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Set.Basic

/-!
# S88, the crude part: the quadratic form on the box

Pure analysis for Step 5 of the proof of Theorem 88 (monograph Theorem 5.2,
`thm:criterion`). For a finite set `In` of coordinates (the set `S'` of the book), a set `F ⊆ In`
(the forced points `R_S ∩ S'`) and a set `P ⊆ In × In` of ordered pairs (the absent arrows of
the sum, with loops `(u,u)` only at forced points), let

  `Q(ξ) = ∑_{u ∈ In} ξ_u - ∑_{(c,u) ∈ P} ξ_c ξ_u`,
  `f_H(β) = Q(ξ)` with `ξ_u = β` on `H`, `1` on `F \ H`, `0` elsewhere.

If for every `H ⊆ In` without loops of `P` the function `f_H` has `f_H(2) ≤ -1`, is
non-increasing on `[2, ∞)` and is not constant when `H ≠ ∅` (condition (U3) of the criterion),
then `Q ≤ -1/2` on every box `ξ_u ∈ [lo_F, β]` (`u ∈ F`), `ξ_u ∈ [lo, β]` (`u ∉ F`) with `β ≥ 3`,
`|lo_F - 1| ≤ ε`, `0 ≤ lo ≤ ε` and `ε ≤ 1/(10(|In|+1)²)` (`s088_form_bound`).

The proof is the book's: move the coordinates one at a time to a vertex (`Q` is affine in each
coordinate without a loop in `P`, and decreasing beyond `1/2` in each coordinate with one), then
compare the vertex with the point of `f_H` coordinate by coordinate.
-/

namespace Modal.Random

open Finset

variable {ι : Type*} [DecidableEq ι]

/-- The form `Q(ξ) = ∑_{u ∈ In} ξ_u - ∑_{(c,u) ∈ P} ξ_c ξ_u`. -/
def s088Q (In : Finset ι) (P : Finset (ι × ι)) (ξ : ι → ℝ) : ℝ :=
  ∑ u ∈ In, ξ u - ∑ cu ∈ P, ξ cu.1 * ξ cu.2

/-- The point of `f_H`: `β` on `H`, `1` on `F \ H`, `0` elsewhere. -/
def s088pt (F H : Finset ι) (β : ℝ) (u : ι) : ℝ := if u ∈ H then β else if u ∈ F then 1 else 0

/-- `f_H(β) = Q(ξ_H(β))`. -/
def s088f (In F : Finset ι) (P : Finset (ι × ι)) (H : Finset ι) (β : ℝ) : ℝ :=
  s088Q In P (s088pt F H β)

/-- Condition (U3) for one set `H`: `f_H(2) ≤ -1`, `f_H` non-increasing on `[2, ∞)`, and not
constant if `H ≠ ∅`. -/
def s088FormCond (In F : Finset ι) (P : Finset (ι × ι)) (H : Finset ι) : Prop :=
  s088f In F P H 2 ≤ -1 ∧ AntitoneOn (s088f In F P H) (Set.Ici 2) ∧
    (H.Nonempty → ∃ β β', s088f In F P H β ≠ s088f In F P H β')

/-! ## `f_H` is a quadratic polynomial with integer coefficients -/

lemma s088_ind_sq (H : Finset ι) (u : ι) :
    (if u ∈ H then (1 : ℝ) else 0) * (if u ∈ H then 1 else 0) = if u ∈ H then 1 else 0 := by
  split_ifs <;> simp

/-- `f_H(β) = -a β² + c β + d` with `a = #(P ∩ H × H)` and `c` an integer. -/
lemma s088f_poly (In F : Finset ι) (P : Finset (ι × ι)) (H : Finset ι) :
    ∃ (a : ℕ) (c : ℤ) (d : ℝ), (a : ℝ) = ∑ cu ∈ P, (if cu.1 ∈ H ∧ cu.2 ∈ H then 1 else 0) ∧
      ∀ β, s088f In F P H β = -(a : ℝ) * β ^ 2 + c * β + d := by
  classical
  -- indicator values
  let h : ι → ℤ := fun u => if u ∈ H then 1 else 0
  let e : ι → ℤ := fun u => if u ∉ H ∧ u ∈ F then 1 else 0
  have hpt : ∀ β u, s088pt F H β u = (h u : ℝ) * β + e u := by
    intro β u
    simp only [s088pt, h, e]
    by_cases hH : u ∈ H <;> by_cases hF : u ∈ F <;> simp [hH, hF]
  refine ⟨(P.filter fun cu => cu.1 ∈ H ∧ cu.2 ∈ H).card,
    ∑ u ∈ In, h u - ∑ cu ∈ P, (h cu.1 * e cu.2 + e cu.1 * h cu.2),
    ∑ u ∈ In, (e u : ℝ) - ∑ cu ∈ P, (e cu.1 : ℝ) * e cu.2, ?_, fun β => ?_⟩
  · rw [Finset.card_filter]; push_cast; rfl
  · have hhh : ∀ cu : ι × ι, (h cu.1 : ℝ) * h cu.2 = if cu.1 ∈ H ∧ cu.2 ∈ H then 1 else 0 := by
      intro cu; simp only [h]; split_ifs <;> simp_all
    have hcard : ((P.filter fun cu => cu.1 ∈ H ∧ cu.2 ∈ H).card : ℝ) =
        ∑ cu ∈ P, (h cu.1 : ℝ) * h cu.2 := by
      rw [Finset.card_filter]; push_cast
      exact Finset.sum_congr rfl fun cu _ => (hhh cu).symm
    rw [hcard, s088f, s088Q]
    simp only [hpt]
    push_cast
    have this : ∀ cu : ι × ι, ((h cu.1 : ℝ) * β + e cu.1) * ((h cu.2 : ℝ) * β + e cu.2) =
        (h cu.1 : ℝ) * h cu.2 * β ^ 2 + ((h cu.1 : ℝ) * e cu.2 + e cu.1 * h cu.2) * β +
          e cu.1 * e cu.2 := fun cu => by ring
    have hA : ∑ u ∈ In, ((h u : ℝ) * β + e u) =
        (∑ u ∈ In, (h u : ℝ)) * β + ∑ u ∈ In, (e u : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_mul]
    have hB : ∑ cu ∈ P, ((h cu.1 : ℝ) * β + e cu.1) * ((h cu.2 : ℝ) * β + e cu.2) =
        (∑ cu ∈ P, (h cu.1 : ℝ) * h cu.2) * β ^ 2 +
          (∑ cu ∈ P, ((h cu.1 : ℝ) * e cu.2 + e cu.1 * h cu.2)) * β +
          ∑ cu ∈ P, (e cu.1 : ℝ) * e cu.2 := by
      rw [Finset.sum_congr rfl fun cu _ => this cu, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_mul, Finset.sum_mul]
    rw [hA, hB]
    ring

/-- From (U3): for `H ≠ ∅` and `β ≥ 3`, `f_H(β) ≤ -1 - (β - 2)`. -/
lemma s088f_le (In F : Finset ι) (P : Finset (ι × ι)) (H : Finset ι)
    (hc : s088FormCond In F P H) (hH : H.Nonempty) {β : ℝ} (hβ : 3 ≤ β) :
    s088f In F P H β ≤ -1 - (β - 2) := by
  obtain ⟨a, c, d, -, hf⟩ := s088f_poly In F P H
  obtain ⟨h2, hmono, hnc⟩ := hc
  have hf2 := hf 2
  -- `c - 4a ≤ 0`
  have hslope : (c : ℝ) - 4 * a ≤ 0 := by
    by_contra hpos
    push Not at hpos
    set t : ℝ := ((c : ℝ) - 4 * a) / (2 * (a + 1)) with ht
    have ht0 : 0 < t := by rw [ht]; positivity
    have hle := hmono (Set.mem_Ici.2 (le_refl 2)) (Set.mem_Ici.2 (by linarith : (2 : ℝ) ≤ 2 + t))
      (by linarith : (2 : ℝ) ≤ 2 + t)
    rw [hf, hf] at hle
    have hkey : (a : ℝ) * t < (c : ℝ) - 4 * a := by
      rw [ht, mul_div_assoc', div_lt_iff₀ (by positivity)]
      have : (0 : ℝ) ≤ a := by positivity
      nlinarith
    nlinarith
  -- `a ≥ 1` or `c ≤ -1`
  have hcases : 1 ≤ a ∨ (c : ℝ) ≤ -1 := by
    rcases Nat.eq_zero_or_pos a with ha | ha
    · right
      subst ha
      have hc0 : c ≤ 0 := by
        have : (c : ℝ) ≤ 0 := by simpa using hslope
        exact_mod_cast this
      have hcne : c ≠ 0 := by
        rintro rfl
        obtain ⟨β1, β2, hne⟩ := hnc hH
        apply hne; rw [hf, hf]; simp
      have : c ≤ -1 := by omega
      exact_mod_cast this
    · exact Or.inl ha
  have hid : s088f In F P H β = s088f In F P H 2 + ((c : ℝ) - 4 * a) * (β - 2) -
      a * (β - 2) ^ 2 := by rw [hf, hf]; ring
  rw [hid]
  have hb : 1 ≤ β - 2 := by linarith
  rcases hcases with ha | hc1
  · have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
    nlinarith
  · have ha0 : (0 : ℝ) ≤ a := by positivity
    nlinarith

/-! ## Moving one coordinate -/

/-- Without a loop at `u`, `Q` is affine in the coordinate `u`. -/
lemma s088Q_affine (In : Finset ι) (P : Finset (ι × ι)) {u : ι} (hu : (u, u) ∉ P) (ξ : ι → ℝ)
    (a b l : ℝ) :
    s088Q In P (Function.update ξ u ((1 - l) * a + l * b)) =
      (1 - l) * s088Q In P (Function.update ξ u a) + l * s088Q In P (Function.update ξ u b) := by
  unfold s088Q
  have h1 : ∀ v ∈ In, Function.update ξ u ((1 - l) * a + l * b) v =
      (1 - l) * Function.update ξ u a v + l * Function.update ξ u b v := by
    intro v _
    by_cases hv : v = u
    · subst hv; simp
    · simp [Function.update_of_ne hv]; ring
  have h2 : ∀ cu ∈ P, Function.update ξ u ((1 - l) * a + l * b) cu.1 *
      Function.update ξ u ((1 - l) * a + l * b) cu.2 =
      (1 - l) * (Function.update ξ u a cu.1 * Function.update ξ u a cu.2) +
        l * (Function.update ξ u b cu.1 * Function.update ξ u b cu.2) := by
    intro cu hcu
    by_cases hx : cu.1 = u <;> by_cases hy : cu.2 = u
    · exact absurd (by rw [show cu = (u, u) from Prod.ext hx hy] at hcu; exact hcu) hu
    · rw [hx]; simp [Function.update_of_ne hy]; ring
    · rw [hy]; simp [Function.update_of_ne hx]; ring
    · simp [Function.update_of_ne hx, Function.update_of_ne hy]; ring
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum]
  ring

/-- Without a loop at `u`, on `[lo, hi]` the coordinate `u` can be moved to an end. -/
lemma s088Q_end (In : Finset ι) (P : Finset (ι × ι)) {u : ι} (hu : (u, u) ∉ P) (ξ : ι → ℝ)
    {lo hi : ℝ} (hlo : lo ≤ ξ u) (hhi : ξ u ≤ hi) :
    s088Q In P ξ ≤ s088Q In P (Function.update ξ u lo) ∨
      s088Q In P ξ ≤ s088Q In P (Function.update ξ u hi) := by
  rcases eq_or_lt_of_le (hlo.trans hhi) with heq | hlt
  · left
    have : ξ u = lo := le_antisymm (heq ▸ hhi) hlo
    rw [← this, Function.update_eq_self]
  · set l := (ξ u - lo) / (hi - lo) with hl
    have hl0 : 0 ≤ l := div_nonneg (by linarith) (by linarith)
    have hl1 : l ≤ 1 := by rw [hl, div_le_one (by linarith)]; linarith
    have ht : ξ u = (1 - l) * lo + l * hi := by
      rw [hl]; field_simp; ring
    have hQ := s088Q_affine In P hu ξ lo hi l
    rw [← ht, Function.update_eq_self] at hQ
    by_cases h : s088Q In P (Function.update ξ u lo) ≤ s088Q In P (Function.update ξ u hi)
    · right; rw [hQ]; nlinarith
    · left; push Not at h; rw [hQ]; nlinarith

/-- With a loop at `u` (and `ξ ≥ 0` on `In`), `Q` decreases in the coordinate `u` beyond `1/2`. -/
lemma s088Q_loop (In : Finset ι) (P : Finset (ι × ι)) (hP : P ⊆ In ×ˢ In) {u : ι}
    (hu : (u, u) ∈ P) (ξ : ι → ℝ) (hξ : ∀ v ∈ In, 0 ≤ ξ v) {lo : ℝ} (hlo : 1 / 2 ≤ lo)
    (ht : lo ≤ ξ u) : s088Q In P ξ ≤ s088Q In P (Function.update ξ u lo) := by
  have huIn : u ∈ In := (Finset.mem_product.1 (hP hu)).1
  set η := Function.update ξ u lo with hη
  have hη0 : ∀ v ∈ In, 0 ≤ η v := by
    intro v hv; by_cases h : v = u
    · subst h; simp [hη]; linarith
    · simp [hη, Function.update_of_ne h, hξ v hv]
  have hle : ∀ v, η v ≤ ξ v := by
    intro v; by_cases h : v = u
    · subst h; simp [hη, ht]
    · simp [hη, Function.update_of_ne h]
  unfold s088Q
  have h1 : ∑ v ∈ In, ξ v - ∑ v ∈ In, η v = ξ u - lo := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single u]
    · simp [hη]
    · intro v _ hv; simp [hη, Function.update_of_ne hv]
    · intro h; exact absurd huIn h
  have hd : ∀ cu ∈ P, 0 ≤ ξ cu.1 * ξ cu.2 - η cu.1 * η cu.2 := by
    intro cu hcu
    have hm := Finset.mem_product.1 (hP hcu)
    have := mul_le_mul (hle cu.1) (hle cu.2) (hη0 _ hm.2) ((hη0 _ hm.1).trans (hle cu.1))
    linarith
  have h2 : ξ u * ξ u - lo * lo ≤ ∑ cu ∈ P, ξ cu.1 * ξ cu.2 - ∑ cu ∈ P, η cu.1 * η cu.2 := by
    rw [← Finset.sum_sub_distrib]
    have := Finset.single_le_sum hd hu
    simpa [hη] using this
  nlinarith

/-- **The vertex.** Moving the coordinates of `T ⊆ In` one at a time: those with a loop in `P`
to their lower end, the others to an end where `Q` is not smaller. -/
lemma s088_vertex (In F : Finset ι) (P : Finset (ι × ι)) (hP : P ⊆ In ×ˢ In)
    (hZ : ∀ u, (u, u) ∈ P → u ∈ F) {lof lo β : ℝ} (hlo : 0 ≤ lo) (hlof : 1 / 2 ≤ lof)
    (T : Finset ι) (hT : T ⊆ In) (ξ : ι → ℝ)
    (hξ : ∀ u ∈ In, (if u ∈ F then lof else lo) ≤ ξ u ∧ ξ u ≤ β) :
    ∃ ξ' : ι → ℝ, (∀ u ∈ In, (if u ∈ F then lof else lo) ≤ ξ' u ∧ ξ' u ≤ β) ∧
      (∀ u ∈ T, ((u, u) ∈ P → ξ' u = lof) ∧
        ((u, u) ∉ P → ξ' u = (if u ∈ F then lof else lo) ∨ ξ' u = β)) ∧
      s088Q In P ξ ≤ s088Q In P ξ' := by
  induction T using Finset.induction_on with
  | empty => exact ⟨ξ, hξ, by simp, le_refl _⟩
  | insert u T huT ih =>
    obtain ⟨ξ', hbox, hvert, hQ⟩ := ih (fun v hv => hT (Finset.mem_insert_of_mem hv))
    have huIn : u ∈ In := hT (Finset.mem_insert_self u T)
    have hnn : ∀ v ∈ In, 0 ≤ ξ' v := by
      intro v hv
      have := (hbox v hv).1
      split_ifs at this <;> linarith
    -- the new point and its properties
    have hgood : ∀ t : ℝ, (if u ∈ F then lof else lo) ≤ t → t ≤ β →
        s088Q In P ξ' ≤ s088Q In P (Function.update ξ' u t) →
        ((u, u) ∈ P → t = lof) → ((u, u) ∉ P → t = (if u ∈ F then lof else lo) ∨ t = β) →
        ∃ ξ'' : ι → ℝ, (∀ v ∈ In, (if v ∈ F then lof else lo) ≤ ξ'' v ∧ ξ'' v ≤ β) ∧
          (∀ v ∈ insert u T, ((v, v) ∈ P → ξ'' v = lof) ∧
            ((v, v) ∉ P → ξ'' v = (if v ∈ F then lof else lo) ∨ ξ'' v = β)) ∧
          s088Q In P ξ ≤ s088Q In P ξ'' := by
      intro t ht1 ht2 hQt hl hnl
      refine ⟨Function.update ξ' u t, fun v hv => ?_, fun v hv => ?_, hQ.trans hQt⟩
      · by_cases h : v = u
        · subst h; simp [ht1, ht2]
        · simp only [Function.update_of_ne h]; exact hbox v hv
      · by_cases h : v = u
        · subst h; simp only [Function.update_self]; exact ⟨hl, hnl⟩
        · simp only [Function.update_of_ne h]
          exact hvert v ((Finset.mem_insert.1 hv).resolve_left h)
    by_cases hloop : (u, u) ∈ P
    · have huF := hZ u hloop
      have hlb : lof ≤ ξ' u := by simpa [huF] using (hbox u huIn).1
      refine hgood lof (by simp [huF]) (hlb.trans (hbox u huIn).2)
        (s088Q_loop In P hP hloop ξ' hnn hlof hlb) (fun _ => rfl) (fun h => absurd hloop h)
    · rcases s088Q_end In P hloop ξ' (hbox u huIn).1 (hbox u huIn).2 with h | h
      · exact hgood _ le_rfl ((hbox u huIn).1.trans (hbox u huIn).2) h
          (fun h' => absurd h' hloop) (fun _ => Or.inl rfl)
      · exact hgood _ ((hbox u huIn).1.trans (hbox u huIn).2) le_rfl h
          (fun h' => absurd h' hloop) (fun _ => Or.inr rfl)

omit [DecidableEq ι] in
/-- **Lipschitz bound.** -/
lemma s088Q_lip (In : Finset ι) (P : Finset (ι × ι)) (hP : P ⊆ In ×ˢ In) (ξ η : ι → ℝ)
    {ε Bd : ℝ} (hd : ∀ u ∈ In, |ξ u - η u| ≤ ε) (hb : ∀ u ∈ In, |ξ u| ≤ Bd ∧ |η u| ≤ Bd) :
    s088Q In P ξ ≤ s088Q In P η + ((In.card : ℝ) * ε + (In.card : ℝ) ^ 2 * (2 * Bd * ε)) := by
  have hε : 0 ≤ ε ∨ In = ∅ := by
    rcases In.eq_empty_or_nonempty with h | ⟨u, hu⟩
    · exact Or.inr h
    · exact Or.inl ((abs_nonneg _).trans (hd u hu))
  have hBd : 0 ≤ Bd ∨ In = ∅ := by
    rcases In.eq_empty_or_nonempty with h | ⟨u, hu⟩
    · exact Or.inr h
    · exact Or.inl ((abs_nonneg _).trans (hb u hu).1)
  rcases In.eq_empty_or_nonempty with hIn | hIn
  · have : P = ∅ := Finset.subset_empty.1 (by simpa [hIn] using hP)
    simp [s088Q, hIn, this]
  have hε0 := hε.resolve_right hIn.ne_empty
  have hB0 := hBd.resolve_right hIn.ne_empty
  unfold s088Q
  have h1 : ∑ u ∈ In, ξ u - ∑ u ∈ In, η u ≤ In.card * ε := by
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ u ∈ In, ε := Finset.sum_le_sum fun u hu => (le_abs_self _).trans (hd u hu)
      _ = _ := by simp
  have h2 : ∑ cu ∈ P, η cu.1 * η cu.2 - ∑ cu ∈ P, ξ cu.1 * ξ cu.2 ≤ P.card * (2 * Bd * ε) := by
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ cu ∈ P, 2 * Bd * ε := Finset.sum_le_sum fun cu hcu => by
          have hm := Finset.mem_product.1 (hP hcu)
          have e1 := hd _ hm.1
          have e2 := hd _ hm.2
          have b1 := (hb _ hm.1).2
          have b2 := (hb _ hm.2).1
          have : η cu.1 * η cu.2 - ξ cu.1 * ξ cu.2 =
              (η cu.1 - ξ cu.1) * ξ cu.2 + η cu.1 * (η cu.2 - ξ cu.2) := by ring
          rw [this]
          have t1 : |(η cu.1 - ξ cu.1) * ξ cu.2| ≤ ε * Bd := by
            rw [abs_mul, abs_sub_comm]
            exact mul_le_mul e1 b2 (abs_nonneg _) hε0
          have t2 : |η cu.1 * (η cu.2 - ξ cu.2)| ≤ Bd * ε := by
            rw [abs_mul, abs_sub_comm]
            exact mul_le_mul b1 e2 (abs_nonneg _) hB0
          have := abs_add_le ((η cu.1 - ξ cu.1) * ξ cu.2) (η cu.1 * (η cu.2 - ξ cu.2))
          have := le_abs_self ((η cu.1 - ξ cu.1) * ξ cu.2 + η cu.1 * (η cu.2 - ξ cu.2))
          linarith
      _ = _ := by simp
  have hcard : (P.card : ℝ) ≤ (In.card : ℝ) ^ 2 := by
    have := Finset.card_le_card hP
    rw [Finset.card_product] at this
    rw [sq]; exact_mod_cast this
  have : (P.card : ℝ) * (2 * Bd * ε) ≤ (In.card : ℝ) ^ 2 * (2 * Bd * ε) :=
    mul_le_mul_of_nonneg_right hcard (by positivity)
  linarith

/-- **The form on the box** (Step 5 of the proof of Theorem 88): under (U3), `Q ≤ -1/2` on the
box. -/
theorem s088_form_bound (In F : Finset ι) (P : Finset (ι × ι)) (hP : P ⊆ In ×ˢ In)
    (hZ : ∀ u, (u, u) ∈ P → u ∈ F)
    (hcond : ∀ H ⊆ In, (∀ u ∈ H, (u, u) ∉ P) → s088FormCond In F P H)
    {ε β lof lo : ℝ} (hε : ε ≤ 1 / (10 * ((In.card : ℝ) + 1) ^ 2)) (hβ : 3 ≤ β)
    (hlof : |lof - 1| ≤ ε) (hlo0 : 0 ≤ lo) (hlo : lo ≤ ε) (ξ : ι → ℝ)
    (hξ : ∀ u ∈ In, (if u ∈ F then lof else lo) ≤ ξ u ∧ ξ u ≤ β) :
    s088Q In P ξ ≤ -1 / 2 := by
  set m : ℝ := (In.card : ℝ) with hm
  have hm0 : 0 ≤ m := by positivity
  have hε0 : 0 ≤ ε := hlo0.trans hlo
  have hε1 : ε ≤ 1 / 10 := by
    refine hε.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hεm1 : m * ε ≤ 1 / 10 := by
    have : m * ε ≤ m * (1 / (10 * (m + 1) ^ 2)) := mul_le_mul_of_nonneg_left hε hm0
    have h2 : m * (1 / (10 * (m + 1) ^ 2)) ≤ 1 / 10 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have hεm2 : m ^ 2 * ε ≤ 1 / 10 := by
    have : m ^ 2 * ε ≤ m ^ 2 * (1 / (10 * (m + 1) ^ 2)) :=
      mul_le_mul_of_nonneg_left hε (by positivity)
    have h2 : m ^ 2 * (1 / (10 * (m + 1) ^ 2)) ≤ 1 / 10 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have hlof1 : 1 / 2 ≤ lof := by have := (abs_le.1 hlof).1; linarith
  have hlof2 : lof ≤ 2 := by have := (abs_le.1 hlof).2; linarith
  obtain ⟨ξ', hbox, hvert, hQ⟩ :=
    s088_vertex In F P hP hZ hlo0 hlof1 In (subset_refl _) ξ hξ
  set H := In.filter (fun u => (u, u) ∉ P ∧ ξ' u = β) with hH
  have hHsub : H ⊆ In := Finset.filter_subset _ _
  have hHloop : ∀ u ∈ H, (u, u) ∉ P := fun u hu => (Finset.mem_filter.1 hu).2.1
  -- the vertex is within `ε` of the point of `f_H`
  have hclose : ∀ u ∈ In, |ξ' u - s088pt F H β u| ≤ ε := by
    intro u hu
    by_cases huH : u ∈ H
    · have := (Finset.mem_filter.1 huH).2.2
      simp [s088pt, huH, this, hε0]
    · have hval : ξ' u = (if u ∈ F then lof else lo) := by
        by_cases hloop : (u, u) ∈ P
        · rw [(hvert u hu).1 hloop, if_pos (hZ u hloop)]
        · rcases (hvert u hu).2 hloop with h | h
          · exact h
          · exact absurd (Finset.mem_filter.2 ⟨hu, hloop, h⟩) huH
      rw [hval]
      by_cases huF : u ∈ F
      · simp [s088pt, huH, huF, hlof]
      · simp [s088pt, huH, huF, abs_of_nonneg hlo0, hlo]
  have hpt_eq : s088Q In P (s088pt F H β) = s088f In F P H β := rfl
  rcases H.eq_empty_or_nonempty with hHe | hHne
  · -- `H = ∅`: all coordinates at most `2`
    have hb : ∀ u ∈ In, |ξ' u| ≤ 2 ∧ |s088pt F H β u| ≤ 2 := by
      intro u hu
      have hval : ξ' u = (if u ∈ F then lof else lo) := by
        by_cases hloop : (u, u) ∈ P
        · rw [(hvert u hu).1 hloop, if_pos (hZ u hloop)]
        · rcases (hvert u hu).2 hloop with h | h
          · exact h
          · have hmem : u ∈ H := Finset.mem_filter.2 ⟨hu, hloop, h⟩
            rw [hHe] at hmem; simp at hmem
      rw [hval]
      constructor
      · split_ifs
        · rw [abs_of_nonneg (by linarith)]; exact hlof2
        · rw [abs_of_nonneg hlo0]; linarith
      · simp only [s088pt, hHe, Finset.notMem_empty, if_false]
        split_ifs <;> norm_num
    have hlip := s088Q_lip In P hP ξ' (s088pt F H β) hclose hb
    have hf2 : s088f In F P H β = s088f In F P H 2 := by
      unfold s088f; congr 1; funext u; simp [s088pt, hHe]
    have hc := (hcond H hHsub hHloop).1
    rw [hpt_eq, hf2] at hlip
    have : m * ε + m ^ 2 * (2 * 2 * ε) ≤ 1 / 2 := by nlinarith
    linarith
  · -- `H ≠ ∅`: `f_H(β) ≤ -1 - (β - 2)`
    have hb : ∀ u ∈ In, |ξ' u| ≤ β ∧ |s088pt F H β u| ≤ β := by
      intro u hu
      have h1 := hbox u hu
      constructor
      · rw [abs_of_nonneg (by split_ifs at h1 <;> linarith [h1.1])]; exact h1.2
      · simp only [s088pt]
        split_ifs
        · rw [abs_of_nonneg (by linarith)]
        · norm_num; linarith
        · norm_num; linarith
    have hlip := s088Q_lip In P hP ξ' (s088pt F H β) hclose hb
    have hf := s088f_le In F P H (hcond H hHsub hHloop) hHne hβ
    rw [hpt_eq] at hlip
    have h3 : m ^ 2 * (2 * β * ε) ≤ β / 5 := by
      have := mul_le_mul_of_nonneg_left hεm2 (by linarith : (0 : ℝ) ≤ 2 * β)
      nlinarith
    linarith

end Modal.Random
