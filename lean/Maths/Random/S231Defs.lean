import Maths.Random.S235Pair

/-!
# S231, part 2 (Theorem 229 for the siblings `τ₂'`, `τ₂''`): the configurations

Source: `thesis/statements/231-the-siblings-of-the-bounded-type.md`, "The configurations" and
"Proof of (a)"; monograph chapter 14 (`\stno{231}`).

The configurations are those of Theorem 235 in Lean (`Maths/Random/S235Defs.lean`): tuples
`ω = (D₀, E₀, {p}, {q})` of pairwise disjoint sets of sizes `(k - 1, m - 1, 1, 1)`,
`D = D₀ ∪ {p}` (`s235_D`), `E⁺ = E₀ ∪ {q}` (`s235_E`), `U = D ∪ E⁺`. A flag `f` chooses the
type: `f = true` is `τ₂''` (`p = r ∈ D`, `q = y ∈ E`, and `E⁺` is the set `E` of the book);
`f = false` is `τ₂'` (`p = y ∈ D`, `q = r`, a point outside `D ∪ E`, and `E₀` is the set `E`).

* `s231_spec f ω` (the event `F_ω`, counted by `Y`): the event `s235_spec ω` of Theorem 235 with
  one arrow prescribed present instead of absent (`s231_arr`): the arrow `p → q` for `τ₂''`,
  the arrow `q → p` for `τ₂'`. So for `τ₂''`: no arrow from `D ∪ E` into `D`, `y` has no arrow
  into `E`, `r → y` is the only arrow from `r` into `E`, every other point has an arrow into
  `D`. For `τ₂'`: no arrow from `D ∪ E₀` into `D`, `r → y` is the only arrow from `r` into `D`,
  `r` and `y` have no arrow into `E₀ ∪ {r}`, every other point has an arrow into `D`.
  (The book's (C1)–(C4) with `r` seeing no point of `D \ {y}`, resp. of `E \ {y}`, and for
  `τ₂'` also `y ↛ r`; `E` prescribed as a set.)
* `s231_specZ f ω` (counted by `Z`): moreover every point outside `U` has an arrow into `E₀`
  (this implies the book's (C5)).
* `s231_pr_spec`, `s231_pr_specZ`: their exact probabilities.
* `s231_realises`: on the event of `Z` and the event `H` of Theorem 228, under the valuation
  true exactly on `D`, the point `r` has the type `τ₂''`, resp. `τ₂'` (the book's "Lemma 1 of
  Theorem 229 with the changes forced by the position of `d*`").
-/

namespace Modal.S231

open Finset Modal.Random Modal.S045 Modal.GenSM Modal.S229B Modal.S235

variable {n : ℕ}

/-- The arrow that is prescribed present: `p → q` (`τ₂''`) or `q → p` (`τ₂'`). -/
def s231_arr (f : Bool) (ω : Fin 4 → Finset (Fin n)) : Finset (Fin n × Fin n) :=
  if f then ω 2 ×ˢ ω 3 else ω 3 ×ˢ ω 2

/-- The event `F_ω`. -/
def s231_spec (f : Bool) (ω : Fin 4 → Finset (Fin n)) : Spec n where
  U := s062U ω
  Pos := s231_arr f ω
  Neg := s235_Neg ω \ s231_arr f ω
  R := 1
  req := fun _ => ⟨true, s235_D ω, s062U ω⟩

/-- The event `F_ω` with "every point outside `U` has an arrow into `E₀`". -/
def s231_specZ (f : Bool) (ω : Fin 4 → Finset (Fin n)) : Spec n where
  U := s062U ω
  Pos := s231_arr f ω
  Neg := s235_Neg ω \ s231_arr f ω
  R := 2
  req := ![⟨true, s235_D ω, s062U ω⟩, ⟨true, ω 1, s062U ω⟩]

lemma s231_mem_arr {f : Bool} {ω : Fin 4 → Finset (Fin n)} {a b : Fin n} :
    (a, b) ∈ s231_arr f ω ↔ (f = true ∧ a ∈ ω 2 ∧ b ∈ ω 3) ∨ (f = false ∧ a ∈ ω 3 ∧ b ∈ ω 2) := by
  cases f <;> simp [s231_arr]

lemma s231_arr_sub (f : Bool) (ω : Fin 4 → Finset (Fin n)) : s231_arr f ω ⊆ s235_Neg ω := by
  rintro ⟨a, b⟩ h
  unfold s235_Neg
  rcases s231_mem_arr.1 h with ⟨-, ha, hb⟩ | ⟨-, ha, hb⟩
  · exact mem_union_right _ (mem_product.2 ⟨mem_union_left _ ha, s235_mem_E.2 (Or.inr hb)⟩)
  · exact mem_union_left _ (mem_product.2 ⟨s062_sub_U ω 3 ha, s235_mem_D.2 (Or.inr hb)⟩)

section cfg

variable {k m : ℕ} {ω : Fin 4 → Finset (Fin n)} {f : Bool}

lemma s231_card_arr (hω : ω ∈ s062Cfg n (s235_sz k m)) : (s231_arr f ω).card = 1 := by
  cases f <;> simp [s231_arr, card_product, s235_card2 hω, s235_card3 hω]

/-- The number of prescribed arrows. -/
lemma s231_card_PN (hω : ω ∈ s062Cfg n (s235_sz k m)) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    (s231_arr f ω).card + (s235_Neg ω \ s231_arr f ω).card = (k + m) * k + 2 * m := by
  rw [add_comm, card_sdiff_add_card_eq_card (s231_arr_sub f ω), s235_card_Neg hω hk hm]

lemma s231_card_Neg (hω : ω ∈ s062Cfg n (s235_sz k m)) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    (s235_Neg ω \ s231_arr f ω).card + 1 = (k + m) * k + 2 * m := by
  have := s231_card_PN (f := f) hω hk hm
  rw [s231_card_arr hω] at this
  omega

lemma s231_valid (f : Bool) (ω : Fin 4 → Finset (Fin n)) : (s231_spec f ω).Valid where
  pos_sub := (s231_arr_sub f ω).trans (s235_neg_sub ω)
  neg_sub := sdiff_subset.trans (s235_neg_sub ω)
  X_sub := fun _ => s235_D_sub_U ω
  disj := disjoint_sdiff

lemma s231_validZ (f : Bool) (ω : Fin 4 → Finset (Fin n)) : (s231_specZ f ω).Valid where
  pos_sub := (s231_arr_sub f ω).trans (s235_neg_sub ω)
  neg_sub := sdiff_subset.trans (s235_neg_sub ω)
  X_sub := fun r => by
    fin_cases r
    · exact s235_D_sub_U ω
    · exact s062_sub_U ω 1
  disj := disjoint_sdiff

end cfg

/-! ## The exact probabilities -/

/-- The requirements are those of Theorem 235. -/
lemma s231_E_eq (f : Bool) (ω : Fin 4 → Finset (Fin n)) (v : Fin n) :
    (s231_spec f ω).E v = (s235_spec ω).E v := rfl

lemma s231_holds_iff (f : Bool) (ω : Fin 4 → Finset (Fin n)) (x : Fin n × Fin n → Bool) :
    (s231_spec f ω).Holds x ↔ (s231_spec f ω).Core x := by
  refine ⟨Spec.holds_core, fun h => ⟨h.1, fun v => ?_⟩⟩
  by_cases hv : v ∈ s062U ω
  · intro r hr
    have hr' : r ∈ (s235_spec ω).act v := hr
    rw [s235_act_in hv] at hr'; exact absurd hr' (notMem_empty _)
  · exact h.2 v (mem_sdiff.2 ⟨mem_univ _, hv⟩)

lemma s231_actZ_out {f : Bool} {ω : Fin 4 → Finset (Fin n)} {v : Fin n} (hv : v ∉ s062U ω) :
    (s231_specZ f ω).act v = univ := by
  unfold Spec.act
  refine filter_true_of_mem fun r _ => ?_
  fin_cases r
  · exact hv
  · exact hv

lemma s231_actZ_in {f : Bool} {ω : Fin 4 → Finset (Fin n)} {v : Fin n} (hv : v ∈ s062U ω) :
    (s231_specZ f ω).act v = ∅ := by
  unfold Spec.act
  refine filter_false_of_mem fun r _ => ?_
  fin_cases r
  · exact not_not.2 hv
  · exact not_not.2 hv

lemma s231_holdsZ_iff (f : Bool) (ω : Fin 4 → Finset (Fin n)) (x : Fin n × Fin n → Bool) :
    (s231_specZ f ω).Holds x ↔ (s231_specZ f ω).Core x := by
  refine ⟨Spec.holds_core, fun h => ⟨h.1, fun v => ?_⟩⟩
  by_cases hv : v ∈ s062U ω
  · intro r hr; rw [s231_actZ_in hv] at hr; exact absurd hr (notMem_empty _)
  · exact h.2 v (mem_sdiff.2 ⟨mem_univ _, hv⟩)

/-- `F_ω` is implied by the event of `s231_specZ`. -/
lemma s231_holds_of_Z {f : Bool} {ω : Fin 4 → Finset (Fin n)} {x : Fin n × Fin n → Bool}
    (h : (s231_specZ f ω).Holds x) : (s231_spec f ω).Holds x := by
  refine ⟨h.1, fun v r hr => ?_⟩
  by_cases hv : v ∈ s062U ω
  · have hr' : r ∈ (s235_spec ω).act v := hr
    rw [s235_act_in hv] at hr'; exact absurd hr' (notMem_empty _)
  · have := h.2 v (0 : Fin 2) (by rw [s231_actZ_out hv]; exact mem_univ _)
    exact this

section prob

variable {k m : ℕ} {ω : Fin 4 → Finset (Fin n)} {f : Bool}

/-- **The probability of `F_ω`**: as for Theorem 235. -/
theorem s231_pr_spec (hω : ω ∈ s062Cfg n (s235_sz k m)) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    pr (1 / 2) (s231_spec f ω).Holds = s235_pi n k m := by
  rw [pr_congr (s231_holds_iff f ω), gsm_pr_core _ (s231_valid f ω)]
  have hprod : ∏ v ∈ univ \ (s231_spec f ω).U, pr (1 / 2) ((s231_spec f ω).E v) =
      (1 - (1 / 2 : ℝ) ^ k) ^ (n - (k + m)) := by
    calc ∏ v ∈ univ \ (s231_spec f ω).U, pr (1 / 2) ((s231_spec f ω).E v)
        = ∏ _v ∈ univ \ s062U ω, (1 - (1 / 2 : ℝ) ^ k) :=
          Finset.prod_congr rfl fun v hv => s235_pr_E hω hk (mem_sdiff.1 hv).2
      _ = _ := by rw [Finset.prod_const, s235_card_out hω hk hm]
  rw [hprod]
  change (1 / 2 : ℝ) ^ (s231_arr f ω).card * (1 - 1 / 2 : ℝ) ^ (s235_Neg ω \ s231_arr f ω).card *
    _ = _
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← pow_add, s231_card_PN hω hk hm]
  rfl

lemma s231_pr_core (hω : ω ∈ s062Cfg n (s235_sz k m)) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    pr (1 / 2) (s231_spec f ω).Core = s235_pi n k m := by
  rw [← s231_pr_spec (f := f) hω hk hm]; exact (pr_congr (s231_holds_iff f ω)).symm

lemma s231_pr_EZ (hω : ω ∈ s062Cfg n (s235_sz k m)) (hk : 1 ≤ k) {v : Fin n}
    (hv : v ∉ s062U ω) :
    pr (1 / 2) ((s231_specZ f ω).E v) =
      (1 - (1 / 2 : ℝ) ^ k) * (1 - (1 / 2 : ℝ) ^ (m - 1)) := by
  have hDE1 : Disjoint (s235_D ω) (ω 1) := by
    unfold s235_D
    exact disjoint_union_left.2 ⟨s235_disj hω (by decide), s235_disj hω (by decide)⟩
  have hd : ∀ r ∈ (s231_specZ f ω).act v, ∀ r' ∈ (s231_specZ f ω).act v, r ≠ r' →
      Disjoint (((s231_specZ f ω).req r).H v) (((s231_specZ f ω).req r').H v) := by
    intro r _ r' _ hrr'
    have hX : ∀ r : Fin 2, v ∉ ((s231_specZ f ω).req r).X := fun r h =>
      hv ((s231_validZ f ω).X_sub r h)
    refine gsm_H_disj _ _ (hX r) fun _ => ?_
    fin_cases r <;> fin_cases r'
    · exact absurd rfl hrr'
    · exact hDE1
    · exact hDE1.symm
    · exact absurd rfl hrr'
  rw [gsm_pr_E_eq _ _ hd, s231_actZ_out hv]
  change ∏ r : Fin 2, (1 - (1 - 1 / 2 : ℝ) ^
    ((![(⟨true, s235_D ω, s062U ω⟩ : Req n), ⟨true, ω 1, s062U ω⟩] r).X).card) = _
  rw [Fin.prod_univ_two]
  change (1 - (1 - 1 / 2 : ℝ) ^ (s235_D ω).card) * (1 - (1 - 1 / 2 : ℝ) ^ (ω 1).card) = _
  rw [s235_card_D hω hk, s235_card1 hω]; norm_num

/-- **The probability of the event of `Z`.** -/
theorem s231_pr_specZ (hω : ω ∈ s062Cfg n (s235_sz k m)) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    pr (1 / 2) (s231_specZ f ω).Holds = (1 / 2 : ℝ) ^ ((k + m) * k + 2 * m) *
      ((1 - (1 / 2 : ℝ) ^ k) * (1 - (1 / 2 : ℝ) ^ (m - 1))) ^ (n - (k + m)) := by
  rw [pr_congr (s231_holdsZ_iff f ω), gsm_pr_core _ (s231_validZ f ω)]
  have hprod : ∏ v ∈ univ \ (s231_specZ f ω).U, pr (1 / 2) ((s231_specZ f ω).E v) =
      ((1 - (1 / 2 : ℝ) ^ k) * (1 - (1 / 2 : ℝ) ^ (m - 1))) ^ (n - (k + m)) := by
    calc ∏ v ∈ univ \ (s231_specZ f ω).U, pr (1 / 2) ((s231_specZ f ω).E v)
        = ∏ _v ∈ univ \ s062U ω, ((1 - (1 / 2 : ℝ) ^ k) * (1 - (1 / 2 : ℝ) ^ (m - 1))) :=
          Finset.prod_congr rfl fun v hv => s231_pr_EZ hω hk (mem_sdiff.1 hv).2
      _ = _ := by rw [Finset.prod_const, s235_card_out hω hk hm]
  rw [hprod]
  change (1 / 2 : ℝ) ^ (s231_arr f ω).card * (1 - 1 / 2 : ℝ) ^ (s235_Neg ω \ s231_arr f ω).card *
    _ = _
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← pow_add, s231_card_PN hω hk hm]

end prob

/-! ## A good configuration realises the type -/

open Modal.S236 Modal.S228 Modal.S232 Modal.S229 Modal.S233

/-- The type of the flag: `τ₂''` (`true`) or `τ₂'` (`false`). -/
def s231_type (f : Bool) : T3 := if f then tau2'' else tau2'

/-- **Lemma 1 for the siblings**: on the event of `Z` and `H`, under the valuation true exactly
on `D`, the point `p` (`τ₂''`), resp. `q` (`τ₂'`), has the type. -/
theorem s231_realises {k m : ℕ} {f : Bool} {ω : Fin 4 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s235_sz k m)) {x : Fin n × Fin n → Bool}
    (h : (s231_specZ f ω).Holds x) (hH : HH (fun u v : Fin n => x (u, v) = true)) :
    ∃ V : ℕ → Set (Fin n), ∃ w,
      tp3 (fun u v : Fin n => x (u, v) = true) V w = s231_type f := by
  classical
  obtain ⟨⟨hpos, hneg⟩, hreq⟩ := h
  obtain ⟨p, hp⟩ := card_eq_one.1 (s235_card2 hω)
  obtain ⟨q, hq⟩ := card_eq_one.1 (s235_card3 hω)
  have hp2 : p ∈ ω 2 := by rw [hp]; exact mem_singleton_self _
  have hq3 : q ∈ ω 3 := by rw [hq]; exact mem_singleton_self _
  have hpD : p ∈ s235_D ω := s235_mem_D.2 (Or.inr hp2)
  have hqE : q ∈ s235_E ω := s235_mem_E.2 (Or.inr hq3)
  have hDE := Finset.disjoint_left.1 (s235_disj_DE hω)
  have hqD : q ∉ s235_D ω := fun h => hDE h hqE
  have hpq : p ≠ q := fun h => hqD (h ▸ hpD)
  have h2 : ∀ a, a ∈ ω 2 ↔ a = p := fun a => by rw [hp, mem_singleton]
  have h3 : ∀ a, a ∈ ω 3 ↔ a = q := fun a => by rw [hq, mem_singleton]
  set R : Fin n → Fin n → Prop := fun u v => x (u, v) = true with hR
  have hno : ∀ a b, (a, b) ∈ s235_Neg ω → (a, b) ∉ s231_arr f ω → ¬ R a b := fun a b h1 h2 hx => by
    have : x (a, b) = false := hneg _ (mem_sdiff.2 ⟨h1, h2⟩)
    have hx' : x (a, b) = true := hx
    rw [this] at hx'; exact Bool.false_ne_true hx'
  have hUDn : ∀ a ∈ s062U ω, ∀ d ∈ s235_D ω, (a, d) ∈ s235_Neg ω := fun a ha d hd =>
    s235_UD_neg ha hd
  have hpqE : ∀ a, (a = p ∨ a = q) → ∀ e ∈ s235_E ω, (a, e) ∈ s235_Neg ω := fun a ha e he => by
    unfold s235_Neg
    refine mem_union_right _ (mem_product.2 ⟨?_, he⟩)
    rcases ha with rfl | rfl
    · exact mem_union_left _ hp2
    · exact mem_union_right _ hq3
  have hseeD : ∀ v, v ∉ s062U ω → ∃ d ∈ s235_D ω, R v d := by
    intro v hv
    obtain ⟨i, hi, hx⟩ := hreq v (0 : Fin 2) (by rw [s231_actZ_out hv]; exact mem_univ _)
    have hi' : i ∈ ({v} : Finset (Fin n)) ×ˢ s235_D ω := hi
    obtain ⟨hi1, hi2⟩ := mem_product.1 hi'
    rw [mem_singleton] at hi1
    exact ⟨i.2, hi2, by rw [← hi1]; exact hx⟩
  have hseeE : ∀ v, v ∉ s062U ω → ∃ e ∈ ω 1, R v e := by
    intro v hv
    obtain ⟨i, hi, hx⟩ := hreq v (1 : Fin 2) (by rw [s231_actZ_out hv]; exact mem_univ _)
    have hi' : i ∈ ({v} : Finset (Fin n)) ×ˢ ω 1 := hi
    obtain ⟨hi1, hi2⟩ := mem_product.1 hi'
    rw [mem_singleton] at hi1
    exact ⟨i.2, hi2, by rw [← hi1]; exact hx⟩
  have h1E : ∀ e ∈ ω 1, e ∈ s235_E ω := fun e he => s235_mem_E.2 (Or.inl he)
  have h1q : ∀ e ∈ ω 1, e ≠ q := fun e he h =>
    Finset.disjoint_left.1 (s235_disj hω (a := 1) (b := 3) (by decide)) he (h ▸ hq3)
  set D : Set (Fin n) := ↑(s235_D ω) with hDdef
  have C1 : ∀ u ∈ D, ∀ v ∈ D, ¬ R u v := by
    intro u hu v hv
    refine hno u v (hUDn u (s235_D_sub_U ω (mem_coe.1 hu)) v (mem_coe.1 hv)) fun ha => ?_
    rcases s231_mem_arr.1 ha with ⟨-, -, hb⟩ | ⟨-, ha', -⟩
    · exact hqD ((h3 v).1 hb ▸ mem_coe.1 hv)
    · exact hqD ((h3 u).1 ha' ▸ mem_coe.1 hu)
  have G : ∀ v, ∃ w, R v w ∧ (w ∉ D ∧ ¬ (w ∉ D ∧ ∀ d ∈ D, ¬ R w d)) := by
    intro v
    obtain ⟨w, hvw, hwp⟩ := hH v p
    exact ⟨w, hvw, fun h => C1 w h p (mem_coe.2 hpD) hwp,
      fun h => h.2 p (mem_coe.2 hpD) hwp⟩
  obtain ⟨hB0, hA, -, hB1⟩ := s233_types D C1 G
  have hcol : ∀ v, col (fun _ : ℕ => D) v = true ↔ v ∈ D := fun v => by simp [col]
  have hUcases : ∀ w, w ∈ s062U ω → w ∈ s235_D ω ∨ w ∈ ω 1 ∨ w = q := by
    intro w hw
    rw [s235_U_eq, mem_union, s235_mem_E] at hw
    rcases hw with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ((h3 w).1 h))
  cases f with
  | true =>
    -- `τ₂''` at `p`
    have hpqR : R p q := hpos _ (s231_mem_arr.2 (Or.inl ⟨rfl, hp2, hq3⟩))
    have hEin : ∀ w ∈ s235_E ω, (w ∉ D ∧ ∀ d ∈ D, ¬ R w d) := fun w hw =>
      ⟨fun h => hDE (mem_coe.1 h) hw, fun d hd => hno w d
        (hUDn w (s235_E_sub_U ω hw) d (mem_coe.1 hd)) fun ha => by
          rcases s231_mem_arr.1 ha with ⟨-, -, hb⟩ | ⟨hf, -, -⟩
          · exact hqD ((h3 d).1 hb ▸ mem_coe.1 hd)
          · cases hf⟩
    have hinE : ∀ w, (w ∉ D ∧ ∀ d ∈ D, ¬ R w d) → w ∈ s235_E ω := by
      rintro w ⟨hwD, hwno⟩
      by_contra hwE
      have hwU : w ∉ s062U ω := by
        rw [s235_U_eq, mem_union]; rintro (h | h)
        · exact hwD (mem_coe.2 h)
        · exact hwE h
      obtain ⟨d, hd, hx⟩ := hseeD w hwU
      exact hwno d (mem_coe.2 hd) hx
    have hqno : ∀ w, R q w → ¬ (w ∉ D ∧ ∀ d ∈ D, ¬ R w d) := fun w hqw hw =>
      hno q w (hpqE q (Or.inr rfl) w (hinE w hw)) (fun ha => by
        rcases s231_mem_arr.1 ha with ⟨-, ha', -⟩ | ⟨hf, -, -⟩
        · exact hpq ((h2 q).1 ha').symm
        · cases hf) hqw
    have hTA : ∀ w, R p w → w ∉ D → ¬ (w ∉ D ∧ ∀ d ∈ D, ¬ R w d) →
        tp2 R (fun _ => D) w = tA := by
      intro w _ hwD hwE
      have hwU : w ∉ s062U ω := fun hw => by
        rcases hUcases w hw with h | h | h
        · exact hwD (mem_coe.2 h)
        · exact hwE (hEin w (h1E w h))
        · exact hwE (hEin w (h ▸ hqE))
      obtain ⟨e, he, hx⟩ := hseeE w hwU
      exact hA w ⟨hwD, hwE⟩ ⟨e, hx, hEin e (h1E e he)⟩
    refine ⟨fun _ => D, p, tp3_eq (by
      rw [show (s231_type true).1 = true from rfl]
      exact (hcol p).2 (mem_coe.2 hpD)) fun t => ?_⟩
    simp only [s231_type, tau2'', ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · obtain ⟨w, hpw, hwT⟩ := G p
        exact ⟨w, hpw, hTA w hpw hwT.1 hwT.2⟩
      · exact ⟨q, hpqR, hB0 q (hEin q hqE) hqno⟩
    · rintro ⟨w, hpw, rfl⟩
      by_cases hw : w ∈ D
      · exact absurd hpw (C1 p (mem_coe.2 hpD) w hw)
      · by_cases hwE : ∀ d ∈ D, ¬ R w d
        · have hwEE := hinE w ⟨hw, hwE⟩
          rcases s235_mem_E.1 hwEE with h | h
          · refine absurd hpw (hno p w (hpqE p (Or.inl rfl) w hwEE) fun ha => ?_)
            rcases s231_mem_arr.1 ha with ⟨-, -, hb⟩ | ⟨hf, -, -⟩
            · exact h1q w h ((h3 w).1 hb)
            · cases hf
          · rw [(h3 w).1 h]
            exact Or.inr (hB0 q (hEin q hqE) hqno)
        · exact Or.inl (hTA w hpw hw fun h => hwE h.2)
  | false =>
    -- `τ₂'` at `q`
    have hqpR : R q p := hpos _ (s231_mem_arr.2 (Or.inr ⟨rfl, hq3, hp2⟩))
    have hEin : ∀ w ∈ ω 1, (w ∉ D ∧ ∀ d ∈ D, ¬ R w d) := fun w hw =>
      ⟨fun h => hDE (mem_coe.1 h) (h1E w hw), fun d hd => hno w d
        (hUDn w (s062_sub_U ω 1 hw) d (mem_coe.1 hd)) fun ha => by
          rcases s231_mem_arr.1 ha with ⟨hf, -, -⟩ | ⟨-, ha', -⟩
          · cases hf
          · exact h1q w hw ((h3 w).1 ha')⟩
    have hinE : ∀ w, (w ∉ D ∧ ∀ d ∈ D, ¬ R w d) → w ∈ ω 1 := by
      rintro w ⟨hwD, hwno⟩
      by_contra hwE
      by_cases hwU : w ∈ s062U ω
      · rcases hUcases w hwU with h | h | h
        · exact hwD (mem_coe.2 h)
        · exact hwE h
        · exact hwno p (mem_coe.2 hpD) (h ▸ hqpR)
      · obtain ⟨d, hd, hx⟩ := hseeD w hwU
        exact hwno d (mem_coe.2 hd) hx
    have hnoE : ∀ a, (a = p ∨ a = q) → ∀ w, R a w → ¬ (w ∉ D ∧ ∀ d ∈ D, ¬ R w d) :=
      fun a ha w haw hw =>
        hno a w (hpqE a ha w (h1E w (hinE w hw))) (fun har => by
          rcases s231_mem_arr.1 har with ⟨hf, -, -⟩ | ⟨-, -, hb⟩
          · cases hf
          · exact hw.1 ((h2 w).1 hb ▸ mem_coe.2 hpD)) haw
    have hqq : ¬ R q q := hno q q (hpqE q (Or.inr rfl) q hqE) fun har => by
      rcases s231_mem_arr.1 har with ⟨hf, -, -⟩ | ⟨-, -, hb⟩
      · cases hf
      · exact hpq ((h2 q).1 hb).symm
    have hTA : ∀ w, R q w → w ∉ D → ¬ (w ∉ D ∧ ∀ d ∈ D, ¬ R w d) →
        tp2 R (fun _ => D) w = tA := by
      intro w hqw hwD hwE
      have hwU : w ∉ s062U ω := fun hw => by
        rcases hUcases w hw with h | h | h
        · exact hwD (mem_coe.2 h)
        · exact hwE (hEin w h)
        · exact hqq (h ▸ hqw)
      obtain ⟨e, he, hx⟩ := hseeE w hwU
      exact hA w ⟨hwD, hwE⟩ ⟨e, hx, hEin e he⟩
    have hqDs : q ∉ D := fun h => hqD (mem_coe.1 h)
    refine ⟨fun _ => D, q, tp3_eq (by
      rw [show (s231_type false).1 = false from rfl, ← Bool.not_eq_true]
      exact fun h => hqDs ((hcol q).1 h)) fun t => ?_⟩
    simp only [s231_type, tau2', Bool.false_eq_true, ↓reduceIte, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · obtain ⟨w, hqw, hwT⟩ := G q
        exact ⟨w, hqw, hTA w hqw hwT.1 hwT.2⟩
      · exact ⟨p, hqpR, hB1 p (mem_coe.2 hpD) (hnoE p (Or.inl rfl))⟩
    · rintro ⟨w, hqw, rfl⟩
      by_cases hw : w ∈ D
      · have hwp : w = p := by
          by_contra hne
          refine hno q w (hUDn q (s062_sub_U ω 3 hq3) w (mem_coe.1 hw)) (fun har => ?_) hqw
          rcases s231_mem_arr.1 har with ⟨hf, -, -⟩ | ⟨-, -, hb⟩
          · cases hf
          · exact hne ((h2 w).1 hb)
        rw [hwp]
        exact Or.inr (hB1 p (mem_coe.2 hpD) (hnoE p (Or.inl rfl)))
      · by_cases hwE : ∀ d ∈ D, ¬ R w d
        · exact absurd ⟨hw, hwE⟩ (hnoE q (Or.inr rfl) w hqw)
        · exact Or.inl (hTA w hqw hw fun h => hwE h.2)

end Modal.S231
