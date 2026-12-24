import Maths.Random.PatSMFar
import Maths.Statements.S152

/-!
# S153, part 1: the data, validity and the first moment (pattern engine)

Theorem 153 (monograph Theorem A.31, appendix A1), at `p = 1/2`, as an instance of the pattern
engine (`Maths/Random/PatSM.lean`, `PatSMFar.lean`). A configuration is
`ω = ![S, C₁, C₂, V₁, V₂]` (`s062Cfg n ![k, a, a, m, m]`, parts `0, …, 4`).

**The division of the class by loops (a deviation from the book).** The book divides the
class `C₁ ∪ C₂ = Z(S) \ S` by the order of the points (condition (o)). Here instead the loops
are prescribed: **present at every point of `C₁`, absent at every point of `C₂`**. This costs
`2^{-2a}` in the probability of a configuration and gains `C(2a, a)` in their number (the
divisions are free), a net factor `C(2a, a) 4^{-a} ≥ 1/(2a+1)`, and `S` still determines the
configuration (`C₁` = the points of the class with a loop). It lets the configurations be all
tuples of disjoint sets, as the engine requires, with the shadow requirements on the parts.

* the prescribed arrows `A ω = F ω ∪ Δ(C₁) ∪ Δ(C₂)` (`s153A`): the forbidden arrows `F ω` of
  the book (`s120Forb s152P ω`: `S → S`, `C₁ → S`, `C₂ → S`, `C₁ → V₁`, `C₂ → V₂`, all absent)
  and the loops at `C₁` (present) and `C₂` (absent); `|A ω| = α = k² + 2ak + 2am + 2a`;
* the **requirements** `r : Fin 7` of a point `u` (`s153H`): `r < 5` an arrow from `u` into part
  `r` (other than the loop), `r = 5` an arrow from `C₁` to `u`, `r = 6` from `C₂` to `u` (the
  book's (d0)–(d4), (m1), (m2)). The points of the support have the book's subsets
  (`s153ReqIn`: `S`: into `C₁, C₂, V₁, V₂`; `C₁`: into `C₂, V₂` (into `C₁` by its loop);
  `C₂`: into `C₁`, `C₂ \ {u}`, `V₁`; `V₁`: all but (m1); `V₂`: all but (m2)), the outside points
  all seven (`s153Out`, with probability exactly `e₀ = (1 - 2^{-k})(1 - 2^{-a})⁴(1 - 2^{-m})²`);
* `s153_valid`: the data satisfy `PatData.Valid`;
* **`s153_pr_good_ge`** (the first moment): `Pr(Good ω) ≥ 2^{-α} ι e₀^{n-t}`,
  `ι = 1 - 7t 2^{-(k-1)}`, `t = k + 2a + 2m`: the prescribed arrows and the requirements of the
  support by a union bound (`PatSM.psm_pr_in_ge`; the requirements overlap, the arrows
  `C₁ → V₂` belong to (d4) and (m1), so there is no exact product; the book uses Harris), the
  outside points exactly.

Not reviewed by a person.
-/

namespace Modal.Random

open Finset Modal.S045 Modal.PatSM

variable {n : ℕ}

/-! ## The data -/

/-- The sizes `(k, a, a, m, m)` of `S, C₁, C₂, V₁, V₂`. -/
def s153S (k a m : ℕ) : Fin 5 → ℕ := ![k, a, a, m, m]

/-- The shadow requirements: into each part, and from `C₁`, from `C₂`. -/
def s153Rq : Fin 7 → Fin 5 × Bool :=
  ![(0, true), (1, true), (2, true), (3, true), (4, true), (1, false), (2, false)]

/-- The loops at the points of `X`. -/
def s153Dg (X : Finset (Fin n)) : Finset (Fin n × Fin n) := X.image fun u => (u, u)

/-- The forbidden arrows of the book (Lemma 152's setting). -/
def s153F (ω : Fin 5 → Finset (Fin n)) : Finset (Fin n × Fin n) := s120Forb s152P ω

/-- The prescribed arrows: the forbidden ones and the loops at `C₁` and `C₂`. -/
def s153A (ω : Fin 5 → Finset (Fin n)) : Finset (Fin n × Fin n) :=
  s153F ω ∪ s153Dg (ω 1) ∪ s153Dg (ω 2)

/-- Their values: present exactly at the loops of `C₁`. -/
def s153Val (ω : Fin 5 → Finset (Fin n)) (i : Fin n × Fin n) : Bool :=
  decide (i.1 = i.2 ∧ i.1 ∈ ω 1)

/-- The prescribed arrows as a pattern. -/
def s153P0 (ω : Fin 5 → Finset (Fin n)) : Pat n := ⟨s153A ω, s153Val ω⟩

/-- The requirements of a point of part `a`. -/
def s153ReqIn : Fin 5 → Finset (Fin 7) :=
  ![{1, 2, 3, 4}, {2, 4}, {1, 2, 3}, {0, 1, 2, 3, 4, 6}, {0, 1, 2, 3, 4, 5}]

/-- The arrows of requirement `r` of `u` (the loop at `u` left out). -/
def s153H (ω : Fin 5 → Finset (Fin n)) (u : Fin n) (r : Fin 7) : Finset (Fin n × Fin n) :=
  if (s153Rq r).2 then {u} ×ˢ (ω (s153Rq r).1).erase u else ω (s153Rq r).1 ×ˢ {u}

/-- The requirements of the points of the support. -/
def s153J (ω : Fin 5 → Finset (Fin n)) : Finset (Fin n × Fin 7) :=
  univ.biUnion fun a : Fin 5 => ω a ×ˢ s153ReqIn a

/-- The inside event: the prescribed arrows and the requirements of the support. -/
def s153In (ω : Fin 5 → Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  (s153P0 ω).Cyl x ∧ ∀ j ∈ s153J ω, ∃ i ∈ s153H ω j.1 j.2, x i = true

/-- The failure patterns of an outside point. -/
def s153Pat (ω : Fin 5 → Finset (Fin n)) (u : Fin n) (r : Fin 7) : Pat n :=
  ⟨s062H s153Rq ω u r, fun _ => false⟩

/-- The outside event: the seven requirements. -/
def s153Out (ω : Fin 5 → Finset (Fin n)) (u : Fin n) (x : Fin n × Fin n → Bool) : Prop :=
  Avoid univ (s153Pat ω u) x

/-- **The good event.** -/
def s153Good (ω : Fin 5 → Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  s153In ω x ∧ ∀ u ∈ univ \ s062U ω, s153Out ω u x

/-- `e₀`: the probability of the requirements of an outside point. -/
noncomputable def s153E0 (k a m : ℕ) : ℝ :=
  ∏ r : Fin 7, (1 - (1 / 2 : ℝ) ^ s153S k a m (s153Rq r).1)

/-- The data. -/
noncomputable def s153D (n k a m : ℕ) : PatData n 5 7 where
  s := s153S k a m
  rq := s153Rq
  A := s153A
  Good := s153Good
  Out := s153Out
  e0 := s153E0 k a m

/-- `α = k² + 2ak + 2am + 2a`. -/
def s153α (k a m : ℕ) : ℕ := k * k + 2 * (a * k) + 2 * (a * m) + 2 * a

/-- `ι = 1 - 7t 2^{-(k-1)}`. -/
noncomputable def s153ι (k a m : ℕ) : ℝ :=
  1 - ((7 * (k + 2 * a + 2 * m) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k - 1)

/-! ## Finite facts -/

lemma s153_rq_inj : Function.Injective s153Rq := by decide

/-- A requirement into a part is not along a forbidden pair, and one from a part neither. -/
lemma s153_f1 : ∀ (a : Fin 5) (r : Fin 7), r ∈ s153ReqIn a →
    ((s153Rq r).2 = true → ∀ e, s152P e ≠ (a, (s153Rq r).1)) ∧
    ((s153Rq r).2 = false → (∀ e, s152P e ≠ ((s153Rq r).1, a)) ∧ (s153Rq r).1 ≠ a) := by
  decide

lemma s153_f2 : ∀ e : Fin 5, (s152P e).1 ≠ (s152P e).2 ∨ (s152P e).1 = 0 := by decide

/-! ## Configurations -/

section Cfg

variable {k a m : ℕ} {ω : Fin 5 → Finset (Fin n)}

lemma s153_sum_s (k a m : ℕ) : ∑ b, s153S k a m b = k + 2 * a + 2 * m := by
  simp [s153S, Fin.sum_univ_five]; ring

lemma s153_card (hω : ω ∈ s062Cfg n (s153S k a m)) (b : Fin 5) :
    (ω b).card = s153S k a m b := (s062_mem_cfg.1 hω).1 b

lemma s153_key (hω : ω ∈ s062Cfg n (s153S k a m)) {b c : Fin 5} {w : Fin n}
    (hb : w ∈ ω b) (hc : w ∈ ω c) : b = c := by
  by_contra h
  exact Finset.disjoint_left.1 ((s062_mem_cfg.1 hω).2 b c h) hb hc

lemma s153_card_U (hω : ω ∈ s062Cfg n (s153S k a m)) :
    (s062U ω).card = k + 2 * a + 2 * m := by
  rw [s062_card_U hω, s153_sum_s]

lemma s153_mem_Dg {X : Finset (Fin n)} {p q : Fin n} : (p, q) ∈ s153Dg X ↔ p ∈ X ∧ p = q := by
  simp only [s153Dg, mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨u, hu, rfl, rfl⟩; exact ⟨hu, rfl⟩
  · rintro ⟨hp, rfl⟩; exact ⟨p, hp, rfl, rfl⟩

lemma s153_mem_F {p q : Fin n} :
    (p, q) ∈ s153F ω ↔ ∃ e, p ∈ ω (s152P e).1 ∧ q ∈ ω (s152P e).2 := by
  simp [s153F, s120Forb]

lemma s153_mem_A {p q : Fin n} : (p, q) ∈ s153A ω ↔
    (∃ e, p ∈ ω (s152P e).1 ∧ q ∈ ω (s152P e).2) ∨ (p ∈ ω 1 ∧ p = q) ∨ (p ∈ ω 2 ∧ p = q) := by
  simp only [s153A, mem_union, s153_mem_F, s153_mem_Dg, or_assoc]

lemma s153_A_sub (ω : Fin 5 → Finset (Fin n)) : s153A ω ⊆ s062U ω ×ˢ s062U ω := by
  rintro ⟨p, q⟩ h
  rw [mem_product]
  rcases s153_mem_A.1 h with ⟨e, hp, hq⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩
  · exact ⟨s062_sub_U ω _ hp, s062_sub_U ω _ hq⟩
  · exact ⟨s062_sub_U ω _ hp, s062_sub_U ω _ hp⟩
  · exact ⟨s062_sub_U ω _ hp, s062_sub_U ω _ hp⟩

lemma s153_card_F (hω : ω ∈ s062Cfg n (s153S k a m)) :
    (s153F ω).card = k * k + 2 * (a * k) + 2 * (a * m) := by
  have hd : ∀ b c : Fin 5, b ≠ c → Disjoint (ω b) (ω c) := (s062_mem_cfg.1 hω).2
  unfold s153F s120Forb
  rw [card_biUnion]
  · simp only [card_product, s153_card hω]
    simp [s152P, s153S, Fin.sum_univ_five]; ring
  · intro e _ f _ hef
    have h3 : s152P e ≠ s152P f := fun h => hef (s152P_inj h)
    by_cases h4 : (s152P e).1 = (s152P f).1
    · exact disjoint_product.2 (Or.inr (hd _ _ fun h => h3 (Prod.ext h4 h)))
    · exact disjoint_product.2 (Or.inl (hd _ _ h4))

/-- **`|A ω| = α`.** -/
theorem s153_card_A (hω : ω ∈ s062Cfg n (s153S k a m)) : (s153A ω).card = s153α k a m := by
  have hDg : ∀ X : Finset (Fin n), (s153Dg X).card = X.card := fun X =>
    card_image_of_injective _ fun u v h => (Prod.mk.inj h).1
  have d1 : ∀ b : Fin 5, b ≠ 0 → Disjoint (s153F ω) (s153Dg (ω b)) := by
    intro b hb
    rw [Finset.disjoint_left]
    rintro ⟨p, q⟩ h1 h2
    obtain ⟨e, hp, hq⟩ := s153_mem_F.1 h1
    obtain ⟨hpb, rfl⟩ := s153_mem_Dg.1 h2
    have e1 := s153_key hω hp hpb
    have e2 := s153_key hω hq hpb
    rcases s153_f2 e with h | h
    · exact h (e1.trans e2.symm)
    · exact hb (e1.symm.trans h)
  have d2 : Disjoint (s153Dg (ω 1)) (s153Dg (ω 2)) := by
    rw [Finset.disjoint_left]
    rintro ⟨p, q⟩ h1 h2
    exact absurd (s153_key hω (s153_mem_Dg.1 h1).1 (s153_mem_Dg.1 h2).1) (by decide)
  unfold s153A
  rw [card_union_of_disjoint (disjoint_union_left.2 ⟨d1 2 (by decide), d2⟩),
    card_union_of_disjoint (d1 1 (by decide)), s153_card_F hω, hDg, hDg, s153_card hω,
    s153_card hω]
  simp [s153S, s153α]; ring

end Cfg

/-! ## The requirements of the support -/

section Req

variable {k a m : ℕ} {ω : Fin 5 → Finset (Fin n)}

lemma s153_mem_J {u : Fin n} {r : Fin 7} :
    (u, r) ∈ s153J ω ↔ ∃ b, u ∈ ω b ∧ r ∈ s153ReqIn b := by
  simp [s153J, mem_biUnion, mem_product]

lemma s153_mem_H {u p q : Fin n} {r : Fin 7} : (p, q) ∈ s153H ω u r ↔
    ((s153Rq r).2 = true ∧ p = u ∧ q ∈ ω (s153Rq r).1 ∧ q ≠ u) ∨
      ((s153Rq r).2 = false ∧ p ∈ ω (s153Rq r).1 ∧ q = u) := by
  unfold s153H
  cases h : (s153Rq r).2
  · simp only [Bool.false_eq_true, ↓reduceIte, mem_product, mem_singleton, true_and,
      false_and, false_or]
  · simp only [↓reduceIte, mem_product, mem_singleton, mem_erase, true_and]
    tauto

/-- **The requirement sets of the support avoid the prescribed arrows.** -/
theorem s153_H_disj (hω : ω ∈ s062Cfg n (s153S k a m)) :
    ∀ j ∈ s153J ω, Disjoint (s153H ω j.1 j.2) (s153P0 ω).K := by
  rintro ⟨u, r⟩ hj
  obtain ⟨b, hub, hr⟩ := s153_mem_J.1 hj
  obtain ⟨ft, ff⟩ := s153_f1 b r hr
  rw [Finset.disjoint_left]
  rintro ⟨p, q⟩ h1 h2
  change (p, q) ∈ s153A ω at h2
  rcases s153_mem_H.1 h1 with ⟨hd, rfl, hq, hqu⟩ | ⟨hd, hp, rfl⟩
  · rcases s153_mem_A.1 h2 with ⟨e, hp', hq'⟩ | ⟨-, h⟩ | ⟨-, h⟩
    · have e1 := s153_key hω hp' hub
      have e2 := s153_key hω hq' hq
      exact ft hd e (Prod.ext e1 e2)
    · exact hqu h.symm
    · exact hqu h.symm
  · obtain ⟨fe, fne⟩ := ff hd
    rcases s153_mem_A.1 h2 with ⟨e, hp', hq'⟩ | ⟨h1', rfl⟩ | ⟨h1', rfl⟩
    · exact fe e (Prod.ext (s153_key hω hp' hp) (s153_key hω hq' hub))
    · exact fne (s153_key hω hp hub)
    · exact fne (s153_key hω hp hub)

lemma s153_H_sub_U {u : Fin n} {r : Fin 7} (hu : u ∈ s062U ω) :
    s153H ω u r ⊆ s062U ω ×ˢ s062U ω := by
  rintro ⟨p, q⟩ h
  rw [mem_product]
  rcases s153_mem_H.1 h with ⟨-, rfl, hq, -⟩ | ⟨-, hp, rfl⟩
  · exact ⟨hu, s062_sub_U ω _ hq⟩
  · exact ⟨s062_sub_U ω _ hp, hu⟩

lemma s153_dep_in (ω : Fin 5 → Finset (Fin n)) :
    DependsOn (s153In ω) ↑(s062U ω ×ˢ s062U ω) := by
  have h1 : DependsOn (s153P0 ω).Cyl ↑(s062U ω ×ˢ s062U ω) :=
    (psm_dep_cyl _).mono (Finset.coe_subset.2 (s153_A_sub ω))
  have h2 : DependsOn (fun x => ∀ j ∈ s153J ω, ∃ i ∈ s153H ω j.1 j.2, x i = true)
      ↑(s062U ω ×ˢ s062U ω) := by
    refine (DependsOn.forall_finset (s153J ω) (fun j x => ∃ i ∈ s153H ω j.1 j.2, x i = true)
      (fun j => ↑(s153H ω j.1 j.2)) fun j _ => dep_someTrue _).mono ?_
    intro i hi
    simp only [Set.mem_iUnion, Finset.mem_coe] at hi
    obtain ⟨⟨u, r⟩, hj, hi⟩ := hi
    obtain ⟨b, hub, -⟩ := s153_mem_J.1 hj
    exact Finset.mem_coe.2 (s153_H_sub_U (s062_sub_U ω b hub) hi)
  exact (h1.and h2).mono (Set.union_subset subset_rfl subset_rfl)

/-- The sum of the failure probabilities of the requirements of the support. -/
lemma s153_sum_J (hω : ω ∈ s062Cfg n (s153S k a m)) (hka : k ≤ a) (hkm : k ≤ m) :
    ∑ j ∈ s153J ω, (1 / 2 : ℝ) ^ (s153H ω j.1 j.2).card ≤
      ((7 * (k + 2 * a + 2 * m) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k - 1) := by
  have hsz : ∀ b, k ≤ s153S k a m b := by
    intro b; fin_cases b <;> simp [s153S] <;> omega
  have hH : ∀ j ∈ s153J ω, (1 / 2 : ℝ) ^ (s153H ω j.1 j.2).card ≤ (1 / 2 : ℝ) ^ (k - 1) := by
    rintro ⟨u, r⟩ hj
    refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
    dsimp only
    have hc := s153_card hω (s153Rq r).1
    have hk := hsz (s153Rq r).1
    unfold s153H
    split_ifs
    · rw [card_product, card_singleton, one_mul]
      have := Finset.pred_card_le_card_erase (s := ω (s153Rq r).1) (a := u)
      omega
    · rw [card_product, card_singleton, mul_one]; omega
  have hJ : s153J ω ⊆ s062U ω ×ˢ (univ : Finset (Fin 7)) := by
    rintro ⟨u, r⟩ hj
    obtain ⟨b, hub, -⟩ := s153_mem_J.1 hj
    exact mem_product.2 ⟨s062_sub_U ω b hub, mem_univ _⟩
  have hcJ : ((s153J ω).card : ℝ) ≤ ((7 * (k + 2 * a + 2 * m) : ℕ) : ℝ) := by
    have := card_le_card hJ
    rw [card_product, s153_card_U hω, card_univ, Fintype.card_fin] at this
    exact_mod_cast (by omega : (s153J ω).card ≤ 7 * (k + 2 * a + 2 * m))
  calc ∑ j ∈ s153J ω, (1 / 2 : ℝ) ^ (s153H ω j.1 j.2).card
      ≤ ∑ _j ∈ s153J ω, (1 / 2 : ℝ) ^ (k - 1) := Finset.sum_le_sum hH
    _ = ((s153J ω).card : ℝ) * (1 / 2 : ℝ) ^ (k - 1) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcJ (by positivity)

end Req

/-! ## The outside event and validity -/

section Valid

variable {k a m : ℕ} {ω : Fin 5 → Finset (Fin n)}

lemma s153_pat_sub (ω : Fin 5 → Finset (Fin n)) (u : Fin n) (r : Fin 7) :
    (s153Pat ω u r).K ⊆ s062KK (s062U ω) u :=
  s062_H_sub s153Rq ω u r subset_rfl

lemma s153_dep_out (ω : Fin 5 → Finset (Fin n)) (u : Fin n) :
    DependsOn (s153Out ω u) ↑(s062KK (s062U ω) u) :=
  psm_dep_avoid _ _ fun r _ => s153_pat_sub ω u r

/-- **The outside event has probability exactly `e₀`.** -/
theorem s153_pr_out (hω : ω ∈ s062Cfg n (s153S k a m)) {u : Fin n} (hu : u ∉ s062U ω) :
    pr (1 / 2) (s153Out ω u) = s153E0 k a m := by
  unfold s153Out
  rw [psm_pr_avoid_eq univ _ fun r _ s _ hrs => s062_H_disj hω s153_rq_inj hu hrs]
  simp only [s153Pat, psm_pr_cyl_half, s062_card_H hω, s153E0]

lemma s153_E0_pos {k a m : ℕ} (hk : 1 ≤ k) (ha : 1 ≤ a) (hm : 1 ≤ m) : 0 < s153E0 k a m := by
  refine Finset.prod_pos fun r _ => ?_
  have hs : 1 ≤ s153S k a m (s153Rq r).1 := by
    fin_cases r <;> simp [s153S, s153Rq] <;> omega
  have : (1 / 2 : ℝ) ^ s153S k a m (s153Rq r).1 ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ s153S k a m (s153Rq r).1 ≤ (1 / 2) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hs
      _ = 1 / 2 := by norm_num
  linarith

lemma s153_one_sub (j : ℕ) : 0 ≤ 1 - (1 / 2 : ℝ) ^ j ∧ 1 - (1 / 2 : ℝ) ^ j ≤ 1 := by
  have := pow_le_one₀ (n := j) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have := pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) j
  constructor <;> linarith

lemma s153_E0_le (k a m : ℕ) : s153E0 k a m ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => (s153_one_sub _).1) fun _ _ => (s153_one_sub _).2

lemma s153_E0_nonneg (k a m : ℕ) : 0 ≤ s153E0 k a m :=
  Finset.prod_nonneg fun _ _ => (s153_one_sub _).1

lemma s153_out_pair (hω : ω ∈ s062Cfg n (s153S k a m)) {ω' : Fin 5 → Finset (Fin n)}
    (hω' : ω' ∈ s062Cfg n (s153S k a m)) {u : Fin n} (hu : u ∉ s062U ω)
    (hu' : u ∉ s062U ω') :
    pr (1 / 2) (fun x => s153Out ω u x ∧ s153Out ω' u x) ≤
      s153E0 k a m ^ 2 + ∑ rs : Fin 7 × Fin 7,
        (1 - 1 / 2 : ℝ) ^ (s062H s153Rq ω u rs.1 ∪ s062H s153Rq ω' u rs.2).card :=
  psm_out_pair_of_avoid univ (s153Pat ω u) univ (s153Pat ω' u) s153Rq ω ω' u id id
    (fun _ _ => subset_rfl) (fun _ _ => subset_rfl) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    (s153_pr_out hω hu) (s153_pr_out hω' hu')

/-- **The data are valid.** -/
theorem s153_valid {k a m : ℕ} (hk : 1 ≤ k) (ha : 1 ≤ a) (hm : 1 ≤ m) :
    (s153D n k a m).Valid where
  A_sub := s153_A_sub
  good_A := fun ω _ => ⟨s153Val ω, fun _ hG i hi => hG.1.1 i hi⟩
  good_E := fun _ _ _ hG u hu => hG.2 u (mem_sdiff.2 ⟨mem_univ _, hu⟩)
  out_dep := fun ω _ u _ => s153_dep_out ω u
  out_pair := fun _ hω _ hω' _ hu hu' => s153_out_pair hω hω' hu hu'
  e0_pos := s153_E0_pos hk ha hm
  e0_le := s153_E0_le k a m

end Valid

/-! ## The first moment -/

/-- **The first moment**: `Pr(Good ω) ≥ 2^{-α} ι e₀^{n - t}`. -/
theorem s153_pr_good_ge {k a m : ℕ} {ω : Fin 5 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s153S k a m)) (hka : k ≤ a) (hkm : k ≤ m) :
    (1 - 1 / 2 : ℝ) ^ s153α k a m * s153ι k a m *
        s153E0 k a m ^ (n - ∑ b, s153S k a m b) ≤ pr (1 / 2) (s153Good ω) := by
  unfold s153Good
  rw [Modal.GenSM.gsm_pr_in_out (s153_dep_in ω) (s153Out ω) fun u _ => s153_dep_out ω u,
    Finset.prod_congr rfl fun u hu => s153_pr_out hω (mem_sdiff.1 hu).2, Finset.prod_const,
    card_sdiff, inter_univ, card_univ, Fintype.card_fin, s153_card_U hω, s153_sum_s]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (s153_E0_nonneg k a m) _)
  have hin := psm_pr_in_ge (s153P0 ω) (s153J ω) (fun j => s153H ω j.1 j.2) (s153_H_disj hω)
  have hK : (s153P0 ω).K.card = s153α k a m := s153_card_A hω
  rw [hK] at hin
  have hsum := s153_sum_J hω hka hkm
  refine le_trans ?_ hin
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, s153ι]
  have : 0 ≤ (1 / 2 : ℝ) ^ s153α k a m := by positivity
  nlinarith

end Modal.Random
