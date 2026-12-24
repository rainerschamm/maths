import Maths.Random.S149T1Defs

/-!
# S150, part 1: the data, validity and the first moment (pattern engine)

Theorem 150 (monograph Theorem A.51), at `p = 1/2`, as an instance of the pattern engine with
inside requirements (`Maths/Random/PatSMIn.lean`), on the model of Theorem 149 with `t = 1`
(`Maths/Random/S149T1Defs.lean`). A configuration is `ω = ![S, C, V, Q]`
(`s062Cfg n ![k, c, 3, e]`; `|V| = 3` as in the book; the book's `x` is `c` here and its `ℓ`
is `e`). Parameters: `σ = true` if `s ↛ z` (then the pool `Q` is used; for `σ = false` the
sizes are taken with `e = 0`), `ℓ` the loop at `y`.

* the prescribed (absent) arrows `A ω = ⋃_{(a, b) ∈ F} ω a × ω b` over the forbidden pairs
  `F = {S→S, C→S, V→S, S→Q, Q→V, V→Q} ∪ {V→V if no loop}` (`s150Forb`): (h1), (h2), (h5),
  (h7) of the book;
* the **requirements**: `r < 4` is "an arrow from `u` into part `r`", `r = 4` (outside points
  only, `σ`) is the pool condition (h8) "`u → V`, `V → u` or `S → u`" (`s150Pool`). By part:
  `S`: into `C`, `V` ((h6), (h4)); `C`: into `C`, `V`, and `Q` if `σ` ((h6), (h4), (h9));
  `V`: into `C`, into `V` if loop ((h6), (h5)); `Q`: into `S`, `C`, `Q` if `σ` ((h3), (h6),
  (h9)); outside: into `S`, `C`, and if `σ` into `Q` and (h8) ((h3), (h6), (h9), (h8));
* `s150_valid`: the data satisfy `PatData.Valid`; `s150_card_A`: `|A| = α`;
* **`s150_pr_good`** (the first moment, exactly): `Pr(Good ω) = 2^{-α} β e₀^{n - t}` with
  `e₀ = (1 - 2^{-k})(1 - 2^{-c})` times `(1 - 2^{-e})(1 - 2^{-(k+6)})` if `σ`, and
  `β = ∏_a P_a^{|ω a|}`; `β ≥ ((7/8) e₀)^t` (`s150_β_ge`).
-/

namespace Modal.Random

open Finset Modal.S045 Modal.PatSM

variable {n : ℕ}

/-! ## The data -/

/-- The sizes `(k, c, 3, e)` of `S, C, V, Q`. -/
def s150S (k c e : ℕ) : Fin 4 → ℕ := ![k, c, 3, e]

/-- The shadow requirements: into `S`, `C`, `Q` (into `S` again if `¬σ`), and from `S`. -/
def s150Rq (σ : Bool) : Fin 4 → Fin 4 × Bool :=
  ![(0, true), (1, true), if σ then (3, true) else (0, true), (0, false)]

/-- The forbidden pairs of parts. -/
def s150Forb (ℓ : Bool) : Finset (Fin 4 × Fin 4) :=
  {(0, 0), (1, 0), (2, 0), (0, 3), (3, 2), (2, 3)} ∪ (if ℓ then ∅ else {(2, 2)})

/-- The prescribed (absent) arrows. -/
def s150A (ℓ : Bool) (ω : Fin 4 → Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (s150Forb ℓ).biUnion fun p => ω p.1 ×ˢ ω p.2

/-- The target part of a requirement `r < 4`. -/
def s150Tg : Fin 5 → Fin 4 := ![0, 1, 2, 3, 0]

/-- The pool condition (h8) of `u`: `S → u`, `V → u` or `u → V`. -/
def s150Pool (ω : Fin 4 → Finset (Fin n)) (u : Fin n) : Finset (Fin n × Fin n) :=
  ω 0 ×ˢ {u} ∪ ω 2 ×ˢ {u} ∪ {u} ×ˢ ω 2

/-- The arrows of requirement `r` of `u`. -/
def s150H (ω : Fin 4 → Finset (Fin n)) (u : Fin n) (r : Fin 5) : Finset (Fin n × Fin n) :=
  if r = 4 then s150Pool ω u else {u} ×ˢ ω (s150Tg r)

/-- The requirements of a point of part `a`. -/
def s150ReqIn (σ ℓ : Bool) : Fin 4 → Finset (Fin 5) :=
  ![{1, 2}, {1, 2} ∪ (if σ then {3} else ∅), {1} ∪ (if ℓ then {2} else ∅),
    {0, 1} ∪ (if σ then {3} else ∅)]

/-- The requirements of a point outside the support. -/
def s150ReqOut (σ : Bool) : Finset (Fin 5) := {0, 1} ∪ (if σ then {3, 4} else ∅)

/-- The part of a point. -/
def s150Role (ω : Fin 4 → Finset (Fin n)) (u : Fin n) : Option (Fin 4) :=
  if u ∈ ω 0 then some 0 else if u ∈ ω 1 then some 1 else if u ∈ ω 2 then some 2
  else if u ∈ ω 3 then some 3 else none

/-- The requirements of a point. -/
def s150Req (σ ℓ : Bool) (ω : Fin 4 → Finset (Fin n)) (u : Fin n) : Finset (Fin 5) :=
  (s150Role ω u).elim (s150ReqOut σ) (s150ReqIn σ ℓ)

/-- All requirements, as pairs `(u, r)`. -/
def s150J (σ ℓ : Bool) (ω : Fin 4 → Finset (Fin n)) : Finset (Fin n × Fin 5) :=
  (univ ×ˢ univ).filter fun j => j.2 ∈ s150Req σ ℓ ω j.1

/-- **The good event**: the prescribed arrows absent and every requirement met. -/
def s150Good (σ ℓ : Bool) (ω : Fin 4 → Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  (∀ i ∈ s150A ℓ ω, x i = false) ∧ ∀ j ∈ s150J σ ℓ ω, ∃ i ∈ s150H ω j.1 j.2, x i = true

/-- The failure patterns of an outside point. -/
def s150Pat (ω : Fin 4 → Finset (Fin n)) (u : Fin n) (r : Fin 5) : Pat n :=
  ⟨s150H ω u r, fun _ => false⟩

/-- The outside event. -/
def s150Out (σ : Bool) (ω : Fin 4 → Finset (Fin n)) (u : Fin n) (x : Fin n × Fin n → Bool) :
    Prop :=
  Avoid (s150ReqOut σ) (s150Pat ω u) x

/-- `e₀ = (1 - 2^{-k})(1 - 2^{-c})`, times `(1 - 2^{-e})(1 - 2^{-(k+6)})` if `σ`. -/
noncomputable def s150E0 (σ : Bool) (k c e : ℕ) : ℝ :=
  (1 - (1 / 2 : ℝ) ^ k) * (1 - (1 / 2 : ℝ) ^ c) *
    (if σ then (1 - (1 / 2 : ℝ) ^ e) * (1 - (1 / 2 : ℝ) ^ (k + 6)) else 1)

/-- The data. -/
noncomputable def s150D (n : ℕ) (σ ℓ : Bool) (k c e : ℕ) : PatData n 4 4 where
  s := s150S k c e
  rq := s150Rq σ
  A := s150A ℓ
  Good := s150Good σ ℓ
  Out := s150Out σ
  e0 := s150E0 σ k c e

/-- The factor of the requirements of a point of part `a`. -/
noncomputable def s150P (σ ℓ : Bool) (k c e : ℕ) (a : Fin 4) : ℝ :=
  ∏ r ∈ s150ReqIn σ ℓ a, (1 - (1 / 2 : ℝ) ^ (s150S k c e (s150Tg r)))

/-- `β = ∏_a P_a^{|ω a|}`: the factor of all requirements of the points of the support. -/
noncomputable def s150β (σ ℓ : Bool) (k c e : ℕ) : ℝ :=
  ∏ a : Fin 4, s150P σ ℓ k c e a ^ s150S k c e a

/-- `α = |A|`. -/
def s150α (ℓ : Bool) (k c e : ℕ) : ℕ :=
  k * k + c * k + 3 * k + (if ℓ then 0 else 9) + 6 * e + k * e

/-! ## Finite facts -/

lemma s150_f1 : ∀ (σ ℓ : Bool) (a : Fin 4), (4 : Fin 5) ∉ s150ReqIn σ ℓ a := by decide

lemma s150_f2 : ∀ (σ ℓ : Bool) (a : Fin 4), ∀ r ∈ s150ReqIn σ ℓ a,
    (a, s150Tg r) ∉ s150Forb ℓ := by decide

lemma s150_f3 : ∀ r r' : Fin 5, r ≠ 4 → r' ≠ 4 → s150Tg r = s150Tg r' → r = r' := by decide

lemma s150_f4 : ∀ σ : Bool, ∀ r ∈ s150ReqOut σ, r ≠ 4 → s150Tg r ≠ 2 := by decide

/-! ## Configurations -/

section Cfg

variable {k c e : ℕ} {ω : Fin 4 → Finset (Fin n)}

lemma s150_sum_s (k c e : ℕ) : ∑ a, s150S k c e a = k + c + 3 + e := by
  simp [s150S, Fin.sum_univ_four]

lemma s150_card (hω : ω ∈ s062Cfg n (s150S k c e)) (a : Fin 4) :
    (ω a).card = s150S k c e a := (s062_mem_cfg.1 hω).1 a

lemma s150_key (hω : ω ∈ s062Cfg n (s150S k c e)) {a b : Fin 4} {w : Fin n}
    (ha : w ∈ ω a) (hb : w ∈ ω b) : a = b := by
  by_contra h
  exact Finset.disjoint_left.1 ((s062_mem_cfg.1 hω).2 a b h) ha hb

lemma s150_role_eq (hω : ω ∈ s062Cfg n (s150S k c e)) {u : Fin n} {a : Fin 4}
    (h : u ∈ ω a) : s150Role ω u = some a := by
  unfold s150Role
  by_cases h0 : u ∈ ω 0
  · simp only [h0, ↓reduceIte]; rw [s150_key hω h0 h]
  simp only [h0, ↓reduceIte]
  by_cases h1 : u ∈ ω 1
  · simp only [h1, ↓reduceIte]; rw [s150_key hω h1 h]
  simp only [h1, ↓reduceIte]
  by_cases h2 : u ∈ ω 2
  · simp only [h2, ↓reduceIte]; rw [s150_key hω h2 h]
  simp only [h2, ↓reduceIte]
  by_cases h3 : u ∈ ω 3
  · simp only [h3, ↓reduceIte]; rw [s150_key hω h3 h]
  exfalso
  fin_cases a
  · exact h0 h
  · exact h1 h
  · exact h2 h
  · exact h3 h

lemma s150_role_none {u : Fin n} (h : u ∉ s062U ω) : s150Role ω u = none := by
  have h' : ∀ a, u ∉ ω a := fun a ha => h (s062_sub_U ω a ha)
  simp [s150Role, h']

lemma s150_req_in (hω : ω ∈ s062Cfg n (s150S k c e)) {σ ℓ : Bool} {u : Fin n} {a : Fin 4}
    (h : u ∈ ω a) : s150Req σ ℓ ω u = s150ReqIn σ ℓ a := by
  simp [s150Req, s150_role_eq hω h]

lemma s150_req_out (σ ℓ : Bool) {u : Fin n} (h : u ∉ s062U ω) :
    s150Req σ ℓ ω u = s150ReqOut σ := by
  simp [s150Req, s150_role_none h]

/-- A requirement `4` belongs to an outside point. -/
lemma s150_four_out (hω : ω ∈ s062Cfg n (s150S k c e)) {σ ℓ : Bool} {u : Fin n}
    (h : (4 : Fin 5) ∈ s150Req σ ℓ ω u) : u ∉ s062U ω := by
  intro hu
  obtain ⟨a, ha⟩ := s062_mem_U.1 hu
  rw [s150_req_in hω ha] at h
  exact s150_f1 σ ℓ a h

lemma s150_mem_H {u a b : Fin n} {r : Fin 5} :
    (a, b) ∈ s150H ω u r ↔ (r ≠ 4 ∧ a = u ∧ b ∈ ω (s150Tg r)) ∨
      (r = 4 ∧ ((a ∈ ω 0 ∧ b = u) ∨ (a ∈ ω 2 ∧ b = u) ∨ (a = u ∧ b ∈ ω 2))) := by
  unfold s150H s150Pool
  by_cases hr : r = 4
  · subst hr
    simp only [↓reduceIte, mem_union, mem_product, mem_singleton, true_and, ne_eq,
      not_true_eq_false, false_and, false_or, or_assoc]
  · simp only [hr, ↓reduceIte, mem_product, mem_singleton, ne_eq, not_false_eq_true,
      true_and, false_and, or_false]

end Cfg

/-! ## The requirement sets -/

section Req

variable {σ ℓ : Bool} {k c e : ℕ} {ω : Fin 4 → Finset (Fin n)}

/-- **The requirement sets are pairwise disjoint.** -/
theorem s150_H_disj (hω : ω ∈ s062Cfg n (s150S k c e)) {u u' : Fin n} {r r' : Fin 5}
    (hr : r ∈ s150Req σ ℓ ω u) (hr' : r' ∈ s150Req σ ℓ ω u') (hne : (u, r) ≠ (u', r')) :
    Disjoint (s150H ω u r) (s150H ω u' r') := by
  have hsub : ∀ a, ω a ⊆ s062U ω := s062_sub_U ω
  rw [Finset.disjoint_left]
  rintro ⟨a, b⟩ h1 h2
  rw [s150_mem_H] at h1 h2
  rcases h1 with ⟨hr4, rfl, hb⟩ | ⟨rfl, hp⟩ <;> rcases h2 with ⟨hr4', hau, hb'⟩ | ⟨rfl, hp'⟩
  · subst hau
    exact hne (by rw [s150_f3 r r' hr4 hr4' (s150_key hω hb hb')])
  · have hu' := s150_four_out hω hr'
    rcases hp' with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨rfl, hb2⟩
    · exact hu' (hsub _ hb)
    · exact hu' (hsub _ hb)
    · rw [s150_req_out σ ℓ hu'] at hr
      exact s150_f4 σ r hr hr4 (s150_key hω hb hb2)
  · have hu := s150_four_out hω hr
    subst hau
    rcases hp with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨hau2, hb2⟩
    · exact hu (hsub _ hb')
    · exact hu (hsub _ hb')
    · subst hau2
      rw [s150_req_out σ ℓ hu] at hr'
      exact s150_f4 σ r' hr' hr4' (s150_key hω hb' hb2)
  · have hu := s150_four_out hω hr
    have hu' := s150_four_out hω hr'
    have huu : u ≠ u' := fun h => hne (by rw [h])
    rcases hp with ⟨ha, rfl⟩ | ⟨ha, rfl⟩ | ⟨rfl, hb⟩ <;>
      rcases hp' with ⟨ha', hb'⟩ | ⟨ha', hb'⟩ | ⟨hau', hb'⟩
    · exact huu hb'
    · exact huu hb'
    · exact hu' (hau' ▸ hsub _ ha)
    · exact huu hb'
    · exact huu hb'
    · exact hu' (hau' ▸ hsub _ ha)
    · exact hu' (hb' ▸ hsub _ hb)
    · exact hu' (hb' ▸ hsub _ hb)
    · exact huu hau'

/-- **The requirement sets avoid the prescribed arrows.** -/
theorem s150_H_disj_A (hω : ω ∈ s062Cfg n (s150S k c e)) {u : Fin n} {r : Fin 5}
    (hr : r ∈ s150Req σ ℓ ω u) : Disjoint (s150H ω u r) (s150A ℓ ω) := by
  have hsub : ∀ a, ω a ⊆ s062U ω := s062_sub_U ω
  rw [Finset.disjoint_left]
  rintro ⟨a, b⟩ h1 h2
  obtain ⟨p, hp, hab⟩ := mem_biUnion.1 h2
  rw [mem_product] at hab
  rw [s150_mem_H] at h1
  rcases h1 with ⟨-, rfl, hb⟩ | ⟨rfl, hq⟩
  · rw [s150_req_in hω hab.1] at hr
    have e : p = (p.1, s150Tg r) := by rw [← s150_key hω hab.2 hb]
    exact s150_f2 σ ℓ p.1 r hr (e ▸ hp)
  · have hu := s150_four_out hω hr
    rcases hq with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨rfl, -⟩
    · exact hu (hsub _ hab.2)
    · exact hu (hsub _ hab.2)
    · exact hu (hsub _ hab.1)

/-- The requirement sets lie between the point and the support. -/
lemma s150_H_sub (ω : Fin 4 → Finset (Fin n)) (u : Fin n) (r : Fin 5) :
    s150H ω u r ⊆ s062KK (s062U ω) u := by
  have hsub : ∀ a, ω a ⊆ s062U ω := s062_sub_U ω
  rintro ⟨a, b⟩ h
  rw [s150_mem_H] at h
  unfold s062KK
  simp only [mem_union, mem_product, mem_singleton]
  rcases h with ⟨-, rfl, hb⟩ | ⟨-, ⟨ha, rfl⟩ | ⟨ha, rfl⟩ | ⟨rfl, hb⟩⟩
  · exact Or.inl ⟨rfl, hsub _ hb⟩
  · exact Or.inr ⟨hsub _ ha, rfl⟩
  · exact Or.inr ⟨hsub _ ha, rfl⟩
  · exact Or.inl ⟨rfl, hsub _ hb⟩

/-- The requirement sets of a point of the support start at the point. -/
lemma s150_H_in (hω : ω ∈ s062Cfg n (s150S k c e)) {u : Fin n} {r : Fin 5}
    (hr : r ∈ s150Req σ ℓ ω u) (hu : u ∈ s062U ω) :
    s150H ω u r = {u} ×ˢ ω (s150Tg r) := by
  have h4 : r ≠ 4 := fun h => s150_four_out hω (h ▸ hr) hu
  simp [s150H, h4]

lemma s150_card_pool (hω : ω ∈ s062Cfg n (s150S k c e)) {u : Fin n} (hu : u ∉ s062U ω) :
    (s150Pool ω u).card = k + 6 := by
  have hsub : ∀ a, ω a ⊆ s062U ω := s062_sub_U ω
  have hd1 : Disjoint (ω 0 ×ˢ {u}) (ω 2 ×ˢ {u}) :=
    disjoint_product.2 (Or.inl ((s062_mem_cfg.1 hω).2 0 2 (by decide)))
  have hd2 : Disjoint (ω 0 ×ˢ {u} ∪ ω 2 ×ˢ {u}) ({u} ×ˢ ω 2) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [mem_union, mem_product, mem_singleton] at h1 h2
    rcases h1 with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact hu (hsub _ h2.2)
    · exact hu (hsub _ h2.2)
  unfold s150Pool
  rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1, card_product, card_product,
    card_product, card_singleton, s150_card hω 0, s150_card hω 2]
  simp [s150S]

/-- The sizes of the requirement sets of an outside point. -/
lemma s150_card_H_out (hω : ω ∈ s062Cfg n (s150S k c e)) {u : Fin n} (hu : u ∉ s062U ω)
    (r : Fin 5) : (s150H ω u r).card =
      if r = 4 then k + 6 else s150S k c e (s150Tg r) := by
  by_cases h4 : r = 4
  · subst h4; simp only [s150H, ↓reduceIte]; exact s150_card_pool hω hu
  · simp [s150H, h4, s150_card hω]

/-- The factor of an outside point: `e₀`. -/
lemma s150_prod_out (hω : ω ∈ s062Cfg n (s150S k c e)) {u : Fin n} (hu : u ∉ s062U ω) :
    ∏ r ∈ s150ReqOut σ, (1 - (1 / 2 : ℝ) ^ (s150H ω u r).card) = s150E0 σ k c e := by
  simp only [s150_card_H_out hω hu]
  cases σ
  · rw [show s150ReqOut false = ({0, 1} : Finset (Fin 5)) from rfl,
      prod_insert (by decide), prod_singleton]
    simp [s150E0, s150S, s150Tg]
  · rw [show s150ReqOut true = ({0, 1, 3, 4} : Finset (Fin 5)) from rfl,
      prod_insert (by decide), prod_insert (by decide), prod_insert (by decide), prod_singleton]
    simp [s150E0, s150S, s150Tg]
    ring

/-- The factor of a point of part `a`: `P_a`. -/
lemma s150_prod_in (hω : ω ∈ s062Cfg n (s150S k c e)) {u : Fin n} {a : Fin 4}
    (hu : u ∈ ω a) :
    ∏ r ∈ s150Req σ ℓ ω u, (1 - (1 / 2 : ℝ) ^ (s150H ω u r).card) = s150P σ ℓ k c e a := by
  have hU : u ∈ s062U ω := s062_sub_U ω a hu
  rw [s150_req_in hω hu]
  unfold s150P
  refine Finset.prod_congr rfl fun r hr => ?_
  rw [s150_H_in hω (by rw [s150_req_in hω hu]; exact hr) hU, card_product, card_singleton,
    one_mul, s150_card hω]

end Req

/-! ## The outside event and validity -/

section Valid

variable {σ ℓ : Bool} {k c e : ℕ} {ω : Fin 4 → Finset (Fin n)}

lemma s150_pr_out (hω : ω ∈ s062Cfg n (s150S k c e)) {u : Fin n} (hu : u ∉ s062U ω) :
    pr (1 / 2) (s150Out σ ω u) = s150E0 σ k c e := by
  unfold s150Out
  rw [psm_pr_avoid_eq _ _ fun r hr r' hr' h => s150_H_disj (ℓ := false) hω
    (by rw [s150_req_out σ false hu]; exact hr) (by rw [s150_req_out σ false hu]; exact hr')
    (fun h' => h (Prod.mk.inj h').2)]
  simp only [s150Pat, psm_pr_cyl_half]
  exact s150_prod_out hω hu

lemma s150_E0_pos (σ : Bool) {k c e : ℕ} (hk : 1 ≤ k) (hc : 1 ≤ c) (he : σ = true → 1 ≤ e) :
    0 < s150E0 σ k c e := by
  have h : ∀ j : ℕ, 1 ≤ j → 0 < 1 - (1 / 2 : ℝ) ^ j := fun j hj => by
    have : (1 / 2 : ℝ) ^ j ≤ 1 / 2 := by
      calc (1 / 2 : ℝ) ^ j ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
        _ = 1 / 2 := by norm_num
    linarith
  unfold s150E0
  have := h k hk; have := h c hc; have := h (k + 6) (by omega)
  cases σ
  · simp only [Bool.false_eq_true, ↓reduceIte, mul_one]; positivity
  · have := h e (he rfl)
    simp only [↓reduceIte]; positivity

lemma s150_E0_le (σ : Bool) (k c e : ℕ) : s150E0 σ k c e ≤ 1 := by
  unfold s150E0
  obtain ⟨a0, a1⟩ := s149t_one_sub_le k; obtain ⟨b0, b1⟩ := s149t_one_sub_le c
  obtain ⟨c0, c1⟩ := s149t_one_sub_le e; obtain ⟨d0, d1⟩ := s149t_one_sub_le (k + 6)
  cases σ
  · simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
    calc _ ≤ (1 : ℝ) * 1 := by gcongr
      _ = 1 := by norm_num
  · simp only [↓reduceIte]
    calc _ ≤ (1 : ℝ) * 1 * (1 * 1) := by gcongr
      _ = 1 := by norm_num

lemma s150_E0_nonneg (σ : Bool) (k c e : ℕ) : 0 ≤ s150E0 σ k c e := by
  unfold s150E0
  obtain ⟨a0, -⟩ := s149t_one_sub_le k; obtain ⟨b0, -⟩ := s149t_one_sub_le c
  obtain ⟨c0, -⟩ := s149t_one_sub_le e; obtain ⟨d0, -⟩ := s149t_one_sub_le (k + 6)
  cases σ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> positivity

/-- The map from the requirements of an outside point to the shadow requirements. -/
def s150ρ : Fin 5 → Fin 4 := ![0, 1, 0, 2, 3]

lemma s150_f6 : ∀ σ : Bool, ∀ a ∈ s150ReqOut σ, ∀ b ∈ s150ReqOut σ, s150ρ a = s150ρ b → a = b := by
  decide

lemma s150_shadow (σ : Bool) (ω : Fin 4 → Finset (Fin n)) (u : Fin n) :
    ∀ r ∈ s150ReqOut σ, s062H (s150Rq σ) ω u (s150ρ r) ⊆ (s150Pat ω u r).K := by
  intro r hr
  have hr' : r = 0 ∨ r = 1 ∨ (σ = true ∧ r = 3) ∨ (σ = true ∧ r = 4) := by
    revert r; cases σ <;> decide
  rcases hr' with rfl | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · cases σ <;> simp [s062H, s150Rq, s150ρ, s150Pat, s150H, s150Tg]
  · cases σ <;> simp [s062H, s150Rq, s150ρ, s150Pat, s150H, s150Tg]
  · simp [s062H, s150Rq, s150ρ, s150Pat, s150H, s150Tg]
  · intro i hi
    simp only [s062H, s150Rq, s150ρ, Matrix.cons_val] at hi
    simp only [s150Pat, s150H, ↓reduceIte, s150Pool]
    exact mem_union_left _ (mem_union_left _ hi)

lemma s150_out_pair (hω : ω ∈ s062Cfg n (s150S k c e)) {ω' : Fin 4 → Finset (Fin n)}
    (hω' : ω' ∈ s062Cfg n (s150S k c e)) {u : Fin n} (hu : u ∉ s062U ω) (hu' : u ∉ s062U ω') :
    pr (1 / 2) (fun x => s150Out σ ω u x ∧ s150Out σ ω' u x) ≤
      s150E0 σ k c e ^ 2 + ∑ rs : Fin 4 × Fin 4,
        (1 - 1 / 2 : ℝ) ^ (s062H (s150Rq σ) ω u rs.1 ∪ s062H (s150Rq σ) ω' u rs.2).card :=
  psm_out_pair_of_avoid (s150ReqOut σ) (s150Pat ω u) (s150ReqOut σ) (s150Pat ω' u) (s150Rq σ)
    ω ω' u s150ρ s150ρ (s150_shadow σ ω u) (s150_shadow σ ω' u)
    (fun a ha b hb h => s150_f6 σ a ha b hb h) (fun a ha b hb h => s150_f6 σ a ha b hb h)
    (s150_pr_out hω hu) (s150_pr_out hω' hu')

lemma s150_good_E {x : Fin n × Fin n → Bool}
    (hG : s150Good σ ℓ ω x) {u : Fin n} (hu : u ∉ s062U ω) : s150Out σ ω u x := by
  intro r hr hcyl
  have hj : (u, r) ∈ s150J σ ℓ ω := by
    simp only [s150J, mem_filter, mem_product, mem_univ, true_and]
    rw [s150_req_out σ ℓ hu]; exact hr
  obtain ⟨i, hi, hx⟩ := hG.2 _ hj
  have := hcyl i hi
  simp only [s150Pat] at this
  rw [this] at hx; exact Bool.false_ne_true hx

lemma s150_A_sub (ω : Fin 4 → Finset (Fin n)) : s150A ℓ ω ⊆ s062U ω ×ˢ s062U ω :=
  biUnion_subset.2 fun _ _ => product_subset_product (s062_sub_U ω _) (s062_sub_U ω _)

/-- **The data are valid.** -/
theorem s150_valid (σ ℓ : Bool) {k c e : ℕ} (hk : 1 ≤ k) (hc : 1 ≤ c) (he : σ = true → 1 ≤ e) :
    (s150D n σ ℓ k c e).Valid where
  A_sub := s150_A_sub
  good_A := fun _ _ => ⟨fun _ => false, fun _ hG i hi => hG.1 i hi⟩
  good_E := fun _ _ _ hG _ hu => s150_good_E hG hu
  out_dep := fun ω _ u _ => psm_dep_avoid _ _ fun r _ => s150_H_sub ω u r
  out_pair := fun _ hω _ hω' _ hu hu' => s150_out_pair hω hω' hu hu'
  e0_pos := s150_E0_pos σ hk hc he
  e0_le := s150_E0_le σ k c e

/-- `|A ω| = α`. -/
theorem s150_card_A (hω : ω ∈ s062Cfg n (s150S k c e)) :
    (s150A ℓ ω).card = s150α ℓ k c e := by
  unfold s150A
  rw [card_biUnion fun p _ p' _ hpp' => by
    by_cases h1 : p.1 = p'.1
    · have h2 : p.2 ≠ p'.2 := fun h2 => hpp' (Prod.ext h1 h2)
      exact disjoint_product.2 (Or.inr ((s062_mem_cfg.1 hω).2 _ _ h2))
    · exact disjoint_product.2 (Or.inl ((s062_mem_cfg.1 hω).2 _ _ h1))]
  simp only [card_product, s150_card hω]
  cases ℓ <;>
    simp [s150Forb, s150S, s150α, Finset.sum_insert] <;> ring

end Valid

/-! ## The first moment -/

section First

variable {σ ℓ : Bool} {k c e : ℕ} {ω : Fin 4 → Finset (Fin n)}

/-- The factor of each point. -/
noncomputable def s150g (σ ℓ : Bool) (ω : Fin 4 → Finset (Fin n)) (u : Fin n) : ℝ :=
  ∏ r ∈ s150Req σ ℓ ω u, (1 - (1 / 2 : ℝ) ^ (s150H ω u r).card)

lemma s150_prod_J (σ ℓ : Bool) (ω : Fin 4 → Finset (Fin n)) :
    ∏ j ∈ s150J σ ℓ ω, (1 - (1 / 2 : ℝ) ^ (s150H ω j.1 j.2).card) = ∏ u, s150g σ ℓ ω u := by
  unfold s150J s150g
  rw [Finset.prod_filter, Finset.prod_product]
  refine Finset.prod_congr rfl fun u _ => ?_
  dsimp only
  rw [Finset.prod_ite_mem, univ_inter]

lemma s150_g_out (hω : ω ∈ s062Cfg n (s150S k c e)) {u : Fin n} (hu : u ∉ s062U ω) :
    s150g σ ℓ ω u = s150E0 σ k c e := by
  unfold s150g; rw [s150_req_out σ ℓ hu]; exact s150_prod_out hω hu

lemma s150_prod_U (hω : ω ∈ s062Cfg n (s150S k c e)) :
    ∏ u ∈ s062U ω, s150g σ ℓ ω u = s150β σ ℓ k c e := by
  unfold s062U s150β s150g
  rw [prod_biUnion fun a _ b _ hab => (s062_mem_cfg.1 hω).2 a b hab]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Finset.prod_congr rfl fun u hu => s150_prod_in hω hu, prod_const, s150_card hω]

lemma s150_prod_all (hω : ω ∈ s062Cfg n (s150S k c e)) :
    ∏ u, s150g σ ℓ ω u = s150β σ ℓ k c e * s150E0 σ k c e ^ (n - (k + c + 3 + e)) := by
  rw [← Finset.prod_sdiff (subset_univ (s062U ω)), mul_comm, s150_prod_U hω]
  congr 1
  rw [Finset.prod_congr rfl fun u hu => s150_g_out hω (mem_sdiff.1 hu).2, prod_const,
    card_sdiff, inter_univ, card_univ, Fintype.card_fin, s062_card_U hω, s150_sum_s]

/-- **The first moment, exactly**: `Pr(Good ω) = 2^{-α} β e₀^{n - t}`. -/
theorem s150_pr_good (hω : ω ∈ s062Cfg n (s150S k c e)) :
    pr (1 / 2) (s150Good σ ℓ ω) =
      (1 / 2 : ℝ) ^ s150α ℓ k c e * s150β σ ℓ k c e *
        s150E0 σ k c e ^ (n - (k + c + 3 + e)) := by
  unfold s150Good
  rw [s149t_pr_hit_eq (s150A ℓ ω) (s150J σ ℓ ω) (fun j => s150H ω j.1 j.2)
    (fun j hj => s150_H_disj_A hω (mem_filter.1 hj).2)
    (fun j hj j' hj' h => s150_H_disj hω (mem_filter.1 hj).2 (mem_filter.1 hj').2 h),
    s150_prod_J, s150_prod_all hω, s150_card_A hω, mul_assoc]

lemma s150_reqIn_sub : ∀ (σ ℓ : Bool) (a : Fin 4),
    s150ReqIn σ ℓ a ⊆ ({0, 1, 2} ∪ (if σ then {3} else ∅) : Finset (Fin 5)) := by decide

/-- `P_a ≥ (7/8) e₀`. -/
lemma s150_P_ge (σ ℓ : Bool) (k c e : ℕ) (a : Fin 4) :
    7 / 8 * s150E0 σ k c e ≤ s150P σ ℓ k c e a := by
  unfold s150P
  refine le_trans ?_ (s149t_prod_sub (s150_reqIn_sub σ ℓ a) _
    fun _ _ => s149t_one_sub_le _)
  obtain ⟨a0, a1⟩ := s149t_one_sub_le k; obtain ⟨b0, b1⟩ := s149t_one_sub_le c
  obtain ⟨c0, c1⟩ := s149t_one_sub_le e; obtain ⟨d0, d1⟩ := s149t_one_sub_le (k + 6)
  cases σ
  · simp only [Bool.false_eq_true, ↓reduceIte, union_empty]
    rw [prod_insert (by decide), prod_insert (by decide), prod_singleton]
    simp only [s150S, s150Tg, s150E0]
    norm_num
    nlinarith [mul_nonneg a0 b0]
  · simp only [↓reduceIte]
    rw [show ({0, 1, 2} ∪ {3} : Finset (Fin 5)) = {0, 1, 2, 3} by decide,
      prod_insert (by decide), prod_insert (by decide), prod_insert (by decide), prod_singleton]
    simp only [s150S, s150Tg, s150E0]
    norm_num
    have : 0 ≤ (1 - (1 / 2 : ℝ) ^ k) * (1 - (1 / 2 : ℝ) ^ c) * (1 - (1 / 2 : ℝ) ^ e) := by
      positivity
    nlinarith

lemma s150_P_le (σ ℓ : Bool) (k c e : ℕ) (a : Fin 4) : s150P σ ℓ k c e a ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => (s149t_one_sub_le _).1) fun _ _ => (s149t_one_sub_le _).2

/-- `β ≥ ((7/8) e₀)^t`. -/
lemma s150_β_ge (σ ℓ : Bool) (k c e : ℕ) :
    (7 / 8 * s150E0 σ k c e) ^ (k + c + 3 + e) ≤ s150β σ ℓ k c e := by
  rw [← s150_sum_s, ← Finset.prod_pow_eq_pow_sum]
  have h0 : 0 ≤ 7 / 8 * s150E0 σ k c e := by
    have := s150_E0_nonneg σ k c e; positivity
  exact Finset.prod_le_prod₀ (fun a _ => pow_nonneg h0 _)
    fun a _ => pow_le_pow_left₀ h0 (s150_P_ge σ ℓ k c e a) _

lemma s150_β_nonneg (σ ℓ : Bool) (k c e : ℕ) : 0 ≤ s150β σ ℓ k c e :=
  le_trans (pow_nonneg (by have := s150_E0_nonneg σ k c e; positivity) _) (s150_β_ge σ ℓ k c e)

end First

end Modal.Random
