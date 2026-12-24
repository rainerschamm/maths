import Maths.Random.PatSMIn

/-!
# S149, `t = 1`, part 1: the data, validity and the first moment (pattern engine)

Theorem 149 (monograph Theorem A.27), the case `t = 1` (exactly one of `y → z`, `z → y` absent),
at `p = 1/2`, as an instance of the pattern engine with inside requirements
(`Maths/Random/PatSMIn.lean`). A configuration is `ω = ![S, C, T, Q]` (`s062Cfg n ![k, c, 3, e]`,
`|T| = 3` as in the book). Parameters: `η = true` for `z ↛ y` (then `Q ↛ T` is prescribed and
the pool condition reads the arrows `u → T`), `η = false` for `y ↛ z` (`T ↛ Q`, arrows `T → u`);
`ℓ` is the loop at `y`.

* the prescribed (absent) arrows `A ω = ⋃_{(a, b) ∈ F} ω a × ω b` over the forbidden pairs
  `F = {S→S, C→S, T→C, S→Q} ∪ {T→T if no loop} ∪ {Q→T or T→Q}` (`s149tForb`);
* the **requirements**: every point `u` has a set `req u ⊆ Fin 5` of requirements "some arrow
  of `H u r` is present" (`s149tH`): `r < 4` is "an arrow from `u` into part `r`" and `r = 4`
  (outside points only) is the pool condition (q1), `S → u` or `u → T` (`η`) / `T → u` (`¬η`).
  `req` depends only on the part of `u` (`s149tReqIn`, `s149tReqOut`): `S`: (d2), (d3);
  `C`: (d2), (d3), (q2); `T`: (d1), (d4) if loop, (q2) if `η`; `Q`: (d1), (d2), (q2), (d3) if
  `¬η`; outside: (d1), (d2), (q2), (q1). The good event `s149tGood` is "the prescribed arrows
  absent and every requirement met"; the outside event `s149tOut` is the requirement of an
  outside point as `PatSM.Avoid` of four failure patterns;
* `s149t_pr_hit_le`, `s149t_pr_hit_eq` (general): prescribed absent arrows and pairwise disjoint
  hitting requirements have probability at most (exactly, if the requirements avoid the
  prescribed arrows) `2^{-|B|} ∏ (1 - 2^{-|H j|})`;
* `s149t_H_disj`, `s149t_H_disj_A`: the requirement sets are pairwise disjoint and avoid `A`;
* `s149t_valid`: the data satisfy `PatData.Valid`; `s149t_card_A`: `|A| = α`;
* **`s149t_pr_good`** (the first moment, exactly): `Pr(Good ω) = 2^{-α} β e₀^{n - t}` with
  `e₀ = (1 - 2^{-k})(1 - 2^{-c})(1 - 2^{-e})(1 - 2^{-(k+3)})` and `β = ∏_a P_a^{|ω a|}`,
  `P_a` the product of the requirement factors of a point of part `a` (`s149tβ`); so the
  engine's `ι` is `1`, and `β ≥ ((7/8) e₀)^t` (`s149t_β_ge`): the factors `7/8` of (d3), (d4)
  are kept, as in the book.
-/

namespace Modal.Random

open Finset Modal.S045 Modal.PatSM

variable {n : ℕ}

/-! ## Prescribed absent arrows and disjoint hitting requirements (general) -/

/-- "Some arrow of `K` is present" depends only on `K`. -/
lemma s149t_dep_hit (K : Finset (Fin n × Fin n)) :
    DependsOn (fun x : Fin n × Fin n → Bool => ∃ i ∈ K, x i = true) ↑K := fun x y h =>
  ⟨fun ⟨i, hi, hx⟩ => ⟨i, hi, by rw [← h i (mem_coe.2 hi)]; exact hx⟩,
    fun ⟨i, hi, hy⟩ => ⟨i, hi, by rw [h i (mem_coe.2 hi)]; exact hy⟩⟩

lemma s149t_pr_hit (K : Finset (Fin n × Fin n)) :
    pr (1 / 2) (fun x : Fin n × Fin n → Bool => ∃ i ∈ K, x i = true) =
      1 - (1 / 2 : ℝ) ^ K.card := by
  have h1 := pr_add_not (p := (1 / 2 : ℝ)) (fun x : Fin n × Fin n → Bool => ∀ i ∈ K, x i = false)
  rw [pr_allFalse] at h1
  have h2 : pr (1 / 2) (fun x : Fin n × Fin n → Bool => ¬ ∀ i ∈ K, x i = false) =
      pr (1 / 2) (fun x : Fin n × Fin n → Bool => ∃ i ∈ K, x i = true) :=
    pr_congr fun x => by simp
  rw [h2, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at h1
  linarith

lemma s149t_pr_hit_core {ι : Type*} (B : Finset (Fin n × Fin n)) (J : Finset ι)
    (H : ι → Finset (Fin n × Fin n)) (hB : ∀ j ∈ J, Disjoint (H j) B)
    (hd : ∀ j ∈ J, ∀ j' ∈ J, j ≠ j' → Disjoint (H j) (H j')) :
    pr (1 / 2) (fun x => (∀ i ∈ B, x i = false) ∧ ∀ j ∈ J, ∃ i ∈ H j, x i = true) =
      (1 / 2 : ℝ) ^ B.card * ∏ j ∈ J, (1 - (1 / 2 : ℝ) ^ (H j).card) := by
  have hdep := DependsOn.forall_finset J (fun j x => ∃ i ∈ H j, x i = true) (fun j => ↑(H j))
    fun j _ => s149t_dep_hit (H j)
  rw [pr_and (dep_allFalse B) hdep, pr_allFalse, pr_forall_finset J
    (fun j x => ∃ i ∈ H j, x i = true) (fun j => ↑(H j)) (fun j _ => s149t_dep_hit (H j))
    (fun j hj j' hj' h => Finset.disjoint_coe.2 (hd j hj j' hj' h))]
  · rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
    exact congrArg _ (Finset.prod_congr rfl fun j _ => s149t_pr_hit (H j))
  · exact Set.disjoint_iUnion₂_right.2 fun j hj => Finset.disjoint_coe.2 (hB j hj).symm

/-- **Prescribed absent arrows and disjoint hitting requirements, exactly.** -/
theorem s149t_pr_hit_eq {ι : Type*} (B : Finset (Fin n × Fin n)) (J : Finset ι)
    (H : ι → Finset (Fin n × Fin n)) (hB : ∀ j ∈ J, Disjoint (H j) B)
    (hd : ∀ j ∈ J, ∀ j' ∈ J, j ≠ j' → Disjoint (H j) (H j')) :
    pr (1 / 2) (fun x => (∀ i ∈ B, x i = false) ∧ ∀ j ∈ J, ∃ i ∈ H j, x i = true) =
      (1 / 2 : ℝ) ^ B.card * ∏ j ∈ J, (1 - (1 / 2 : ℝ) ^ (H j).card) :=
  s149t_pr_hit_core B J H hB hd

/-- **Prescribed absent arrows and disjoint hitting requirements, from above** (the
requirements may meet the prescribed arrows). -/
theorem s149t_pr_hit_le {ι : Type*} (B : Finset (Fin n × Fin n)) (J : Finset ι)
    (H : ι → Finset (Fin n × Fin n))
    (hd : ∀ j ∈ J, ∀ j' ∈ J, j ≠ j' → Disjoint (H j) (H j')) :
    pr (1 / 2) (fun x => (∀ i ∈ B, x i = false) ∧ ∀ j ∈ J, ∃ i ∈ H j, x i = true) ≤
      (1 / 2 : ℝ) ^ B.card * ∏ j ∈ J, (1 - (1 / 2 : ℝ) ^ (H j).card) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set H' := fun j => H j \ B with hH'
  have hmono : pr (1 / 2) (fun x => (∀ i ∈ B, x i = false) ∧ ∀ j ∈ J, ∃ i ∈ H j, x i = true) ≤
      pr (1 / 2) (fun x => (∀ i ∈ B, x i = false) ∧ ∀ j ∈ J, ∃ i ∈ H' j, x i = true) := by
    refine pr_mono hp hp1 fun x ⟨h1, h2⟩ => ⟨h1, fun j hj => ?_⟩
    obtain ⟨i, hi, hx⟩ := h2 j hj
    refine ⟨i, mem_sdiff.2 ⟨hi, fun hiB => ?_⟩, hx⟩
    rw [h1 i hiB] at hx; exact Bool.false_ne_true hx
  refine hmono.trans ?_
  rw [s149t_pr_hit_core B J H' (fun j _ => disjoint_sdiff_self_left)
    (fun j hj j' hj' h => (hd j hj j' hj' h).mono sdiff_subset sdiff_subset)]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun j _ => ?_) fun j _ => ?_)
    (by positivity)
  · have : (1 / 2 : ℝ) ^ (H' j).card ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  · have : (1 / 2 : ℝ) ^ (H j).card ≤ (1 / 2 : ℝ) ^ (H' j).card :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (card_le_card sdiff_subset)
    linarith

/-! ## The data -/

/-- The sizes `(k, c, 3, e)` of `S, C, T, Q`. -/
def s149tS (k c e : ℕ) : Fin 4 → ℕ := ![k, c, 3, e]

/-- The shadow requirements: into `S`, `C`, `Q`, and from `S`. -/
def s149tRq : Fin 4 → Fin 4 × Bool := ![(0, true), (1, true), (3, true), (0, false)]

/-- The forbidden pairs of parts. -/
def s149tForb (η ℓ : Bool) : Finset (Fin 4 × Fin 4) :=
  {(0, 0), (1, 0), (2, 1), (0, 3)} ∪ (if ℓ then ∅ else {(2, 2)}) ∪
    (if η then {(3, 2)} else {(2, 3)})

/-- The prescribed (absent) arrows. -/
def s149tA (η ℓ : Bool) (ω : Fin 4 → Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (s149tForb η ℓ).biUnion fun p => ω p.1 ×ˢ ω p.2

/-- The target part of a requirement `r < 4`. -/
def s149tTg : Fin 5 → Fin 4 := ![0, 1, 2, 3, 0]

/-- The pool condition (q1) of `u`: `S → u`, or `u → T` (`η`), or `T → u` (`¬η`). -/
def s149tPool (η : Bool) (ω : Fin 4 → Finset (Fin n)) (u : Fin n) : Finset (Fin n × Fin n) :=
  ω 0 ×ˢ {u} ∪ (if η then {u} ×ˢ ω 2 else ω 2 ×ˢ {u})

/-- The arrows of requirement `r` of `u`. -/
def s149tH (η : Bool) (ω : Fin 4 → Finset (Fin n)) (u : Fin n) (r : Fin 5) :
    Finset (Fin n × Fin n) :=
  if r = 4 then s149tPool η ω u else {u} ×ˢ ω (s149tTg r)

/-- The requirements of a point of part `a`. -/
def s149tReqIn (η ℓ : Bool) : Fin 4 → Finset (Fin 5) :=
  ![{1, 2}, {1, 2, 3}, {0} ∪ (if ℓ then {2} else ∅) ∪ (if η then {3} else ∅),
    {0, 1, 3} ∪ (if η then ∅ else {2})]

/-- The requirements of a point outside the support. -/
def s149tReqOut : Finset (Fin 5) := {0, 1, 3, 4}

/-- The part of a point. -/
def s149tRole (ω : Fin 4 → Finset (Fin n)) (u : Fin n) : Option (Fin 4) :=
  if u ∈ ω 0 then some 0 else if u ∈ ω 1 then some 1 else if u ∈ ω 2 then some 2
  else if u ∈ ω 3 then some 3 else none

/-- The requirements of a point. -/
def s149tReq (η ℓ : Bool) (ω : Fin 4 → Finset (Fin n)) (u : Fin n) : Finset (Fin 5) :=
  (s149tRole ω u).elim s149tReqOut (s149tReqIn η ℓ)

/-- All requirements, as pairs `(u, r)`. -/
def s149tJ (η ℓ : Bool) (ω : Fin 4 → Finset (Fin n)) : Finset (Fin n × Fin 5) :=
  (univ ×ˢ univ).filter fun j => j.2 ∈ s149tReq η ℓ ω j.1

/-- **The good event**: the prescribed arrows absent and every requirement met. -/
def s149tGood (η ℓ : Bool) (ω : Fin 4 → Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  (∀ i ∈ s149tA η ℓ ω, x i = false) ∧
    ∀ j ∈ s149tJ η ℓ ω, ∃ i ∈ s149tH η ω j.1 j.2, x i = true

/-- The failure patterns of an outside point. -/
def s149tPat (η : Bool) (ω : Fin 4 → Finset (Fin n)) (u : Fin n) (r : Fin 5) : Pat n :=
  ⟨s149tH η ω u r, fun _ => false⟩

/-- The outside event. -/
def s149tOut (η : Bool) (ω : Fin 4 → Finset (Fin n)) (u : Fin n) (x : Fin n × Fin n → Bool) :
    Prop :=
  Avoid s149tReqOut (s149tPat η ω u) x

/-- `e₀ = (1 - 2^{-k})(1 - 2^{-c})(1 - 2^{-e})(1 - 2^{-(k+3)})`. -/
noncomputable def s149tE0 (k c e : ℕ) : ℝ :=
  (1 - (1 / 2 : ℝ) ^ k) * (1 - (1 / 2 : ℝ) ^ c) * (1 - (1 / 2 : ℝ) ^ e) *
    (1 - (1 / 2 : ℝ) ^ (k + 3))

/-- The data. -/
noncomputable def s149tD (n : ℕ) (η ℓ : Bool) (k c e : ℕ) : PatData n 4 4 where
  s := s149tS k c e
  rq := s149tRq
  A := s149tA η ℓ
  Good := s149tGood η ℓ
  Out := s149tOut η
  e0 := s149tE0 k c e

/-- The factor of the requirements of a point of part `a`. -/
noncomputable def s149tP (η ℓ : Bool) (k c e : ℕ) (a : Fin 4) : ℝ :=
  ∏ r ∈ s149tReqIn η ℓ a, (1 - (1 / 2 : ℝ) ^ (s149tS k c e (s149tTg r)))

/-- `β = ∏_a P_a^{|ω a|}`: the factor of all requirements of the points of the support. -/
noncomputable def s149tβ (η ℓ : Bool) (k c e : ℕ) : ℝ :=
  ∏ a : Fin 4, s149tP η ℓ k c e a ^ s149tS k c e a

/-- `α = |A|`. -/
def s149tα (ℓ : Bool) (k c e : ℕ) : ℕ :=
  k * k + c * k + 3 * c + k * e + (if ℓ then 0 else 9) + 3 * e

/-! ## Finite facts -/

lemma s149t_f1 : ∀ (η ℓ : Bool) (a : Fin 4), (4 : Fin 5) ∉ s149tReqIn η ℓ a := by decide

lemma s149t_f2 : ∀ (η ℓ : Bool) (a : Fin 4), ∀ r ∈ s149tReqIn η ℓ a,
    (a, s149tTg r) ∉ s149tForb η ℓ := by decide

lemma s149t_f3 : ∀ r r' : Fin 5, r ≠ 4 → r' ≠ 4 → s149tTg r = s149tTg r' → r = r' := by decide

lemma s149t_f4 : ∀ r ∈ s149tReqOut, r ≠ 4 → s149tTg r ≠ 2 := by decide

lemma s149t_f5 : ∀ (η ℓ : Bool) (a : Fin 4), (s149tReqIn η ℓ a).card ≤ 4 := by decide

/-! ## Configurations -/

section Cfg

variable {k c e : ℕ} {ω : Fin 4 → Finset (Fin n)}

lemma s149t_sum_s (k c e : ℕ) : ∑ a, s149tS k c e a = k + c + 3 + e := by
  simp [s149tS, Fin.sum_univ_four]

lemma s149t_card (hω : ω ∈ s062Cfg n (s149tS k c e)) (a : Fin 4) :
    (ω a).card = s149tS k c e a := (s062_mem_cfg.1 hω).1 a

lemma s149t_key (hω : ω ∈ s062Cfg n (s149tS k c e)) {a b : Fin 4} {w : Fin n}
    (ha : w ∈ ω a) (hb : w ∈ ω b) : a = b := by
  by_contra h
  exact Finset.disjoint_left.1 ((s062_mem_cfg.1 hω).2 a b h) ha hb

lemma s149t_role_eq (hω : ω ∈ s062Cfg n (s149tS k c e)) {u : Fin n} {a : Fin 4}
    (h : u ∈ ω a) : s149tRole ω u = some a := by
  unfold s149tRole
  by_cases h0 : u ∈ ω 0
  · simp only [h0, ↓reduceIte]; rw [s149t_key hω h0 h]
  simp only [h0, ↓reduceIte]
  by_cases h1 : u ∈ ω 1
  · simp only [h1, ↓reduceIte]; rw [s149t_key hω h1 h]
  simp only [h1, ↓reduceIte]
  by_cases h2 : u ∈ ω 2
  · simp only [h2, ↓reduceIte]; rw [s149t_key hω h2 h]
  simp only [h2, ↓reduceIte]
  by_cases h3 : u ∈ ω 3
  · simp only [h3, ↓reduceIte]; rw [s149t_key hω h3 h]
  exfalso
  fin_cases a
  · exact h0 h
  · exact h1 h
  · exact h2 h
  · exact h3 h

lemma s149t_role_none {u : Fin n} (h : u ∉ s062U ω) : s149tRole ω u = none := by
  have h' : ∀ a, u ∉ ω a := fun a ha => h (s062_sub_U ω a ha)
  simp [s149tRole, h']

lemma s149t_role_mem {u : Fin n} {a : Fin 4} (h : s149tRole ω u = some a) : u ∈ ω a := by
  unfold s149tRole at h
  split_ifs at h <;> simp_all

lemma s149t_role_none_iff {u : Fin n} : s149tRole ω u = none ↔ u ∉ s062U ω := by
  refine ⟨fun h hu => ?_, s149t_role_none⟩
  obtain ⟨a, ha⟩ := s062_mem_U.1 hu
  unfold s149tRole at h
  split_ifs at h with h0 h1 h2 h3
  fin_cases a
  · exact h0 ha
  · exact h1 ha
  · exact h2 ha
  · exact h3 ha

lemma s149t_req_in (hω : ω ∈ s062Cfg n (s149tS k c e)) {η ℓ : Bool} {u : Fin n} {a : Fin 4}
    (h : u ∈ ω a) : s149tReq η ℓ ω u = s149tReqIn η ℓ a := by
  simp [s149tReq, s149t_role_eq hω h]

lemma s149t_req_out (η ℓ : Bool) {u : Fin n} (h : u ∉ s062U ω) :
    s149tReq η ℓ ω u = s149tReqOut := by
  simp [s149tReq, s149t_role_none h]

/-- A requirement `4` belongs to an outside point. -/
lemma s149t_four_out (hω : ω ∈ s062Cfg n (s149tS k c e)) {η ℓ : Bool} {u : Fin n}
    (h : (4 : Fin 5) ∈ s149tReq η ℓ ω u) : u ∉ s062U ω := by
  intro hu
  obtain ⟨a, ha⟩ := s062_mem_U.1 hu
  rw [s149t_req_in hω ha] at h
  exact s149t_f1 η ℓ a h

lemma s149t_mem_H {η : Bool} {u a b : Fin n} {r : Fin 5} :
    (a, b) ∈ s149tH η ω u r ↔ (r ≠ 4 ∧ a = u ∧ b ∈ ω (s149tTg r)) ∨
      (r = 4 ∧ ((a ∈ ω 0 ∧ b = u) ∨ (η = true ∧ a = u ∧ b ∈ ω 2) ∨
        (η = false ∧ a ∈ ω 2 ∧ b = u))) := by
  unfold s149tH s149tPool
  by_cases hr : r = 4
  · subst hr
    cases η <;> simp only [↓reduceIte, mem_union, mem_product, mem_singleton,
      Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, false_or, or_false, ne_eq,
      not_true_eq_false]
  · simp only [hr, ↓reduceIte, mem_product, mem_singleton, ne_eq, not_false_eq_true,
      true_and, false_and, or_false]

end Cfg

/-! ## The requirement sets -/

section Req

variable {η ℓ : Bool} {k c e : ℕ} {ω : Fin 4 → Finset (Fin n)}

/-- **The requirement sets are pairwise disjoint.** -/
theorem s149t_H_disj (hω : ω ∈ s062Cfg n (s149tS k c e)) {u u' : Fin n} {r r' : Fin 5}
    (hr : r ∈ s149tReq η ℓ ω u) (hr' : r' ∈ s149tReq η ℓ ω u') (hne : (u, r) ≠ (u', r')) :
    Disjoint (s149tH η ω u r) (s149tH η ω u' r') := by
  have hsub : ∀ a, ω a ⊆ s062U ω := s062_sub_U ω
  rw [Finset.disjoint_left]
  rintro ⟨a, b⟩ h1 h2
  rw [s149t_mem_H] at h1 h2
  rcases h1 with ⟨hr4, rfl, hb⟩ | ⟨rfl, hp⟩ <;> rcases h2 with ⟨hr4', hau, hb'⟩ | ⟨rfl, hp'⟩
  · subst hau
    exact hne (by rw [s149t_f3 r r' hr4 hr4' (s149t_key hω hb hb')])
  · have hu' := s149t_four_out hω hr'
    rcases hp' with ⟨-, rfl⟩ | ⟨-, rfl, hb2⟩ | ⟨-, -, rfl⟩
    · exact hu' (hsub _ hb)
    · rw [s149t_req_out η ℓ hu'] at hr
      exact s149t_f4 r hr hr4 (s149t_key hω hb hb2)
    · exact hu' (hsub _ hb)
  · have hu := s149t_four_out hω hr
    subst hau
    rcases hp with ⟨-, rfl⟩ | ⟨-, hau2, hb2⟩ | ⟨-, -, rfl⟩
    · exact hu (hsub _ hb')
    · subst hau2
      rw [s149t_req_out η ℓ hu] at hr'
      exact s149t_f4 r' hr' hr4' (s149t_key hω hb' hb2)
    · exact hu (hsub _ hb')
  · have hu := s149t_four_out hω hr
    have hu' := s149t_four_out hω hr'
    have huu : u ≠ u' := fun h => hne (by rw [h])
    rcases hp with ⟨ha, rfl⟩ | ⟨hη, rfl, hb⟩ | ⟨hη, ha, rfl⟩ <;>
      rcases hp' with ⟨ha', hb'⟩ | ⟨hη', hau', hb'⟩ | ⟨hη', ha', hb'⟩
    · exact huu hb'
    · exact hu' (hau' ▸ hsub _ ha)
    · exact huu hb'
    · exact hu' (hb' ▸ hsub _ hb)
    · exact huu hau'
    · rw [hη] at hη'; exact Bool.noConfusion hη'
    · exact huu hb'
    · rw [hη] at hη'; exact Bool.noConfusion hη'
    · exact huu hb'

/-- **The requirement sets avoid the prescribed arrows.** -/
theorem s149t_H_disj_A (hω : ω ∈ s062Cfg n (s149tS k c e)) {u : Fin n} {r : Fin 5}
    (hr : r ∈ s149tReq η ℓ ω u) : Disjoint (s149tH η ω u r) (s149tA η ℓ ω) := by
  have hsub : ∀ a, ω a ⊆ s062U ω := s062_sub_U ω
  rw [Finset.disjoint_left]
  rintro ⟨a, b⟩ h1 h2
  obtain ⟨p, hp, hab⟩ := mem_biUnion.1 h2
  rw [mem_product] at hab
  rw [s149t_mem_H] at h1
  rcases h1 with ⟨-, rfl, hb⟩ | ⟨rfl, hq⟩
  · rw [s149t_req_in hω hab.1] at hr
    have e : p = (p.1, s149tTg r) := by rw [← s149t_key hω hab.2 hb]
    exact s149t_f2 η ℓ p.1 r hr (e ▸ hp)
  · have hu := s149t_four_out hω hr
    rcases hq with ⟨-, rfl⟩ | ⟨-, rfl, -⟩ | ⟨-, -, rfl⟩
    · exact hu (hsub _ hab.2)
    · exact hu (hsub _ hab.1)
    · exact hu (hsub _ hab.2)

/-- The requirement sets lie between the point and the support. -/
lemma s149t_H_sub (ω : Fin 4 → Finset (Fin n)) (u : Fin n) (r : Fin 5) :
    s149tH η ω u r ⊆ s062KK (s062U ω) u := by
  have hsub : ∀ a, ω a ⊆ s062U ω := s062_sub_U ω
  rintro ⟨a, b⟩ h
  rw [s149t_mem_H] at h
  unfold s062KK
  simp only [mem_union, mem_product, mem_singleton]
  rcases h with ⟨-, rfl, hb⟩ | ⟨-, ⟨ha, rfl⟩ | ⟨-, rfl, hb⟩ | ⟨-, ha, rfl⟩⟩
  · exact Or.inl ⟨rfl, hsub _ hb⟩
  · exact Or.inr ⟨hsub _ ha, rfl⟩
  · exact Or.inl ⟨rfl, hsub _ hb⟩
  · exact Or.inr ⟨hsub _ ha, rfl⟩

/-- The requirement sets of a point of the support start at the point. -/
lemma s149t_H_in (hω : ω ∈ s062Cfg n (s149tS k c e)) {u : Fin n} {r : Fin 5}
    (hr : r ∈ s149tReq η ℓ ω u) (hu : u ∈ s062U ω) :
    s149tH η ω u r = {u} ×ˢ ω (s149tTg r) := by
  have h4 : r ≠ 4 := fun h => s149t_four_out hω (h ▸ hr) hu
  simp [s149tH, h4]

lemma s149t_card_pool (hω : ω ∈ s062Cfg n (s149tS k c e)) {u : Fin n} (hu : u ∉ s062U ω) :
    (s149tPool η ω u).card = k + 3 := by
  have hsub : ∀ a, ω a ⊆ s062U ω := s062_sub_U ω
  have hd : Disjoint (ω 0 ×ˢ {u}) (if η then {u} ×ˢ ω 2 else ω 2 ×ˢ {u}) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [mem_product, mem_singleton] at h1
    cases η
    · simp only [Bool.false_eq_true, ↓reduceIte, mem_product, mem_singleton] at h2
      exact absurd (s149t_key hω h1.1 h2.1) (by decide)
    · simp only [↓reduceIte, mem_product, mem_singleton] at h2
      exact hu (h2.1 ▸ hsub _ h1.1)
  unfold s149tPool
  rw [card_union_of_disjoint hd, card_product, card_singleton, s149t_card hω 0]
  cases η <;> simp [s149t_card hω 2, s149tS]

/-- The sizes of the requirement sets of an outside point. -/
lemma s149t_card_H_out (hω : ω ∈ s062Cfg n (s149tS k c e)) {u : Fin n} (hu : u ∉ s062U ω)
    (r : Fin 5) : (s149tH η ω u r).card =
      if r = 4 then k + 3 else s149tS k c e (s149tTg r) := by
  by_cases h4 : r = 4
  · subst h4; simp only [s149tH, ↓reduceIte]; exact s149t_card_pool hω hu
  · simp [s149tH, h4, s149t_card hω]

/-- The factor of an outside point: `e₀`. -/
lemma s149t_prod_out (hω : ω ∈ s062Cfg n (s149tS k c e)) {u : Fin n} (hu : u ∉ s062U ω) :
    ∏ r ∈ s149tReqOut, (1 - (1 / 2 : ℝ) ^ (s149tH η ω u r).card) = s149tE0 k c e := by
  simp only [s149t_card_H_out hω hu]
  rw [show s149tReqOut = ({0, 1, 3, 4} : Finset (Fin 5)) from rfl,
    prod_insert (by decide), prod_insert (by decide), prod_insert (by decide), prod_singleton]
  simp [s149tE0, s149tS, s149tTg]
  ring

/-- The factor of a point of part `a`: `P_a`. -/
lemma s149t_prod_in (hω : ω ∈ s062Cfg n (s149tS k c e)) {u : Fin n} {a : Fin 4}
    (hu : u ∈ ω a) :
    ∏ r ∈ s149tReq η ℓ ω u, (1 - (1 / 2 : ℝ) ^ (s149tH η ω u r).card) = s149tP η ℓ k c e a := by
  have hU : u ∈ s062U ω := s062_sub_U ω a hu
  rw [s149t_req_in hω hu]
  unfold s149tP
  refine Finset.prod_congr rfl fun r hr => ?_
  rw [s149t_H_in hω (by rw [s149t_req_in hω hu]; exact hr) hU, card_product, card_singleton,
    one_mul, s149t_card hω]

end Req

/-! ## The outside event and validity -/

section Valid

variable {η ℓ : Bool} {k c e : ℕ} {ω : Fin 4 → Finset (Fin n)}

lemma s149t_pr_out (hω : ω ∈ s062Cfg n (s149tS k c e)) {u : Fin n} (hu : u ∉ s062U ω) :
    pr (1 / 2) (s149tOut η ω u) = s149tE0 k c e := by
  unfold s149tOut
  rw [psm_pr_avoid_eq _ _ fun r hr r' hr' h => s149t_H_disj (ℓ := false) hω
    (by rw [s149t_req_out η false hu]; exact hr) (by rw [s149t_req_out η false hu]; exact hr')
    (fun h' => h (Prod.mk.inj h').2)]
  simp only [s149tPat, psm_pr_cyl_half]
  exact s149t_prod_out hω hu

lemma s149t_E0_pos {k c e : ℕ} (hk : 1 ≤ k) (hc : 1 ≤ c) (he : 1 ≤ e) : 0 < s149tE0 k c e := by
  have h : ∀ j : ℕ, 1 ≤ j → 0 < 1 - (1 / 2 : ℝ) ^ j := fun j hj => by
    have : (1 / 2 : ℝ) ^ j ≤ 1 / 2 := by
      calc (1 / 2 : ℝ) ^ j ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
        _ = 1 / 2 := by norm_num
    linarith
  unfold s149tE0
  have := h k hk; have := h c hc; have := h e he; have := h (k + 3) (by omega)
  positivity

lemma s149t_one_sub_le (j : ℕ) : 0 ≤ 1 - (1 / 2 : ℝ) ^ j ∧ 1 - (1 / 2 : ℝ) ^ j ≤ 1 := by
  have := pow_le_one₀ (n := j) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have := pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) j
  constructor <;> linarith

lemma s149t_E0_le (k c e : ℕ) : s149tE0 k c e ≤ 1 := by
  unfold s149tE0
  obtain ⟨a0, a1⟩ := s149t_one_sub_le k; obtain ⟨b0, b1⟩ := s149t_one_sub_le c
  obtain ⟨c0, c1⟩ := s149t_one_sub_le e; obtain ⟨d0, d1⟩ := s149t_one_sub_le (k + 3)
  calc _ ≤ (1 : ℝ) * 1 * 1 * 1 := by gcongr
    _ = 1 := by norm_num

/-- The map from the requirements of an outside point to the shadow requirements. -/
def s149tρ : Fin 5 → Fin 4 := ![0, 1, 0, 2, 3]

lemma s149t_f6 : ∀ a ∈ s149tReqOut, ∀ b ∈ s149tReqOut, s149tρ a = s149tρ b → a = b := by
  decide

lemma s149t_shadow (η : Bool) (ω : Fin 4 → Finset (Fin n)) (u : Fin n) :
    ∀ r ∈ s149tReqOut, s062H s149tRq ω u (s149tρ r) ⊆ (s149tPat η ω u r).K := by
  intro r hr
  have hr' : r = 0 ∨ r = 1 ∨ r = 3 ∨ r = 4 := by
    revert r; decide
  rcases hr' with rfl | rfl | rfl | rfl
  · simp [s062H, s149tRq, s149tρ, s149tPat, s149tH, s149tTg]
  · simp [s062H, s149tRq, s149tρ, s149tPat, s149tH, s149tTg]
  · simp [s062H, s149tRq, s149tρ, s149tPat, s149tH, s149tTg]
  · intro i hi
    simp only [s062H, s149tRq, s149tρ, Matrix.cons_val] at hi
    simp only [s149tPat, s149tH, ↓reduceIte, s149tPool]
    exact mem_union_left _ hi

lemma s149t_out_pair (hω : ω ∈ s062Cfg n (s149tS k c e)) {ω' : Fin 4 → Finset (Fin n)}
    (hω' : ω' ∈ s062Cfg n (s149tS k c e)) {u : Fin n} (hu : u ∉ s062U ω) (hu' : u ∉ s062U ω') :
    pr (1 / 2) (fun x => s149tOut η ω u x ∧ s149tOut η ω' u x) ≤
      s149tE0 k c e ^ 2 + ∑ rs : Fin 4 × Fin 4,
        (1 - 1 / 2 : ℝ) ^ (s062H s149tRq ω u rs.1 ∪ s062H s149tRq ω' u rs.2).card :=
  psm_out_pair_of_avoid s149tReqOut (s149tPat η ω u) s149tReqOut (s149tPat η ω' u) s149tRq ω ω'
    u s149tρ s149tρ (s149t_shadow η ω u) (s149t_shadow η ω' u)
    (fun a ha b hb h => s149t_f6 a ha b hb h) (fun a ha b hb h => s149t_f6 a ha b hb h)
    (s149t_pr_out hω hu) (s149t_pr_out hω' hu')

lemma s149t_good_E {x : Fin n × Fin n → Bool}
    (hG : s149tGood η ℓ ω x) {u : Fin n} (hu : u ∉ s062U ω) : s149tOut η ω u x := by
  intro r hr hcyl
  have hj : (u, r) ∈ s149tJ η ℓ ω := by
    simp only [s149tJ, mem_filter, mem_product, mem_univ, true_and]
    rw [s149t_req_out η ℓ hu]; exact hr
  obtain ⟨i, hi, hx⟩ := hG.2 _ hj
  have := hcyl i hi
  simp only [s149tPat] at this
  rw [this] at hx; exact Bool.false_ne_true hx

lemma s149t_A_sub (ω : Fin 4 → Finset (Fin n)) : s149tA η ℓ ω ⊆ s062U ω ×ˢ s062U ω :=
  biUnion_subset.2 fun _ _ => product_subset_product (s062_sub_U ω _) (s062_sub_U ω _)

/-- **The data are valid.** -/
theorem s149t_valid (η ℓ : Bool) {k c e : ℕ} (hk : 1 ≤ k) (hc : 1 ≤ c) (he : 1 ≤ e) :
    (s149tD n η ℓ k c e).Valid where
  A_sub := s149t_A_sub
  good_A := fun _ _ => ⟨fun _ => false, fun _ hG i hi => hG.1 i hi⟩
  good_E := fun _ _ _ hG _ hu => s149t_good_E hG hu
  out_dep := fun ω _ u _ => psm_dep_avoid _ _ fun r _ => s149t_H_sub ω u r
  out_pair := fun _ hω _ hω' _ hu hu' => s149t_out_pair hω hω' hu hu'
  e0_pos := s149t_E0_pos hk hc he
  e0_le := s149t_E0_le k c e

lemma s149t_forb_eq : ∀ η ℓ : Bool, s149tForb η ℓ =
    {(0, 0), (1, 0), (2, 1), (0, 3)} ∪ (if ℓ then ∅ else {(2, 2)}) ∪
      (if η then {(3, 2)} else {(2, 3)}) := fun _ _ => rfl

/-- `|A ω| = α`. -/
theorem s149t_card_A (hω : ω ∈ s062Cfg n (s149tS k c e)) :
    (s149tA η ℓ ω).card = s149tα ℓ k c e := by
  unfold s149tA
  rw [card_biUnion fun p _ p' _ hpp' => by
    by_cases h1 : p.1 = p'.1
    · have h2 : p.2 ≠ p'.2 := fun h2 => hpp' (Prod.ext h1 h2)
      exact disjoint_product.2 (Or.inr ((s062_mem_cfg.1 hω).2 _ _ h2))
    · exact disjoint_product.2 (Or.inl ((s062_mem_cfg.1 hω).2 _ _ h1))]
  simp only [card_product, s149t_card hω]
  cases η <;> cases ℓ <;>
    simp [s149tForb, s149tS, s149tα, Finset.sum_insert] <;> ring

end Valid

/-! ## The first moment -/

section First

variable {η ℓ : Bool} {k c e : ℕ} {ω : Fin 4 → Finset (Fin n)}

/-- The factor of each point. -/
noncomputable def s149tg (η ℓ : Bool) (ω : Fin 4 → Finset (Fin n)) (u : Fin n) : ℝ :=
  ∏ r ∈ s149tReq η ℓ ω u, (1 - (1 / 2 : ℝ) ^ (s149tH η ω u r).card)

lemma s149t_prod_J (η ℓ : Bool) (ω : Fin 4 → Finset (Fin n)) :
    ∏ j ∈ s149tJ η ℓ ω, (1 - (1 / 2 : ℝ) ^ (s149tH η ω j.1 j.2).card) =
      ∏ u, s149tg η ℓ ω u := by
  unfold s149tJ s149tg
  rw [Finset.prod_filter, Finset.prod_product]
  refine Finset.prod_congr rfl fun u _ => ?_
  dsimp only
  rw [Finset.prod_ite_mem, univ_inter]

lemma s149t_g_out (hω : ω ∈ s062Cfg n (s149tS k c e)) {u : Fin n} (hu : u ∉ s062U ω) :
    s149tg η ℓ ω u = s149tE0 k c e := by
  unfold s149tg; rw [s149t_req_out η ℓ hu]; exact s149t_prod_out hω hu

lemma s149t_prod_U (hω : ω ∈ s062Cfg n (s149tS k c e)) :
    ∏ u ∈ s062U ω, s149tg η ℓ ω u = s149tβ η ℓ k c e := by
  unfold s062U s149tβ s149tg
  rw [prod_biUnion fun a _ b _ hab => (s062_mem_cfg.1 hω).2 a b hab]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Finset.prod_congr rfl fun u hu => s149t_prod_in hω hu, prod_const, s149t_card hω]

lemma s149t_prod_all (hω : ω ∈ s062Cfg n (s149tS k c e)) :
    ∏ u, s149tg η ℓ ω u = s149tβ η ℓ k c e * s149tE0 k c e ^ (n - (k + c + 3 + e)) := by
  rw [← Finset.prod_sdiff (subset_univ (s062U ω)), mul_comm, s149t_prod_U hω]
  congr 1
  rw [Finset.prod_congr rfl fun u hu => s149t_g_out hω (mem_sdiff.1 hu).2, prod_const,
    card_sdiff, inter_univ, card_univ, Fintype.card_fin, s062_card_U hω, s149t_sum_s]

/-- **The first moment, exactly**: `Pr(Good ω) = 2^{-α} β e₀^{n - t}`. -/
theorem s149t_pr_good (hω : ω ∈ s062Cfg n (s149tS k c e)) :
    pr (1 / 2) (s149tGood η ℓ ω) =
      (1 / 2 : ℝ) ^ s149tα ℓ k c e * s149tβ η ℓ k c e *
        s149tE0 k c e ^ (n - (k + c + 3 + e)) := by
  unfold s149tGood
  rw [s149t_pr_hit_eq (s149tA η ℓ ω) (s149tJ η ℓ ω) (fun j => s149tH η ω j.1 j.2)
    (fun j hj => s149t_H_disj_A hω (mem_filter.1 hj).2)
    (fun j hj j' hj' h => s149t_H_disj hω (mem_filter.1 hj).2 (mem_filter.1 hj').2 h),
    s149t_prod_J, s149t_prod_all hω, s149t_card_A hω, mul_assoc]

/-- A product over a superset of factors in `[0, 1]` is smaller. -/
lemma s149t_prod_sub {R R' : Finset (Fin 5)} (h : R ⊆ R') (f : Fin 5 → ℝ)
    (hf : ∀ r ∈ R', 0 ≤ f r ∧ f r ≤ 1) : ∏ r ∈ R', f r ≤ ∏ r ∈ R, f r := by
  rw [← Finset.prod_sdiff h]
  have h1 : ∏ r ∈ R' \ R, f r ≤ 1 :=
    Finset.prod_le_one₀ (fun r hr => (hf r (mem_sdiff.1 hr).1).1)
      fun r hr => (hf r (mem_sdiff.1 hr).1).2
  have h0 : 0 ≤ ∏ r ∈ R, f r := Finset.prod_nonneg fun r hr => (hf r (h hr)).1
  nlinarith

lemma s149t_reqIn_sub : ∀ (η ℓ : Bool) (a : Fin 4),
    s149tReqIn η ℓ a ⊆ ({0, 1, 2, 3} : Finset (Fin 5)) := by decide

/-- `P_a ≥ (7/8) e₀`. -/
lemma s149t_P_ge (η ℓ : Bool) (k c e : ℕ) (a : Fin 4) :
    7 / 8 * s149tE0 k c e ≤ s149tP η ℓ k c e a := by
  unfold s149tP
  refine le_trans ?_ (s149t_prod_sub (s149t_reqIn_sub η ℓ a) _
    fun _ _ => s149t_one_sub_le _)
  rw [prod_insert (by decide), prod_insert (by decide), prod_insert (by decide), prod_singleton]
  simp only [s149tS, s149tTg, s149tE0]
  norm_num
  obtain ⟨a0, a1⟩ := s149t_one_sub_le k; obtain ⟨b0, b1⟩ := s149t_one_sub_le c
  obtain ⟨c0, c1⟩ := s149t_one_sub_le e; obtain ⟨d0, d1⟩ := s149t_one_sub_le (k + 3)
  have : 0 ≤ (1 - (1 / 2 : ℝ) ^ k) * (1 - (1 / 2 : ℝ) ^ c) * (1 - (1 / 2 : ℝ) ^ e) := by
    positivity
  nlinarith

lemma s149t_P_le (η ℓ : Bool) (k c e : ℕ) (a : Fin 4) : s149tP η ℓ k c e a ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => (s149t_one_sub_le _).1) fun _ _ => (s149t_one_sub_le _).2

/-- `β ≥ ((7/8) e₀)^t`. -/
lemma s149t_β_ge (η ℓ : Bool) (k c e : ℕ) :
    (7 / 8 * s149tE0 k c e) ^ (k + c + 3 + e) ≤ s149tβ η ℓ k c e := by
  rw [← s149t_sum_s, ← Finset.prod_pow_eq_pow_sum]
  have h0 : 0 ≤ 7 / 8 * s149tE0 k c e := by
    unfold s149tE0
    obtain ⟨a0, -⟩ := s149t_one_sub_le k; obtain ⟨b0, -⟩ := s149t_one_sub_le c
    obtain ⟨c0, -⟩ := s149t_one_sub_le e; obtain ⟨d0, -⟩ := s149t_one_sub_le (k + 3)
    positivity
  exact Finset.prod_le_prod₀ (fun a _ => pow_nonneg h0 _)
    fun a _ => pow_le_pow_left₀ h0 (s149t_P_ge η ℓ k c e a) _

end First

end Modal.Random
