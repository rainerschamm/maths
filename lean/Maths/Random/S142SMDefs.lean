import Maths.Random.PatSMFar
import Maths.Random.S142Part

/-!
# S142 with the pattern engine, part 1: the data, validity and the first moment

Theorem 142 (monograph Theorem A.46), at `p = 1/2`, as an instance of the pattern engine
(`Maths/Random/PatSM.lean`, `PatSMFar.lean`). A configuration `(v, S, C₁, C₂)` is the tuple
`ω = ![S, C₁, C₂, {v}]` (`s062Cfg n ![k, c, c, 1]`), and its good event is the event `H_ω` of
`Maths/Random/S142Part.lean` (`s142Good`), read at the point of `ω 3`.

* the prescribed arrows `A ω = T × S ∪ ({v} × S if y ↛ s) ∪ U × {v} ∪ ({v} × Cᵢ if rᵢ)` with
  `T = S ∪ C₁ ∪ C₂`, `U = T ∪ {v}`, and values `s142smVal` (the book's `F_ω`);
* the **outside event** of a point `u ∉ U` (`s142smOut`): three failure patterns, "no arrow from
  `u` into `S`", "… into `C₁`", "… into `C₂`"; its probability is exactly
  `e₀ = (1 - 2^{-k})(1 - 2^{-c})²` (`s142sm_pr_out`);
* the shadow requirements `S`, `C₁`, `C₂` (out) (`s142smRq`);
* `s142sm_valid`: the data satisfy `PatData.Valid`;
* `s142sm_card_A`: `|A ω| = α = (k + 2c) k + ι k + (k + 2c + 1) + (r₁ + r₂) c`;
* **`s142sm_pr_good_ge`** (the first moment): `Pr(H_ω) ≥ 2^{-α} ι' e₀^{n - t}` with
  `ι' = 1 - t (2^{-k} + 2 · 2^{-c})`, `t = k + 2c + 1`: the prescribed arrows, the requirements
  of the points of the support by a union bound (`PatSM.psm_pr_in_ge`), and the outside points
  exactly.

Not reviewed by a person.
-/

namespace Modal.Random

open Finset Modal.S045 Modal.PatSM

variable {n : ℕ}

/-! ## The data -/

/-- The sizes `(k, c, c, 1)`. -/
def s142smS (k c : ℕ) : Fin 4 → ℕ := ![k, c, c, 1]

/-- The shadow requirements: into `S`, `C₁`, `C₂`. -/
def s142smRq : Fin 3 → Fin 4 × Bool := ![(0, true), (1, true), (2, true)]

/-- The prescribed arrows. -/
def s142smA (P : S142Par) (ω : Fin 4 → Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (ω 0 ∪ ω 1 ∪ ω 2) ×ˢ ω 0 ∪ (if P.ys then ∅ else ω 3 ×ˢ ω 0) ∪
    (ω 0 ∪ ω 1 ∪ ω 2 ∪ ω 3) ×ˢ ω 3 ∪ (if P.r₁ then ω 3 ×ˢ ω 1 else ∅) ∪
    (if P.r₂ then ω 3 ×ˢ ω 2 else ∅)

/-- Their values. -/
def s142smVal (P : S142Par) (ω : Fin 4 → Finset (Fin n)) (i : Fin n × Fin n) : Bool :=
  if i.2 ∈ ω 3 then (if i.1 ∈ ω 0 then P.sy else if i.1 ∈ ω 1 then P.a₁ else if i.1 ∈ ω 2 then P.a₂
    else P.ly) else if i.2 ∈ ω 1 then P.b₁ else if i.2 ∈ ω 2 then P.b₂ else false

/-- The good event: `H` at the point of `ω 3`. -/
def s142smGood (P : S142Par) (ω : Fin 4 → Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  ∀ v ∈ ω 3, s142Good P v (ω 0) (ω 1) (ω 2) x

/-- The failure patterns of an outside point `u`: no arrow from `u` into `ω r`. -/
def s142smPat (ω : Fin 4 → Finset (Fin n)) (u : Fin n) (r : Fin 3) : Pat n :=
  ⟨s062H s142smRq ω u r, fun _ => false⟩

/-- The outside event. -/
def s142smOut (ω : Fin 4 → Finset (Fin n)) (u : Fin n) (x : Fin n × Fin n → Bool) : Prop :=
  Avoid univ (s142smPat ω u) x

/-- `e₀ = (1 - 2^{-k})(1 - 2^{-c})(1 - 2^{-c})`. -/
noncomputable def s142smE0 (k c : ℕ) : ℝ :=
  (1 - (1 / 2 : ℝ) ^ k) * (1 - (1 / 2 : ℝ) ^ c) * (1 - (1 / 2 : ℝ) ^ c)

/-- The data. -/
noncomputable def s142smD (n : ℕ) (P : S142Par) (k c : ℕ) : PatData n 4 3 where
  s := s142smS k c
  rq := s142smRq
  A := s142smA P
  Good := s142smGood P
  Out := s142smOut
  e0 := s142smE0 k c

/-- `α = (k + 2c) k + ι k + (k + 2c + 1) + (r₁ + r₂) c`. -/
def s142smα (P : S142Par) (k c : ℕ) : ℕ :=
  (k + 2 * c) * k + (if P.ys then 0 else k) + (k + 2 * c + 1) + (if P.r₁ then c else 0) +
    (if P.r₂ then c else 0)

/-- `ι = 1 - t (2^{-k} + 2^{-c} + 2^{-c})`. -/
noncomputable def s142smι (k c : ℕ) : ℝ :=
  1 - (k + 2 * c + 1 : ℕ) * ((1 / 2 : ℝ) ^ k + (1 / 2 : ℝ) ^ c + (1 / 2 : ℝ) ^ c)

/-! ## Configurations -/

section Cfg

variable {k c : ℕ} {ω : Fin 4 → Finset (Fin n)}

lemma s142sm_U (ω : Fin 4 → Finset (Fin n)) : s062U ω = ω 0 ∪ ω 1 ∪ ω 2 ∪ ω 3 := by
  ext u; simp [s062_mem_U, Fin.exists_fin_succ]

lemma s142sm_sum_s (k c : ℕ) : ∑ a, s142smS k c a = k + 2 * c + 1 := by
  simp [s142smS, Fin.sum_univ_four]; ring

/-- Unpacking a configuration. -/
lemma s142sm_cfg (hω : ω ∈ s062Cfg n (s142smS k c)) :
    (ω 0).card = k ∧ (ω 1).card = c ∧ (ω 2).card = c ∧ (∃ v, ω 3 = {v}) ∧
      Disjoint (ω 0) (ω 1) ∧ Disjoint (ω 0) (ω 2) ∧ Disjoint (ω 0) (ω 3) ∧
      Disjoint (ω 1) (ω 2) ∧ Disjoint (ω 1) (ω 3) ∧ Disjoint (ω 2) (ω 3) := by
  obtain ⟨hc, hd⟩ := s062_mem_cfg.1 hω
  have h3 : (ω 3).card = 1 := by simpa [s142smS] using hc 3
  exact ⟨by simpa [s142smS] using hc 0, by simpa [s142smS] using hc 1,
    by simpa [s142smS] using hc 2, card_eq_one.1 h3, hd 0 1 (by decide), hd 0 2 (by decide),
    hd 0 3 (by decide), hd 1 2 (by decide), hd 1 3 (by decide), hd 2 3 (by decide)⟩

lemma s142sm_card_U (hω : ω ∈ s062Cfg n (s142smS k c)) :
    (s062U ω).card = k + 2 * c + 1 := by
  rw [s062_card_U hω, s142sm_sum_s]

/-- Disjointness of the parts, pointwise. -/
lemma s142sm_key (hω : ω ∈ s062Cfg n (s142smS k c)) :
    ∀ a b : Fin 4, a ≠ b → ∀ w, w ∈ ω a → w ∉ ω b := fun a b hab _ h1 h2 =>
  Finset.disjoint_left.1 ((s062_mem_cfg.1 hω).2 a b hab) h1 h2

end Cfg

/-! ## The outside event -/

section Out

variable {k c : ℕ} {ω : Fin 4 → Finset (Fin n)}

lemma s142sm_H (ω : Fin 4 → Finset (Fin n)) (u : Fin n) (r : Fin 3) :
    s062H s142smRq ω u r = {u} ×ˢ ω r.castSucc := by
  fin_cases r <;> rfl

lemma s142sm_pat_sub (ω : Fin 4 → Finset (Fin n)) (u : Fin n) (r : Fin 3) :
    (s142smPat ω u r).K ⊆ s062KK (s062U ω) u := by
  show s062H s142smRq ω u r ⊆ _
  rw [s142sm_H]
  unfold s062KK
  exact (product_subset_product subset_rfl (s062_sub_U ω _)).trans subset_union_left

lemma s142sm_dep_out (ω : Fin 4 → Finset (Fin n)) (u : Fin n) :
    DependsOn (s142smOut ω u) ↑(s062KK (s062U ω) u) :=
  psm_dep_avoid _ _ fun r _ => s142sm_pat_sub ω u r

/-- The three patterns use pairwise disjoint arrows. -/
lemma s142sm_pat_disj (hω : ω ∈ s062Cfg n (s142smS k c)) (u : Fin n) (r s : Fin 3)
    (hrs : r ≠ s) : Disjoint (s142smPat ω u r).K (s142smPat ω u s).K := by
  show Disjoint (s062H s142smRq ω u r) (s062H s142smRq ω u s)
  rw [s142sm_H, s142sm_H]
  refine disjoint_product.2 (Or.inr ((s062_mem_cfg.1 hω).2 _ _ ?_))
  intro h
  exact hrs (Fin.castSucc_injective _ h)

/-- **The outside event has probability exactly `e₀`.** -/
theorem s142sm_pr_out (hω : ω ∈ s062Cfg n (s142smS k c)) (u : Fin n) :
    pr (1 / 2) (s142smOut ω u) = s142smE0 k c := by
  obtain ⟨h0, h1, h2, -⟩ := s142sm_cfg hω
  unfold s142smOut
  rw [psm_pr_avoid_eq univ _ fun r _ s _ hrs => s142sm_pat_disj hω u r s hrs,
    Fin.prod_univ_three]
  simp only [psm_pr_cyl_half]
  have e : ∀ r : Fin 3, (s142smPat ω u r).K.card = (ω r.castSucc).card := fun r => by
    show (s062H s142smRq ω u r).card = _
    rw [s142sm_H, card_product, card_singleton, one_mul]
  rw [e, e, e]
  simp only [Fin.castSucc_zero, Fin.castSucc_one]
  rw [show (Fin.castSucc (2 : Fin 3) : Fin 4) = 2 from rfl, h0, h1, h2, s142smE0]

lemma s142sm_E0_pos {k c : ℕ} (hk : 1 ≤ k) (hc : 1 ≤ c) : 0 < s142smE0 k c := by
  have h : ∀ j : ℕ, 1 ≤ j → 0 < 1 - (1 / 2 : ℝ) ^ j := fun j hj => by
    have : (1 / 2 : ℝ) ^ j ≤ 1 / 2 := by
      calc (1 / 2 : ℝ) ^ j ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
        _ = 1 / 2 := by norm_num
    linarith
  unfold s142smE0
  have := h k hk; have := h c hc
  positivity

lemma s142sm_E0_le (k c : ℕ) : s142smE0 k c ≤ 1 := by
  have h : ∀ j : ℕ, 0 ≤ 1 - (1 / 2 : ℝ) ^ j ∧ 1 - (1 / 2 : ℝ) ^ j ≤ 1 := fun j => by
    have := pow_le_one₀ (n := j) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have := pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) j
    constructor <;> linarith
  unfold s142smE0
  obtain ⟨a0, a1⟩ := h k; obtain ⟨b0, b1⟩ := h c
  calc _ ≤ (1 : ℝ) * 1 * 1 := by gcongr
    _ = 1 := by norm_num

/-- **The per-point pair bound** (`out_pair`). -/
theorem s142sm_out_pair {ω ω' : Fin 4 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s142smS k c)) (hω' : ω' ∈ s062Cfg n (s142smS k c)) (u : Fin n) :
    pr (1 / 2) (fun x => s142smOut ω u x ∧ s142smOut ω' u x) ≤
      s142smE0 k c ^ 2 + ∑ rs : Fin 3 × Fin 3,
        (1 - 1 / 2 : ℝ) ^ (s062H s142smRq ω u rs.1 ∪ s062H s142smRq ω' u rs.2).card :=
  psm_out_pair_of_avoid univ (s142smPat ω u) univ (s142smPat ω' u) s142smRq ω ω' u id id
    (fun _ _ => subset_rfl) (fun _ _ => subset_rfl)
    (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (s142sm_pr_out hω u) (s142sm_pr_out hω' u)

end Out

/-! ## Validity -/

section Valid

variable {P : S142Par} {k c : ℕ} {ω : Fin 4 → Finset (Fin n)}

lemma s142sm_good_A (hω : ω ∈ s062Cfg n (s142smS k c)) {x : Fin n × Fin n → Bool}
    (hG : s142smGood P ω x) : ∀ i ∈ s142smA P ω, x i = s142smVal P ω i := by
  obtain ⟨-, -, -, ⟨v, hv⟩, -⟩ := s142sm_cfg hω
  have key := s142sm_key hω
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, -, -, -⟩ := hG v (by rw [hv]; simp)
  have hvv : v ∈ ω 3 := by rw [hv]; simp
  rintro ⟨a, b⟩ hi
  simp only [s142smA, mem_union, mem_product] at hi
  simp only [s142smVal]
  rcases hi with (((⟨ha, hb⟩ | hi) | ⟨ha, hb⟩) | hi) | hi
  · have h3 : b ∉ ω 3 := key 0 3 (by decide) b hb
    have h1 : b ∉ ω 1 := key 0 1 (by decide) b hb
    have h2 : b ∉ ω 2 := key 0 2 (by decide) b hb
    simp only [h3, h1, h2, ↓reduceIte]
    exact g1 a (by simpa [or_assoc] using ha) b hb
  · cases hys : P.ys
    · simp only [hys, Bool.false_eq_true, ↓reduceIte, mem_product] at hi
      obtain ⟨ha, hb⟩ := hi
      rw [hv, mem_singleton] at ha
      subst ha
      have h3 : b ∉ ω 3 := key 0 3 (by decide) b hb
      have h1 : b ∉ ω 1 := key 0 1 (by decide) b hb
      have h2 : b ∉ ω 2 := key 0 2 (by decide) b hb
      simp only [h3, h1, h2, ↓reduceIte]
      exact g2 hys b hb
    · simp [hys] at hi
  · rw [hv, mem_singleton] at hb
    subst hb
    simp only [hvv, ↓reduceIte]
    rcases ha with ((ha | ha) | ha) | ha
    · simp only [ha, ↓reduceIte]; exact g3 a ha
    · simp only [key 1 0 (by decide) a ha, ha, ↓reduceIte]; exact g4 a ha
    · simp only [key 2 0 (by decide) a ha, key 2 1 (by decide) a ha, ha, ↓reduceIte]
      exact g5 a ha
    · rw [hv, mem_singleton] at ha
      subst ha
      simp only [key 3 0 (by decide) _ hvv, key 3 1 (by decide) _ hvv,
        key 3 2 (by decide) _ hvv, ↓reduceIte]
      exact g8
  · cases hr : P.r₁
    · simp [hr] at hi
    · simp only [hr, ↓reduceIte, mem_product] at hi
      obtain ⟨ha, hb⟩ := hi
      rw [hv, mem_singleton] at ha
      subst ha
      simp only [key 1 3 (by decide) b hb, hb, ↓reduceIte]
      exact g6 hr b hb
  · cases hr : P.r₂
    · simp [hr] at hi
    · simp only [hr, ↓reduceIte, mem_product] at hi
      obtain ⟨ha, hb⟩ := hi
      rw [hv, mem_singleton] at ha
      subst ha
      simp only [key 2 3 (by decide) b hb, key 2 1 (by decide) b hb, hb, ↓reduceIte]
      exact g7 hr b hb

/-- What the outside event says. -/
lemma s142sm_out_spec {u : Fin n} {x : Fin n × Fin n → Bool} (hO : s142smOut ω u x) :
    ∀ r : Fin 3, ∃ w ∈ ω r.castSucc, x (u, w) = true := by
  intro r
  have h := hO r (mem_univ _)
  by_contra hno
  push Not at hno
  refine h fun i hi => ?_
  change i ∈ s062H s142smRq ω u r at hi
  rw [s142sm_H] at hi
  obtain ⟨a, b⟩ := i
  simp only [mem_product, mem_singleton] at hi
  obtain ⟨rfl, hb⟩ := hi
  show x (a, b) = false
  simpa using hno b hb

lemma s142sm_good_E (hω : ω ∈ s062Cfg n (s142smS k c)) {x : Fin n × Fin n → Bool}
    (hG : s142smGood P ω x) : ∀ u ∉ s062U ω, s142smOut ω u x := by
  obtain ⟨-, -, -, ⟨v, hv⟩, -⟩ := s142sm_cfg hω
  obtain ⟨-, -, -, -, -, -, -, -, g9, g10, g11⟩ := hG v (by rw [hv]; simp)
  intro u hu r _ hcyl
  have hu' : ∀ a, u ∉ ω a := fun a h => hu (s062_sub_U ω a h)
  have huv : u ≠ v := fun h => hu' 3 (by rw [hv, h]; simp)
  have hc : ∀ w ∈ ω r.castSucc, x (u, w) = false := fun w hw => by
    have := hcyl (u, w) (by
      change (u, w) ∈ s062H s142smRq ω u r
      rw [s142sm_H]; simp [hw])
    exact this
  have hno : ¬ ∃ w ∈ ω r.castSucc, x (u, w) = true := fun ⟨w, hw, h⟩ => by
    rw [hc w hw] at h; exact Bool.noConfusion h
  fin_cases r
  · exact hno (g9 u (by simp [hu' 0, hu' 1, hu' 2]) (Or.inl huv))
  · exact hno (g10 u (Or.inl huv))
  · exact hno (g11 u (Or.inl huv))

lemma s142sm_A_sub (P : S142Par) (ω : Fin 4 → Finset (Fin n)) :
    s142smA P ω ⊆ s062U ω ×ˢ s062U ω := by
  rw [s142sm_U]
  rintro ⟨a, b⟩ hi
  simp only [s142smA, mem_union, mem_product] at hi ⊢
  rcases hi with (((hi | hi) | hi) | hi) | hi
  · tauto
  · split_ifs at hi
    · simp at hi
    · simp only [mem_product] at hi; tauto
  · tauto
  · split_ifs at hi
    · simp only [mem_product] at hi; tauto
    · simp at hi
  · split_ifs at hi
    · simp only [mem_product] at hi; tauto
    · simp at hi

/-- **The data are valid.** -/
theorem s142sm_valid (P : S142Par) {k c : ℕ} (hk : 1 ≤ k) (hc : 1 ≤ c) :
    (s142smD n P k c).Valid where
  A_sub := s142sm_A_sub P
  good_A := fun ω hω => ⟨s142smVal P ω, fun _ hG => s142sm_good_A hω hG⟩
  good_E := fun _ hω _ hG => s142sm_good_E hω hG
  out_dep := fun _ _ _ _ => s142sm_dep_out _ _
  out_pair := fun _ hω _ hω' _ _ _ => s142sm_out_pair hω hω' _
  e0_pos := s142sm_E0_pos hk hc
  e0_le := s142sm_E0_le k c

/-- `|A ω| = α`. -/
theorem s142sm_card_A (hω : ω ∈ s062Cfg n (s142smS k c)) :
    (s142smA P ω).card = s142smα P k c := by
  obtain ⟨h0, h1, h2, ⟨v, hv⟩, d01, d02, d03, d12, d13, d23⟩ := s142sm_cfg hω
  have hU : (ω 0 ∪ ω 1 ∪ ω 2 ∪ ω 3).card = k + 2 * c + 1 := by
    rw [← s142sm_U]; exact s142sm_card_U hω
  have hT : (ω 0 ∪ ω 1 ∪ ω 2).card = k + 2 * c := by
    rw [card_union_of_disjoint (disjoint_union_left.2 ⟨d02, d12⟩), card_union_of_disjoint d01,
      h0, h1, h2]; ring
  have h3 : (ω 3).card = 1 := by rw [hv]; simp
  set X1 := (ω 0 ∪ ω 1 ∪ ω 2) ×ˢ ω 0
  set X2 : Finset (Fin n × Fin n) := if P.ys then ∅ else ω 3 ×ˢ ω 0
  set X3 := (ω 0 ∪ ω 1 ∪ ω 2 ∪ ω 3) ×ˢ ω 3
  set X4 : Finset (Fin n × Fin n) := if P.r₁ then ω 3 ×ˢ ω 1 else ∅
  set X5 : Finset (Fin n × Fin n) := if P.r₂ then ω 3 ×ˢ ω 2 else ∅
  have key := s142sm_key hω
  have p1 : Disjoint X1 X2 := by
    simp only [X1, X2]; split_ifs
    · exact disjoint_empty_right _
    · refine disjoint_product.2 (Or.inl ?_)
      exact disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨d03, d13⟩, d23⟩
  have p2 : Disjoint (X1 ∪ X2) X3 := by
    refine disjoint_union_left.2 ⟨disjoint_product.2 (Or.inr d03), ?_⟩
    simp only [X2]; split_ifs
    · exact disjoint_empty_left _
    · exact disjoint_product.2 (Or.inr d03)
  have p3 : Disjoint (X1 ∪ X2 ∪ X3) X4 := by
    simp only [X4]; split_ifs
    · refine disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨disjoint_product.2 (Or.inr d01), ?_⟩,
        disjoint_product.2 (Or.inr d13.symm)⟩
      simp only [X2]; split_ifs
      · exact disjoint_empty_left _
      · exact disjoint_product.2 (Or.inr d01)
    · exact disjoint_empty_right _
  have p4 : Disjoint (X1 ∪ X2 ∪ X3 ∪ X4) X5 := by
    simp only [X5]; split_ifs
    · refine disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨disjoint_union_left.2
        ⟨disjoint_product.2 (Or.inr d02), ?_⟩, disjoint_product.2 (Or.inr d23.symm)⟩, ?_⟩
      · simp only [X2]; split_ifs
        · exact disjoint_empty_left _
        · exact disjoint_product.2 (Or.inr d02)
      · simp only [X4]; split_ifs
        · exact disjoint_product.2 (Or.inr d12)
        · exact disjoint_empty_left _
    · exact disjoint_empty_right _
  have e : s142smA P ω = X1 ∪ X2 ∪ X3 ∪ X4 ∪ X5 := rfl
  rw [e, card_union_of_disjoint p4, card_union_of_disjoint p3, card_union_of_disjoint p2,
    card_union_of_disjoint p1]
  have c1 : X1.card = (k + 2 * c) * k := by simp only [X1]; rw [card_product, hT, h0]
  have c3 : X3.card = k + 2 * c + 1 := by simp only [X3]; rw [card_product, hU, h3, mul_one]
  have c2 : X2.card = if P.ys then 0 else k := by
    simp only [X2]; split_ifs <;> simp [card_product, h3, h0]
  have c4 : X4.card = if P.r₁ then c else 0 := by
    simp only [X4]; split_ifs <;> simp [card_product, h3, h1]
  have c5 : X5.card = if P.r₂ then c else 0 := by
    simp only [X5]; split_ifs <;> simp [card_product, h3, h2]
  rw [c1, c2, c3, c4, c5, s142smα]

end Valid

/-! ## The first moment -/

section First

variable {P : S142Par} {k c : ℕ} {ω : Fin 4 → Finset (Fin n)}

/-- The requirements of the points of the support: `(v, 0)` (into `S`) if `y → s`, `(u, 1)`
(into `C₁`) for `u ≠ v` and for `v` if `b₁` and not `r₁`, and `(u, 2)` likewise. -/
def s142smJ (P : S142Par) (ω : Fin 4 → Finset (Fin n)) : Finset (Fin n × Fin 4) :=
  (s062U ω ×ˢ ({0, 1, 2} : Finset (Fin 4))).filter fun j =>
    (j.2 = 0 → j.1 ∈ ω 3 ∧ P.ys = true) ∧
    (j.2 = 1 → j.1 ∉ ω 3 ∨ (P.b₁ = true ∧ P.r₁ = false)) ∧
    (j.2 = 2 → j.1 ∉ ω 3 ∨ (P.b₂ = true ∧ P.r₂ = false))

/-- The arrows of a requirement of a point of the support. -/
def s142smH (ω : Fin 4 → Finset (Fin n)) (j : Fin n × Fin 4) : Finset (Fin n × Fin n) :=
  {j.1} ×ˢ ω j.2

/-- The prescribed arrows as a pattern. -/
def s142smP0 (P : S142Par) (ω : Fin 4 → Finset (Fin n)) : Pat n :=
  ⟨s142smA P ω, s142smVal P ω⟩

lemma s142sm_H_disj (hω : ω ∈ s062Cfg n (s142smS k c)) :
    ∀ j ∈ s142smJ P ω, Disjoint (s142smH ω j) (s142smP0 P ω).K := by
  obtain ⟨-, -, -, ⟨v, hv⟩, -⟩ := s142sm_cfg hω
  have key := s142sm_key hω
  rintro ⟨u, r⟩ hj
  simp only [s142smJ, mem_filter, mem_product, mem_insert, mem_singleton] at hj
  obtain ⟨⟨-, hr⟩, c0, c1, c2⟩ := hj
  rw [Finset.disjoint_left]
  rintro ⟨a, b⟩ h1 h2
  simp only [s142smH, mem_product, mem_singleton] at h1
  obtain ⟨rfl, hb⟩ := h1
  simp only [s142smP0, s142smA, mem_union, mem_product] at h2
  rcases h2 with (((⟨ha, hb'⟩ | h2) | ⟨-, hb'⟩) | h2) | h2
  · rcases hr with rfl | rfl | rfl
    · obtain ⟨hu3, -⟩ := c0 rfl
      rcases ha with (ha | ha) | ha
      · exact key 0 3 (by decide) _ ha hu3
      · exact key 1 3 (by decide) _ ha hu3
      · exact key 2 3 (by decide) _ ha hu3
    · exact key 1 0 (by decide) b hb hb'
    · exact key 2 0 (by decide) b hb hb'
  · cases hys : P.ys
    · simp only [hys, Bool.false_eq_true, ↓reduceIte, mem_product] at h2
      obtain ⟨-, hb'⟩ := h2
      rcases hr with rfl | rfl | rfl
      · rw [(c0 rfl).2] at hys; exact Bool.noConfusion hys
      · exact key 1 0 (by decide) b hb hb'
      · exact key 2 0 (by decide) b hb hb'
    · simp [hys] at h2
  · rcases hr with rfl | rfl | rfl
    · exact key 0 3 (by decide) b hb hb'
    · exact key 1 3 (by decide) b hb hb'
    · exact key 2 3 (by decide) b hb hb'
  · cases hr1 : P.r₁
    · simp [hr1] at h2
    · simp only [hr1, ↓reduceIte, mem_product] at h2
      obtain ⟨ha, hb'⟩ := h2
      rcases hr with rfl | rfl | rfl
      · exact key 1 0 (by decide) b hb' hb
      · rcases c1 rfl with h | h
        · exact h ha
        · rw [h.2] at hr1; exact Bool.noConfusion hr1
      · exact key 2 1 (by decide) b hb hb'
  · cases hr2 : P.r₂
    · simp [hr2] at h2
    · simp only [hr2, ↓reduceIte, mem_product] at h2
      obtain ⟨ha, hb'⟩ := h2
      rcases hr with rfl | rfl | rfl
      · exact key 2 0 (by decide) b hb' hb
      · exact key 1 2 (by decide) b hb hb'
      · rcases c2 rfl with h | h
        · exact h ha
        · rw [h.2] at hr2; exact Bool.noConfusion hr2

/-- The inside event: prescribed arrows and the requirements of the points of the support. -/
def s142smIn (P : S142Par) (ω : Fin 4 → Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  (s142smP0 P ω).Cyl x ∧ ∀ j ∈ s142smJ P ω, ∃ i ∈ s142smH ω j, x i = true

lemma s142sm_dep_in (P : S142Par) (ω : Fin 4 → Finset (Fin n)) :
    DependsOn (s142smIn P ω) ↑(s062U ω ×ˢ s062U ω) := by
  have h1 : DependsOn (s142smP0 P ω).Cyl ↑(s062U ω ×ˢ s062U ω) :=
    (psm_dep_cyl _).mono (Finset.coe_subset.2 (s142sm_A_sub P ω))
  have h2 : DependsOn (fun x => ∀ j ∈ s142smJ P ω, ∃ i ∈ s142smH ω j, x i = true)
      ↑(s062U ω ×ˢ s062U ω) := by
    refine (DependsOn.forall_finset (s142smJ P ω) (fun j x => ∃ i ∈ s142smH ω j, x i = true)
      (fun j => ↑(s142smH ω j)) fun j _ => dep_someTrue _).mono ?_
    intro i hi
    simp only [Set.mem_iUnion, Finset.mem_coe] at hi
    obtain ⟨j, hj, hi⟩ := hi
    simp only [s142smJ, mem_filter, mem_product] at hj
    simp only [s142smH, mem_product, mem_singleton] at hi
    exact Finset.mem_coe.2 (mem_product.2 ⟨hi.1 ▸ hj.1.1, s062_sub_U ω _ hi.2⟩)
  exact (h1.and h2).mono (Set.union_subset subset_rfl subset_rfl)

/-- The inside event and the outside events give the good event. -/
lemma s142sm_good_of (hω : ω ∈ s062Cfg n (s142smS k c)) {x : Fin n × Fin n → Bool}
    (hI : s142smIn P ω x) (hO : ∀ u ∈ univ \ s062U ω, s142smOut ω u x) :
    s142smGood P ω x := by
  obtain ⟨-, -, -, ⟨v, hv⟩, -⟩ := s142sm_cfg hω
  intro v' hv'
  rw [hv, mem_singleton] at hv'
  rw [hv']
  obtain ⟨hP, hJ⟩ := hI
  have key := s142sm_key hω
  have hvv : v ∈ ω 3 := by rw [hv]; simp
  have hU : ∀ u, u ∈ s062U ω ↔ u ∈ ω 0 ∨ u ∈ ω 1 ∨ u ∈ ω 2 ∨ u = v := by
    intro u; rw [s142sm_U]; simp only [hv, mem_union, mem_singleton]; tauto
  have hA : ∀ i ∈ s142smA P ω, x i = s142smVal P ω i := hP
  have m1 : ∀ a b, a ∈ ω 0 ∪ ω 1 ∪ ω 2 → b ∈ ω 0 → (a, b) ∈ s142smA P ω := fun a b ha hb =>
    mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
      (mem_product.2 ⟨ha, hb⟩))))
  have m2 : P.ys = false → ∀ b, b ∈ ω 0 → (v, b) ∈ s142smA P ω := fun h b hb =>
    mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (by
      rw [h]; simp only [Bool.false_eq_true, ↓reduceIte]; exact mem_product.2 ⟨hvv, hb⟩))))
  have m3 : ∀ a, a ∈ ω 0 ∪ ω 1 ∪ ω 2 ∪ ω 3 → (a, v) ∈ s142smA P ω := fun a ha =>
    mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_product.2 ⟨ha, hvv⟩)))
  have m4 : P.r₁ = true → ∀ b, b ∈ ω 1 → (v, b) ∈ s142smA P ω := fun h b hb =>
    mem_union_left _ (mem_union_right _ (by rw [h]; exact mem_product.2 ⟨hvv, hb⟩))
  have m5 : P.r₂ = true → ∀ b, b ∈ ω 2 → (v, b) ∈ s142smA P ω := fun h b hb =>
    mem_union_right _ (by rw [h]; exact mem_product.2 ⟨hvv, hb⟩)
  have hval3 : ∀ a, s142smVal P ω (a, v) =
      (if a ∈ ω 0 then P.sy else if a ∈ ω 1 then P.a₁ else if a ∈ ω 2 then P.a₂ else P.ly) := by
    intro a; simp [s142smVal, hvv]
  have hval0 : ∀ a b, b ∈ ω 0 → s142smVal P ω (a, b) = false := by
    intro a b hb
    simp [s142smVal, key 0 3 (by decide) b hb, key 0 1 (by decide) b hb,
      key 0 2 (by decide) b hb]
  have hJ' : ∀ u r, u ∈ s062U ω → (r = 0 ∨ r = 1 ∨ r = 2) →
      (r = 0 → u ∈ ω 3 ∧ P.ys = true) → (r = 1 → u ∉ ω 3 ∨ (P.b₁ = true ∧ P.r₁ = false)) →
      (r = 2 → u ∉ ω 3 ∨ (P.b₂ = true ∧ P.r₂ = false)) → ∃ w ∈ ω r, x (u, w) = true := by
    intro u r hu hr c0 c1 c2
    obtain ⟨i, hi, hx⟩ := hJ (u, r) (by
      simp only [s142smJ, mem_filter, mem_product, mem_insert, mem_singleton]
      exact ⟨⟨hu, hr⟩, c0, c1, c2⟩)
    obtain ⟨a, b⟩ := i
    simp only [s142smH, mem_product, mem_singleton] at hi
    obtain ⟨rfl, hb⟩ := hi
    exact ⟨b, hb, hx⟩
  have hout : ∀ u, u ∉ s062U ω → ∀ r : Fin 3, ∃ w ∈ ω r.castSucc, x (u, w) = true :=
    fun u hu => s142sm_out_spec (hO u (mem_sdiff.2 ⟨mem_univ _, hu⟩))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu w hw
    rw [hA (u, w) (m1 u w hu hw), hval0 u w hw]
  · intro h w hw
    rw [hA (v, w) (m2 h w hw), hval0 v w hw]
  · intro u hu
    rw [hA (u, v) (m3 u (by simp [hu])), hval3]
    simp [hu]
  · intro u hu
    rw [hA (u, v) (m3 u (by simp [hu])), hval3]
    simp [hu, key 1 0 (by decide) u hu]
  · intro u hu
    rw [hA (u, v) (m3 u (by simp [hu])), hval3]
    simp [hu, key 2 0 (by decide) u hu, key 2 1 (by decide) u hu]
  · intro h u hu
    rw [hA (v, u) (m4 h u hu)]
    simp [s142smVal, hu, key 1 3 (by decide) u hu]
  · intro h u hu
    rw [hA (v, u) (m5 h u hu)]
    simp [s142smVal, hu, key 2 3 (by decide) u hu, key 2 1 (by decide) u hu]
  · rw [hA (v, v) (m3 v (by simp [hvv])), hval3]
    simp [key 3 0 (by decide) v hvv, key 3 1 (by decide) v hvv, key 3 2 (by decide) v hvv]
  · intro u hu hv'
    simp only [mem_union, not_or] at hu
    by_cases huU : u ∈ s062U ω
    · have huv : u = v := by
        rcases (hU u).1 huU with h | h | h | h
        · exact absurd h hu.1.1
        · exact absurd h hu.1.2
        · exact absurd h hu.2
        · exact h
      have hys : P.ys = true := hv'.resolve_left (not_not.2 huv)
      exact hJ' u 0 huU (Or.inl rfl) (fun _ => ⟨huv ▸ hvv, hys⟩) (fun h => absurd h (by decide))
        (fun h => absurd h (by decide))
    · exact hout u huU 0
  · intro u hu
    by_cases huU : u ∈ s062U ω
    · refine hJ' u 1 huU (Or.inr (Or.inl rfl)) (fun h => absurd h (by decide)) (fun _ => ?_)
        (fun h => absurd h (by decide))
      rcases hu with h | h
      · left; rw [hv, mem_singleton]; exact h
      · right; exact h
    · exact hout u huU 1
  · intro u hu
    by_cases huU : u ∈ s062U ω
    · refine hJ' u 2 huU (Or.inr (Or.inr rfl)) (fun h => absurd h (by decide))
        (fun h => absurd h (by decide)) (fun _ => ?_)
      rcases hu with h | h
      · left; rw [hv, mem_singleton]; exact h
      · right; exact h
    · exact hout u huU 2

/-- The sum of the failure probabilities of the requirements of the support. -/
lemma s142sm_sum_J (hω : ω ∈ s062Cfg n (s142smS k c)) :
    ∑ j ∈ s142smJ P ω, (1 / 2 : ℝ) ^ (s142smH ω j).card ≤
      (k + 2 * c + 1 : ℕ) * ((1 / 2 : ℝ) ^ k + (1 / 2 : ℝ) ^ c + (1 / 2 : ℝ) ^ c) := by
  obtain ⟨h0, h1, h2, -⟩ := s142sm_cfg hω
  calc ∑ j ∈ s142smJ P ω, (1 / 2 : ℝ) ^ (s142smH ω j).card
      ≤ ∑ j ∈ s062U ω ×ˢ ({0, 1, 2} : Finset (Fin 4)), (1 / 2 : ℝ) ^ (s142smH ω j).card :=
        Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ = ∑ u ∈ s062U ω, ((1 / 2 : ℝ) ^ k + (1 / 2 : ℝ) ^ c + (1 / 2 : ℝ) ^ c) := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        simp only [s142smH, card_product, card_singleton, one_mul, h0, h1, h2]
        ring
    _ = _ := by rw [Finset.sum_const, s142sm_card_U hω, nsmul_eq_mul]

lemma s142sm_E0_nonneg (k c : ℕ) : 0 ≤ s142smE0 k c := by
  unfold s142smE0
  have h : ∀ j : ℕ, 0 ≤ 1 - (1 / 2 : ℝ) ^ j := fun j => by
    have := pow_le_one₀ (n := j) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num); linarith
  have := h k; have := h c
  positivity

/-- **The first moment**: `Pr(H_ω) ≥ 2^{-α} ι e₀^{n - t}`. -/
theorem s142sm_pr_good_ge (hω : ω ∈ s062Cfg n (s142smS k c)) :
    (1 - 1 / 2 : ℝ) ^ s142smα P k c * s142smι k c *
        s142smE0 k c ^ (n - ∑ a, s142smS k c a) ≤ pr (1 / 2) (s142smGood P ω) := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hmono := pr_mono (p := (1 / 2 : ℝ)) hp hp1
    (fun x (h : s142smIn P ω x ∧ ∀ u ∈ univ \ s062U ω, s142smOut ω u x) =>
      s142sm_good_of hω h.1 h.2)
  rw [Modal.GenSM.gsm_pr_in_out (s142sm_dep_in P ω) (s142smOut ω)
    fun u _ => s142sm_dep_out ω u] at hmono
  rw [Finset.prod_congr rfl fun u _ => s142sm_pr_out hω u,
    Finset.prod_const, card_sdiff, inter_univ, card_univ, Fintype.card_fin,
    s142sm_card_U hω] at hmono
  rw [s142sm_sum_s]
  refine le_trans ?_ hmono
  have hin := psm_pr_in_ge (s142smP0 P ω) (s142smJ P ω) (s142smH ω) (s142sm_H_disj hω)
  have hK : (s142smP0 P ω).K.card = s142smα P k c := s142sm_card_A hω
  rw [hK] at hin
  have hsum := s142sm_sum_J (P := P) hω
  have he0 : 0 ≤ s142smE0 k c ^ (n - (k + 2 * c + 1)) := pow_nonneg (s142sm_E0_nonneg k c) _
  refine mul_le_mul_of_nonneg_right ?_ he0
  refine le_trans ?_ hin
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, s142smι]
  have : 0 ≤ (1 / 2 : ℝ) ^ s142smα P k c := by positivity
  nlinarith

end First

end Modal.Random
