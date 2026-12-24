import Maths.Random.PatSMFar
import Maths.Random.S107Part

/-!
# S107 with the pattern engine, part 1: the data, validity and the first moment

Theorem 107 (monograph Theorem A.37), at `p = 1/2`, as an instance of the pattern engine
(`Maths/Random/PatSM.lean`, `PatSMFar.lean`). An extended configuration `(v, S, C, Q)` is the
tuple `ω = ![S, C, Q, {v}]` (`s062Cfg n ![k, c, e, 1]`), and its good event is the event `H⁺_ω`
of `Maths/Random/S107Part.lean` (`s107Good` with `ζ = true`), read at the point of `ω 3`.

* the prescribed arrows `A ω = (S ∪ C) × S ∪ S × Q ∪ U × {v} ∪ ({v} × Q if y ↛ z)` with values
  `s107smVal` (the book's `F⁺_ω`);
* the **outside event** of a point `u ∉ U` (`s107smOut`): four failure patterns, "no arrow from
  `u` into `S`", "… into `C`", "… into `Q`" and the pattern of (h7) "`u → v`, `v ↛ u` (if
  `y ↛ z`) and no arrow from `S` to `u`"; its probability is exactly
  `e₀ = (1 - 2^{-k})(1 - 2^{-c})(1 - 2^{-e})(1 - d 2^{-k})` with `d = 1/2` (`y → z`) or `1/4`
  (`s107sm_pr_out`);
* the shadow requirements `S` (out), `C` (out), `Q` (out), `S` (in) (`s107smRq`);
* `s107sm_valid`: the data satisfy `PatData.Valid`;
* `s107sm_card_A`: `|A ω| = α = (k + c) k + k e + (k + c + e + 1) + [y ↛ z] e`;
* **`s107sm_pr_good_ge`** (the first moment): `Pr(H⁺_ω) ≥ 2^{-α} ι e₀^{n - t}` with
  `ι = 1 - t (2^{-k} + 2^{-c} + 2^{-e})`, `t = k + c + e + 1`: the prescribed arrows, the
  requirements of the points of the support by a union bound (`PatSM.psm_pr_in_ge`), and the
  outside points exactly.
-/

namespace Modal.Random

open Finset Modal.S045 Modal.PatSM

variable {n : ℕ}

/-! ## The data -/

/-- The sizes `(k, c, e, 1)`. -/
def s107smS (k c e : ℕ) : Fin 4 → ℕ := ![k, c, e, 1]

/-- The shadow requirements: into `S`, `C`, `Q`, and from `S`. -/
def s107smRq : Fin 4 → Fin 4 × Bool := ![(0, true), (1, true), (2, true), (0, false)]

/-- The prescribed arrows. -/
def s107smA (η : Bool) (ω : Fin 4 → Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (ω 0 ∪ ω 1) ×ˢ ω 0 ∪ ω 0 ×ˢ ω 2 ∪ (ω 0 ∪ ω 1 ∪ ω 2 ∪ ω 3) ×ˢ ω 3 ∪
    (if η then ∅ else ω 3 ×ˢ ω 2)

/-- Their values. -/
def s107smVal (b₁ b₂ ℓ : Bool) (ω : Fin 4 → Finset (Fin n)) (i : Fin n × Fin n) : Bool :=
  if i.2 ∈ ω 3 then (if i.1 ∈ ω 0 then b₁ else if i.1 ∈ ω 1 then b₂ else if i.1 ∈ ω 3 then ℓ
    else true) else false

/-- The good event: `H⁺` at the point of `ω 3`. -/
def s107smGood (b₁ b₂ ℓ η : Bool) (ω : Fin 4 → Finset (Fin n)) (x : Fin n × Fin n → Bool) :
    Prop :=
  ∀ v ∈ ω 3, s107Good b₁ b₂ ℓ true η v (ω 0) (ω 1) (ω 2) x

/-- The failure patterns of an outside point `u`: for `r ≠ 3` no arrow from `u` into `ω r`; for
`r = 3` the pattern of (h7). -/
def s107smPat (η : Bool) (ω : Fin 4 → Finset (Fin n)) (u : Fin n) (r : Fin 4) : Pat n :=
  if r = 3 then ⟨{u} ×ˢ ω 3 ∪ (if η then ∅ else ω 3 ×ˢ {u}) ∪ ω 0 ×ˢ {u}, fun i => decide (i.1 = u)⟩
  else ⟨{u} ×ˢ ω r, fun _ => false⟩

/-- The outside event. -/
def s107smOut (η : Bool) (ω : Fin 4 → Finset (Fin n)) (u : Fin n) (x : Fin n × Fin n → Bool) :
    Prop :=
  Avoid univ (s107smPat η ω u) x

/-- `δ = [y ↛ z]`. -/
def s107smδ (η : Bool) : ℕ := if η then 0 else 1

/-- `e₀ = (1 - 2^{-k})(1 - 2^{-c})(1 - 2^{-e})(1 - 2^{-(k + 1 + δ)})`. -/
noncomputable def s107smE0 (η : Bool) (k c e : ℕ) : ℝ :=
  (1 - (1 / 2 : ℝ) ^ k) * (1 - (1 / 2 : ℝ) ^ c) * (1 - (1 / 2 : ℝ) ^ e) *
    (1 - (1 / 2 : ℝ) ^ (k + 1 + s107smδ η))

/-- The data. -/
noncomputable def s107smD (n : ℕ) (b₁ b₂ ℓ η : Bool) (k c e : ℕ) : PatData n 4 4 where
  s := s107smS k c e
  rq := s107smRq
  A := s107smA η
  Good := s107smGood b₁ b₂ ℓ η
  Out := s107smOut η
  e0 := s107smE0 η k c e

/-- `α = (k + c) k + k e + (k + c + e + 1) + δ e`. -/
def s107smα (η : Bool) (k c e : ℕ) : ℕ := (k + c) * k + k * e + (k + c + e + 1) + s107smδ η * e

/-- `ι = 1 - t (2^{-k} + 2^{-c} + 2^{-e})`. -/
noncomputable def s107smι (k c e : ℕ) : ℝ :=
  1 - (k + c + e + 1 : ℕ) * ((1 / 2 : ℝ) ^ k + (1 / 2 : ℝ) ^ c + (1 / 2 : ℝ) ^ e)

/-! ## Configurations -/

section Cfg

variable {k c e : ℕ} {ω : Fin 4 → Finset (Fin n)}

lemma s107sm_U (ω : Fin 4 → Finset (Fin n)) : s062U ω = ω 0 ∪ ω 1 ∪ ω 2 ∪ ω 3 := by
  ext u; simp [s062_mem_U, Fin.exists_fin_succ]

lemma s107sm_sum_s (k c e : ℕ) : ∑ a, s107smS k c e a = k + c + e + 1 := by
  simp [s107smS, Fin.sum_univ_four]

/-- Unpacking a configuration. -/
lemma s107sm_cfg (hω : ω ∈ s062Cfg n (s107smS k c e)) :
    (ω 0).card = k ∧ (ω 1).card = c ∧ (ω 2).card = e ∧ (∃ v, ω 3 = {v}) ∧
      Disjoint (ω 0) (ω 1) ∧ Disjoint (ω 0) (ω 2) ∧ Disjoint (ω 0) (ω 3) ∧
      Disjoint (ω 1) (ω 2) ∧ Disjoint (ω 1) (ω 3) ∧ Disjoint (ω 2) (ω 3) := by
  obtain ⟨hc, hd⟩ := s062_mem_cfg.1 hω
  have h3 : (ω 3).card = 1 := by simpa [s107smS] using hc 3
  exact ⟨by simpa [s107smS] using hc 0, by simpa [s107smS] using hc 1,
    by simpa [s107smS] using hc 2, card_eq_one.1 h3, hd 0 1 (by decide), hd 0 2 (by decide),
    hd 0 3 (by decide), hd 1 2 (by decide), hd 1 3 (by decide), hd 2 3 (by decide)⟩

lemma s107sm_card_U (hω : ω ∈ s062Cfg n (s107smS k c e)) :
    (s062U ω).card = k + c + e + 1 := by
  rw [s062_card_U hω, s107sm_sum_s]

end Cfg

/-! ## The outside event -/

section Out

variable {k c e : ℕ} {ω : Fin 4 → Finset (Fin n)}

/-- Membership in the arrows of the patterns. -/
lemma s107sm_mem_pat {η : Bool} {ω : Fin 4 → Finset (Fin n)} {u : Fin n} {r : Fin 4}
    {i : Fin n × Fin n} (hi : i ∈ (s107smPat η ω u r).K) :
    (r ≠ 3 ∧ i.1 = u ∧ i.2 ∈ ω r) ∨
      (r = 3 ∧ ((i.1 = u ∧ i.2 ∈ ω 3) ∨ (i.2 = u ∧ (i.1 ∈ ω 3 ∨ i.1 ∈ ω 0)))) := by
  obtain ⟨a, b⟩ := i
  by_cases hr : r = 3
  · subst hr
    right
    refine ⟨rfl, ?_⟩
    cases η <;> simp [s107smPat] at hi ⊢ <;> tauto
  · left
    simp [s107smPat, hr] at hi
    exact ⟨hr, hi.2.symm, hi.1⟩

/-- The arrows of the patterns lie between `u` and the support. -/
lemma s107sm_pat_sub (η : Bool) (ω : Fin 4 → Finset (Fin n)) (u : Fin n) (r : Fin 4) :
    (s107smPat η ω u r).K ⊆ s062KK (s062U ω) u := by
  have hsub : ∀ a, ω a ⊆ s062U ω := s062_sub_U ω
  intro i hi
  obtain ⟨a, b⟩ := i
  unfold s062KK
  simp only [mem_union, mem_product, mem_singleton]
  rcases s107sm_mem_pat hi with ⟨-, h1, h2⟩ | ⟨-, (⟨h1, h2⟩ | ⟨h1, h2 | h2⟩)⟩
  · exact Or.inl ⟨h1, hsub _ h2⟩
  · exact Or.inl ⟨h1, hsub _ h2⟩
  · exact Or.inr ⟨hsub _ h2, h1⟩
  · exact Or.inr ⟨hsub _ h2, h1⟩

lemma s107sm_dep_out (η : Bool) (ω : Fin 4 → Finset (Fin n)) (u : Fin n) :
    DependsOn (s107smOut η ω u) ↑(s062KK (s062U ω) u) :=
  psm_dep_avoid _ _ fun r _ => s107sm_pat_sub η ω u r

/-- The four patterns use pairwise disjoint arrows (for `u` outside the support). -/
lemma s107sm_pat_disj (η : Bool) {k c e : ℕ} {ω : Fin 4 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s107smS k c e)) {u : Fin n}
    (hu : u ∉ s062U ω) (r s : Fin 4) (hrs : r ≠ s) :
    Disjoint (s107smPat η ω u r).K (s107smPat η ω u s).K := by
  have hu' : ∀ a, u ∉ ω a := fun a h => hu (s062_sub_U ω a h)
  have key : ∀ a b, a ≠ b → ∀ w, w ∈ ω a → w ∉ ω b := fun a b hab w h1 h2 =>
    Finset.disjoint_left.1 ((s062_mem_cfg.1 hω).2 a b hab) h1 h2
  rw [Finset.disjoint_left]
  intro i h1 h2
  rcases s107sm_mem_pat h1 with ⟨hr, h1a, h1b⟩ | ⟨hr, (⟨h1a, h1b⟩ | ⟨h1a, h1b⟩)⟩ <;>
  rcases s107sm_mem_pat h2 with ⟨hs, h2a, h2b⟩ | ⟨hs, (⟨h2a, h2b⟩ | ⟨h2a, h2b⟩)⟩
  · exact key r s hrs _ h1b h2b
  · exact key r 3 hr _ h1b h2b
  · exact hu' r (h2a ▸ h1b)
  · exact key 3 s (fun h => hs h.symm) _ h1b h2b
  · exact hrs (hr.trans hs.symm)
  · exact hrs (hr.trans hs.symm)
  · exact hu' s (h1a ▸ h2b)
  · exact hrs (hr.trans hs.symm)
  · exact hrs (hr.trans hs.symm)


/-- The size of the pattern of (h7): `1 + δ + k`. -/
lemma s107sm_card_K3 (η : Bool) {k c e : ℕ} {ω : Fin 4 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s107smS k c e)) {u : Fin n} (hu : u ∉ s062U ω) :
    (s107smPat η ω u 3).K.card = 1 + s107smδ η + k := by
  obtain ⟨h0, -, -, ⟨v, hv⟩, -, -, d03, -, -, -⟩ := s107sm_cfg hω
  have hu0 : u ∉ ω 0 := fun h => hu (s062_sub_U ω 0 h)
  have huv : u ≠ v := fun h => hu (s062_sub_U ω 3 (by rw [hv, h]; exact mem_singleton_self _))
  have hv0 : v ∉ ω 0 := fun h => Finset.disjoint_left.1 d03 h (by rw [hv]; simp)
  have hK : (s107smPat η ω u 3).K =
      {u} ×ˢ {v} ∪ (if η then ∅ else {v} ×ˢ {u}) ∪ ω 0 ×ˢ {u} := by
    rw [← hv]; rfl
  rw [hK]
  have hd1 : Disjoint ({u} ×ˢ {v} : Finset (Fin n × Fin n))
      (if η then ∅ else {v} ×ˢ {u}) := by
    split_ifs
    · exact disjoint_empty_right _
    · rw [Finset.disjoint_left]; rintro ⟨a, b⟩ h1 h2
      simp only [mem_product, mem_singleton] at h1 h2
      exact huv (h1.1.symm.trans h2.1)
  have hd2 : Disjoint (({u} ×ˢ {v} : Finset (Fin n × Fin n)) ∪ (if η then ∅ else {v} ×ˢ {u}))
      (ω 0 ×ˢ {u}) := by
    rw [Finset.disjoint_left]; rintro ⟨a, b⟩ h1 h2
    simp only [mem_product, mem_singleton] at h2
    rcases mem_union.1 h1 with h1 | h1
    · simp only [mem_product, mem_singleton] at h1
      exact huv (h2.2.symm.trans h1.2)
    · split_ifs at h1
      · simp at h1
      · simp only [mem_product, mem_singleton] at h1
        exact hv0 (h1.1 ▸ h2.1)
  rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1, card_product, card_product,
    card_singleton, card_singleton, h0]
  unfold s107smδ
  split_ifs <;> simp

/-- **The outside event has probability exactly `e₀`.** -/
theorem s107sm_pr_out (η : Bool) {k c e : ℕ} {ω : Fin 4 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s107smS k c e)) {u : Fin n} (hu : u ∉ s062U ω) :
    pr (1 / 2) (s107smOut η ω u) = s107smE0 η k c e := by
  obtain ⟨h0, h1, h2, -⟩ := s107sm_cfg hω
  unfold s107smOut
  rw [psm_pr_avoid_eq univ _ fun r _ s _ hrs => s107sm_pat_disj η hω hu r s hrs,
    Fin.prod_univ_four]
  simp only [psm_pr_cyl_half]
  rw [s107sm_card_K3 η hω hu]
  have e0 : (s107smPat η ω u 0).K.card = k := by
    simp [s107smPat, h0]
  have e1 : (s107smPat η ω u 1).K.card = c := by
    simp [s107smPat, h1]
  have e2 : (s107smPat η ω u 2).K.card = e := by
    simp [s107smPat, h2]
  rw [e0, e1, e2, s107smE0, show 1 + s107smδ η + k = k + 1 + s107smδ η by ring]

lemma s107sm_E0_pos (η : Bool) {k c e : ℕ} (hk : 1 ≤ k) (hc : 1 ≤ c) (he : 1 ≤ e) :
    0 < s107smE0 η k c e := by
  have h : ∀ j : ℕ, 1 ≤ j → 0 < 1 - (1 / 2 : ℝ) ^ j := fun j hj => by
    have : (1 / 2 : ℝ) ^ j ≤ 1 / 2 := by
      calc (1 / 2 : ℝ) ^ j ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
        _ = 1 / 2 := by norm_num
    linarith
  unfold s107smE0
  have := h k hk; have := h c hc; have := h e he; have := h (k + 1 + s107smδ η) (by omega)
  positivity

lemma s107sm_E0_le (η : Bool) (k c e : ℕ) : s107smE0 η k c e ≤ 1 := by
  have h : ∀ j : ℕ, 0 ≤ 1 - (1 / 2 : ℝ) ^ j ∧ 1 - (1 / 2 : ℝ) ^ j ≤ 1 := fun j => by
    have := pow_le_one₀ (n := j) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have := pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) j
    constructor <;> linarith
  unfold s107smE0
  obtain ⟨a0, a1⟩ := h k; obtain ⟨b0, b1⟩ := h c; obtain ⟨c0, c1⟩ := h e
  obtain ⟨d0, d1⟩ := h (k + 1 + s107smδ η)
  calc _ ≤ (1 : ℝ) * 1 * 1 * 1 := by gcongr
    _ = 1 := by norm_num

/-- The shadow arrows lie in the patterns. -/
lemma s107sm_H_sub (η : Bool) (ω : Fin 4 → Finset (Fin n)) (u : Fin n) (r : Fin 4) :
    s062H s107smRq ω u r ⊆ (s107smPat η ω u r).K := by
  fin_cases r
  · simp [s062H, s107smRq, s107smPat]
  · simp [s062H, s107smRq, s107smPat]
  · simp [s062H, s107smRq, s107smPat]
  · intro i hi
    change i ∈ ω 0 ×ˢ {u} at hi
    change i ∈ {u} ×ˢ ω 3 ∪ (if η then ∅ else ω 3 ×ˢ {u}) ∪ ω 0 ×ˢ {u}
    exact mem_union_right _ hi

/-- **The per-point pair bound** (`out_pair`). -/
theorem s107sm_out_pair (η : Bool) {k c e : ℕ} {ω ω' : Fin 4 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s107smS k c e)) (hω' : ω' ∈ s062Cfg n (s107smS k c e)) {u : Fin n}
    (hu : u ∉ s062U ω) (hu' : u ∉ s062U ω') :
    pr (1 / 2) (fun x => s107smOut η ω u x ∧ s107smOut η ω' u x) ≤
      s107smE0 η k c e ^ 2 + ∑ rs : Fin 4 × Fin 4,
        (1 - 1 / 2 : ℝ) ^ (s062H s107smRq ω u rs.1 ∪ s062H s107smRq ω' u rs.2).card :=
  psm_out_pair_of_avoid univ (s107smPat η ω u) univ (s107smPat η ω' u) s107smRq ω ω' u id id
    (fun r _ => s107sm_H_sub η ω u r) (fun r _ => s107sm_H_sub η ω' u r)
    (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (s107sm_pr_out η hω hu) (s107sm_pr_out η hω' hu')

end Out


/-! ## Validity -/

section Valid

variable {b₁ b₂ ℓ η : Bool} {k c e : ℕ} {ω : Fin 4 → Finset (Fin n)}

lemma s107sm_good_A (hω : ω ∈ s062Cfg n (s107smS k c e)) {x : Fin n × Fin n → Bool}
    (hG : s107smGood b₁ b₂ ℓ η ω x) : ∀ i ∈ s107smA η ω, x i = s107smVal b₁ b₂ ℓ ω i := by
  obtain ⟨-, -, -, ⟨v, hv⟩, d01, d02, d03, d12, d13, d23⟩ := s107sm_cfg hω
  obtain ⟨g1, g2, g3, g4, -, -, g7, g8, g9, -, -⟩ := hG v (by rw [hv]; simp)
  have n03 : ∀ w, w ∈ ω 0 → w ≠ v := fun w hw h =>
    Finset.disjoint_left.1 d03 hw (by rw [hv, h]; simp)
  have n13 : ∀ w, w ∈ ω 1 → w ≠ v := fun w hw h =>
    Finset.disjoint_left.1 d13 hw (by rw [hv, h]; simp)
  have n23 : ∀ w, w ∈ ω 2 → w ≠ v := fun w hw h =>
    Finset.disjoint_left.1 d23 hw (by rw [hv, h]; simp)
  have n01 : ∀ w, w ∈ ω 0 → w ∉ ω 1 := fun w hw => Finset.disjoint_left.1 d01 hw
  have n02 : ∀ w, w ∈ ω 0 → w ∉ ω 2 := fun w hw => Finset.disjoint_left.1 d02 hw
  have n12 : ∀ w, w ∈ ω 1 → w ∉ ω 2 := fun w hw => Finset.disjoint_left.1 d12 hw
  rintro ⟨a, b⟩ hi
  simp only [s107smA, hv, mem_union, mem_product, mem_singleton] at hi
  simp only [s107smVal, hv, mem_singleton]
  rcases hi with ((⟨ha, hb⟩ | ⟨ha, hb⟩) | ⟨ha, rfl⟩) | hi
  · simp only [n03 b hb, ↓reduceIte]; exact g1 a (mem_union.2 ha) b hb
  · simp only [n23 b hb, ↓reduceIte]; exact g8 a ha b hb
  · rcases ha with ((ha | ha) | ha) | rfl
    · simp only [ha, ↓reduceIte]; exact g2 a ha
    · have : a ∉ ω 0 := fun h => n01 a h ha
      simp only [this, ha, ↓reduceIte]; exact g3 a ha
    · have h0 : a ∉ ω 0 := fun h => n02 a h ha
      have h1 : a ∉ ω 1 := fun h => n12 a h ha
      simp only [h0, h1, n23 a ha, ↓reduceIte]; exact g7 a ha
    · have h0 : a ∉ ω 0 := fun h => n03 a h rfl
      have h1 : a ∉ ω 1 := fun h => n13 a h rfl
      simp only [h0, h1, ↓reduceIte]; exact g4
  · cases η
    · simp only [Bool.false_eq_true, ↓reduceIte, mem_product, mem_singleton] at hi
      obtain ⟨rfl, hb⟩ := hi
      simp only [n23 b hb, ↓reduceIte]; exact g9 rfl b hb
    · simp at hi

lemma s107sm_good_E (hω : ω ∈ s062Cfg n (s107smS k c e)) {x : Fin n × Fin n → Bool}
    (hG : s107smGood b₁ b₂ ℓ η ω x) : ∀ u ∉ s062U ω, s107smOut η ω u x := by
  obtain ⟨-, -, -, ⟨v, hv⟩, -⟩ := s107sm_cfg hω
  obtain ⟨-, -, -, -, g5, g6, -, -, -, g10, g11⟩ := hG v (by rw [hv]; simp)
  intro u hu r _ hcyl
  have hu' : ∀ a, u ∉ ω a := fun a h => hu (s062_sub_U ω a h)
  have huv : u ≠ v := fun h => hu' 3 (by rw [hv, h]; simp)
  by_cases hr : r = 3
  · subst hr
    have hK : (s107smPat η ω u 3).K =
        {u} ×ˢ ω 3 ∪ (if η then ∅ else ω 3 ×ˢ {u}) ∪ ω 0 ×ˢ {u} := rfl
    have hval : (s107smPat η ω u 3).val = fun i => decide (i.1 = u) := rfl
    have hc : ∀ i ∈ {u} ×ˢ ω 3 ∪ (if η then ∅ else ω 3 ×ˢ {u}) ∪ ω 0 ×ˢ {u},
        x i = decide (i.1 = u) := by
      intro i hi; have := hcyl i (hK ▸ hi); rw [hval] at this; exact this
    have huS : u ∉ ω 0 ∪ ω 1 ∪ ω 2 := by simp [hu' 0, hu' 1, hu' 2]
    obtain ⟨w, hw, hx⟩ := g10 u huS huv
      (by have := hc (u, v) (by simp [hv]); simpa using this)
      (fun hη => by
        have := hc (v, u) (by subst hη; simp [hv]); simpa [huv.symm] using this)
    have := hc (w, u) (mem_union_right _ (by simp [hw]))
    have hwu : w ≠ u := fun h => hu' 0 (h ▸ hw)
    simp [hwu] at this
    rw [this] at hx; exact Bool.noConfusion hx
  · have hK : (s107smPat η ω u r).K = {u} ×ˢ ω r := by simp [s107smPat, hr]
    have hval : (s107smPat η ω u r).val = fun _ => false := by simp [s107smPat, hr]
    have hc : ∀ w ∈ ω r, x (u, w) = false := fun w hw => by
      have := hcyl (u, w) (by rw [hK]; simp [hw]); rw [hval] at this; exact this
    have hno : ¬ ∃ w ∈ ω r, x (u, w) = true := fun ⟨w, hw, h⟩ => by
      rw [hc w hw] at h; exact Bool.noConfusion h
    fin_cases r
    · exact hno (g5 u (by simp [hu' 0, hu' 1]))
    · exact hno (g6 u)
    · exact hno (g11 u (hu' 0) (Or.inl huv))
    · exact hr rfl

lemma s107sm_A_sub (η : Bool) (ω : Fin 4 → Finset (Fin n)) :
    s107smA η ω ⊆ s062U ω ×ˢ s062U ω := by
  rw [s107sm_U]
  rintro ⟨a, b⟩ hi
  simp only [s107smA, mem_union, mem_product] at hi ⊢
  rcases hi with ((⟨ha, hb⟩ | ⟨ha, hb⟩) | ⟨ha, hb⟩) | hi
  · tauto
  · tauto
  · tauto
  · split_ifs at hi
    · simp at hi
    · simp only [mem_product] at hi; tauto

/-- **The data are valid.** -/
theorem s107sm_valid (b₁ b₂ ℓ η : Bool) {k c e : ℕ} (hk : 1 ≤ k) (hc : 1 ≤ c) (he : 1 ≤ e) :
    (s107smD n b₁ b₂ ℓ η k c e).Valid where
  A_sub := s107sm_A_sub η
  good_A := fun ω hω => ⟨s107smVal b₁ b₂ ℓ ω, fun _ hG => s107sm_good_A hω hG⟩
  good_E := fun _ hω _ hG => s107sm_good_E hω hG
  out_dep := fun _ _ _ _ => s107sm_dep_out η _ _
  out_pair := fun _ hω _ hω' _ hu hu' => s107sm_out_pair η hω hω' hu hu'
  e0_pos := s107sm_E0_pos η hk hc he
  e0_le := s107sm_E0_le η k c e

/-- `|A ω| = α`. -/
theorem s107sm_card_A (hω : ω ∈ s062Cfg n (s107smS k c e)) :
    (s107smA η ω).card = s107smα η k c e := by
  obtain ⟨h0, h1, h2, ⟨v, hv⟩, d01, d02, d03, d12, d13, d23⟩ := s107sm_cfg hω
  have hU : (ω 0 ∪ ω 1 ∪ ω 2 ∪ ω 3).card = k + c + e + 1 := by
    rw [← s107sm_U]; exact s107sm_card_U hω
  have p1 : Disjoint ((ω 0 ∪ ω 1) ×ˢ ω 0) (ω 0 ×ˢ ω 2) := disjoint_product.2 (Or.inr d02)
  have p2 : Disjoint ((ω 0 ∪ ω 1) ×ˢ ω 0 ∪ ω 0 ×ˢ ω 2) ((ω 0 ∪ ω 1 ∪ ω 2 ∪ ω 3) ×ˢ ω 3) :=
    disjoint_union_left.2 ⟨disjoint_product.2 (Or.inr d03), disjoint_product.2 (Or.inr d23)⟩
  have p3 : Disjoint ((ω 0 ∪ ω 1) ×ˢ ω 0 ∪ ω 0 ×ˢ ω 2 ∪ (ω 0 ∪ ω 1 ∪ ω 2 ∪ ω 3) ×ˢ ω 3)
      (if η then ∅ else ω 3 ×ˢ ω 2) := by
    split_ifs
    · exact disjoint_empty_right _
    · exact disjoint_union_left.2 ⟨disjoint_union_left.2
        ⟨disjoint_product.2 (Or.inr d02), disjoint_product.2 (Or.inl d03)⟩,
        disjoint_product.2 (Or.inr d23.symm)⟩
  have h3 : (ω 3).card = 1 := by rw [hv]; simp
  unfold s107smA s107smα s107smδ
  rw [card_union_of_disjoint p3, card_union_of_disjoint p2, card_union_of_disjoint p1,
    card_product, card_product, card_product, card_union_of_disjoint d01, hU, h0, h1, h2, h3]
  split_ifs <;> simp [card_product, h3, h2]

end Valid


/-! ## The first moment -/

section First

variable {b₁ b₂ ℓ η : Bool} {k c e : ℕ} {ω : Fin 4 → Finset (Fin n)}

/-- What the outside event says. -/
lemma s107sm_out_spec {u v : Fin n} (hu : u ∉ s062U ω) (hv : ω 3 = {v})
    {x : Fin n × Fin n → Bool} (hO : s107smOut η ω u x) :
    (∀ r : Fin 4, r ≠ 3 → ∃ w ∈ ω r, x (u, w) = true) ∧
      (x (u, v) = true → (η = false → x (v, u) = false) → ∃ w ∈ ω 0, x (w, u) = true) := by
  have hu' : ∀ a, u ∉ ω a := fun a h => hu (s062_sub_U ω a h)
  have huv : u ≠ v := fun h => hu' 3 (by rw [hv, h]; simp)
  constructor
  · intro r hr
    have h := hO r (mem_univ _)
    by_contra hno
    push Not at hno
    refine h fun i hi => ?_
    have hK : (s107smPat η ω u r).K = {u} ×ˢ ω r := by simp [s107smPat, hr]
    have hval : (s107smPat η ω u r).val = fun _ => false := by simp [s107smPat, hr]
    rw [hK] at hi; rw [hval]
    obtain ⟨a, b⟩ := i
    simp only [mem_product, mem_singleton] at hi
    obtain ⟨rfl, hb⟩ := hi
    simpa using hno b hb
  · intro h1 h2
    have h := hO 3 (mem_univ _)
    by_contra hno
    push Not at hno
    refine h fun i hi => ?_
    change i ∈ {u} ×ˢ ω 3 ∪ (if η then ∅ else ω 3 ×ˢ {u}) ∪ ω 0 ×ˢ {u} at hi
    change x i = decide (i.1 = u)
    obtain ⟨a, b⟩ := i
    rw [hv] at hi
    rcases mem_union.1 hi with hi | hi
    · rcases mem_union.1 hi with hi | hi
      · simp only [mem_product, mem_singleton] at hi
        obtain ⟨rfl, rfl⟩ := hi
        simpa using h1
      · cases η
        · simp only [Bool.false_eq_true, ↓reduceIte, mem_product, mem_singleton] at hi
          obtain ⟨rfl, rfl⟩ := hi
          simpa [huv.symm] using h2 rfl
        · simp at hi
    · simp only [mem_product, mem_singleton] at hi
      obtain ⟨ha, rfl⟩ := hi
      have hau : a ≠ b := fun h => hu' 0 (h ▸ ha)
      simpa [hau] using hno a ha


/-- The requirements of the points of the support: `(u, 0)` (into `S`) for `u ∉ S ∪ C`,
`(u, 1)` (into `C`) for all `u`, `(u, 2)` (into `Q`) for `u ∉ S` (and `u ≠ v` if `y ↛ z`). -/
def s107smJ (η : Bool) (ω : Fin 4 → Finset (Fin n)) : Finset (Fin n × Fin 4) :=
  (s062U ω ×ˢ ({0, 1, 2} : Finset (Fin 4))).filter fun j =>
    (j.2 = 0 → j.1 ∉ ω 0 ∧ j.1 ∉ ω 1) ∧ (j.2 = 2 → j.1 ∉ ω 0 ∧ (j.1 ∉ ω 3 ∨ η = true))

/-- The arrows of a requirement of a point of the support. -/
def s107smH (ω : Fin 4 → Finset (Fin n)) (j : Fin n × Fin 4) : Finset (Fin n × Fin n) :=
  {j.1} ×ˢ ω j.2

/-- The prescribed arrows as a pattern. -/
def s107smP0 (b₁ b₂ ℓ η : Bool) (ω : Fin 4 → Finset (Fin n)) : Pat n :=
  ⟨s107smA η ω, s107smVal b₁ b₂ ℓ ω⟩

lemma s107sm_H_disj (hω : ω ∈ s062Cfg n (s107smS k c e)) :
    ∀ j ∈ s107smJ η ω, Disjoint (s107smH ω j) (s107smP0 b₁ b₂ ℓ η ω).K := by
  obtain ⟨-, -, -, -, d01, d02, d03, d12, d13, d23⟩ := s107sm_cfg hω
  have key : ∀ a b : Fin 4, a ≠ b → ∀ w, w ∈ ω a → w ∉ ω b := fun a b hab w h1 h2 =>
    Finset.disjoint_left.1 ((s062_mem_cfg.1 hω).2 a b hab) h1 h2
  rintro ⟨u, r⟩ hj
  simp only [s107smJ, mem_filter, mem_product, mem_insert, mem_singleton] at hj
  obtain ⟨⟨-, hr⟩, c0, c2⟩ := hj
  rw [Finset.disjoint_left]
  rintro ⟨a, b⟩ h1 h2
  simp only [s107smH, mem_product, mem_singleton] at h1
  obtain ⟨rfl, hb⟩ := h1
  simp only [s107smP0, s107smA, mem_union, mem_product] at h2
  rcases h2 with ((⟨ha, hb'⟩ | ⟨ha, hb'⟩) | ⟨-, hb'⟩) | h2
  · rcases hr with rfl | rfl | rfl
    · exact (c0 rfl).1 (by simpa using ha.resolve_right (c0 rfl).2)
    · exact key 1 0 (by decide) b hb hb'
    · exact key 2 0 (by decide) b hb hb'
  · rcases hr with rfl | rfl | rfl
    · exact key 0 2 (by decide) b hb hb'
    · exact key 1 2 (by decide) b hb hb'
    · exact (c2 rfl).1 ha
  · rcases hr with rfl | rfl | rfl
    · exact key 0 3 (by decide) b hb hb'
    · exact key 1 3 (by decide) b hb hb'
    · exact key 2 3 (by decide) b hb hb'
  · cases η
    · simp only [Bool.false_eq_true, ↓reduceIte, mem_product] at h2
      obtain ⟨ha, hb'⟩ := h2
      rcases hr with rfl | rfl | rfl
      · exact key 0 2 (by decide) b hb hb'
      · exact key 1 2 (by decide) b hb hb'
      · rcases (c2 rfl).2 with h | h
        · exact h ha
        · exact Bool.noConfusion h
    · simp at h2

/-- The inside event: prescribed arrows and the requirements of the points of the support. -/
def s107smIn (b₁ b₂ ℓ η : Bool) (ω : Fin 4 → Finset (Fin n)) (x : Fin n × Fin n → Bool) :
    Prop :=
  (s107smP0 b₁ b₂ ℓ η ω).Cyl x ∧ ∀ j ∈ s107smJ η ω, ∃ i ∈ s107smH ω j, x i = true

lemma s107sm_dep_in (b₁ b₂ ℓ η : Bool) (ω : Fin 4 → Finset (Fin n)) :
    DependsOn (s107smIn b₁ b₂ ℓ η ω) ↑(s062U ω ×ˢ s062U ω) := by
  have h1 : DependsOn (s107smP0 b₁ b₂ ℓ η ω).Cyl ↑(s062U ω ×ˢ s062U ω) :=
    (psm_dep_cyl _).mono (Finset.coe_subset.2 (s107sm_A_sub η ω))
  have h2 : DependsOn (fun x => ∀ j ∈ s107smJ η ω, ∃ i ∈ s107smH ω j, x i = true)
      ↑(s062U ω ×ˢ s062U ω) := by
    refine (DependsOn.forall_finset (s107smJ η ω) (fun j x => ∃ i ∈ s107smH ω j, x i = true)
      (fun j => ↑(s107smH ω j)) fun j _ => dep_someTrue _).mono ?_
    intro i hi
    simp only [Set.mem_iUnion, Finset.mem_coe] at hi
    obtain ⟨j, hj, hi⟩ := hi
    simp only [s107smJ, mem_filter, mem_product] at hj
    simp only [s107smH, mem_product, mem_singleton] at hi
    exact Finset.mem_coe.2 (mem_product.2 ⟨hi.1 ▸ hj.1.1, s062_sub_U ω _ hi.2⟩)
  exact (h1.and h2).mono (Set.union_subset subset_rfl subset_rfl)

/-- The inside event and the outside events give the good event. -/
lemma s107sm_good_of (hω : ω ∈ s062Cfg n (s107smS k c e)) {x : Fin n × Fin n → Bool}
    (hI : s107smIn b₁ b₂ ℓ η ω x) (hO : ∀ u ∈ univ \ s062U ω, s107smOut η ω u x) :
    s107smGood b₁ b₂ ℓ η ω x := by
  obtain ⟨-, -, -, ⟨v, hv⟩, d01, d02, d03, d12, d13, d23⟩ := s107sm_cfg hω
  intro v' hv'
  rw [hv, mem_singleton] at hv'
  rw [hv']
  obtain ⟨hP, hJ⟩ := hI
  have key : ∀ a b : Fin 4, a ≠ b → ∀ w, w ∈ ω a → w ∉ ω b := fun a b hab w h1 h2 =>
    Finset.disjoint_left.1 ((s062_mem_cfg.1 hω).2 a b hab) h1 h2
  have hvv : v ∈ ω 3 := by rw [hv]; simp
  have n3 : ∀ a : Fin 4, a ≠ 3 → ∀ w ∈ ω a, w ≠ v := fun a ha w hw h =>
    key a 3 ha w hw (h ▸ hvv)
  have hU : ∀ u, u ∈ s062U ω ↔ u ∈ ω 0 ∨ u ∈ ω 1 ∨ u ∈ ω 2 ∨ u = v := by
    intro u; rw [s107sm_U]; simp only [hv, mem_union, mem_singleton]; tauto
  -- the prescribed arrows
  have hA : ∀ i ∈ s107smA η ω, x i = s107smVal b₁ b₂ ℓ ω i := hP
  have m1 : ∀ a b, a ∈ ω 0 ∪ ω 1 → b ∈ ω 0 → (a, b) ∈ s107smA η ω := fun a b ha hb =>
    mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_product.2 ⟨ha, hb⟩)))
  have m2 : ∀ a b, a ∈ ω 0 → b ∈ ω 2 → (a, b) ∈ s107smA η ω := fun a b ha hb =>
    mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_product.2 ⟨ha, hb⟩)))
  have m3 : ∀ a, a ∈ ω 0 ∪ ω 1 ∪ ω 2 ∪ ω 3 → (a, v) ∈ s107smA η ω := fun a ha =>
    mem_union_left _ (mem_union_right _ (mem_product.2 ⟨ha, hvv⟩))
  have m4 : η = false → ∀ b, b ∈ ω 2 → (v, b) ∈ s107smA η ω := fun hη b hb =>
    mem_union_right _ (by rw [hη]; simp only [Bool.false_eq_true, ↓reduceIte]
                          exact mem_product.2 ⟨hvv, hb⟩)
  have hval3 : ∀ a, s107smVal b₁ b₂ ℓ ω (a, v) =
      (if a ∈ ω 0 then b₁ else if a ∈ ω 1 then b₂ else if a ∈ ω 3 then ℓ else true) := by
    intro a; simp [s107smVal, hvv]
  have hvalf : ∀ a b, b ∉ ω 3 → s107smVal b₁ b₂ ℓ ω (a, b) = false := by
    intro a b hb; simp [s107smVal, hb]
  have hJ' : ∀ u r, u ∈ s062U ω → (r = 0 ∨ r = 1 ∨ r = 2) →
      (r = 0 → u ∉ ω 0 ∧ u ∉ ω 1) → (r = 2 → u ∉ ω 0 ∧ (u ∉ ω 3 ∨ η = true)) →
      ∃ w ∈ ω r, x (u, w) = true := by
    intro u r hu hr c0 c2
    obtain ⟨i, hi, hx⟩ := hJ (u, r) (by
      simp only [s107smJ, mem_filter, mem_product, mem_insert, mem_singleton]
      exact ⟨⟨hu, hr⟩, c0, c2⟩)
    obtain ⟨a, b⟩ := i
    simp only [s107smH, mem_product, mem_singleton] at hi
    obtain ⟨rfl, hb⟩ := hi
    exact ⟨b, hb, hx⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (h1)
    intro u hu w hw
    rw [hA (u, w) (m1 u w hu hw), hvalf u w (key 0 3 (by decide) w hw)]
  · -- (h2)
    intro u hu
    rw [hA (u, v) (m3 u (by simp [hu])), hval3]
    simp [hu]
  · -- (h3)
    intro u hu
    rw [hA (u, v) (m3 u (by simp [hu])), hval3]
    simp [hu, key 1 0 (by decide) u hu]
  · -- (h4)
    rw [hA (v, v) (m3 v (by simp [hvv])), hval3]
    simp [key 3 0 (by decide) v hvv, key 3 1 (by decide) v hvv, hvv]
  · -- (h5)
    intro u hu
    simp only [mem_union, not_or] at hu
    by_cases huU : u ∈ s062U ω
    · exact hJ' u 0 huU (Or.inl rfl) (fun _ => hu) (fun h => absurd h (by decide))
    · exact (s107sm_out_spec huU hv (hO u (mem_sdiff.2 ⟨mem_univ _, huU⟩))).1 0 (by decide)
  · -- (h6)
    intro u
    by_cases huU : u ∈ s062U ω
    · exact hJ' u 1 huU (Or.inr (Or.inl rfl)) (fun h => absurd h (by decide))
        (fun h => absurd h (by decide))
    · exact (s107sm_out_spec huU hv (hO u (mem_sdiff.2 ⟨mem_univ _, huU⟩))).1 1 (by decide)
  · -- (h7) `Q → v`
    intro q hq
    rw [hA (q, v) (m3 q (by simp [hq])), hval3]
    simp [key 2 0 (by decide) q hq, key 2 1 (by decide) q hq, key 2 3 (by decide) q hq]
  · -- (h7) `S ↛ Q`
    intro u hu q hq
    rw [hA (u, q) (m2 u q hu hq), hvalf u q (key 2 3 (by decide) q hq)]
  · -- (h7) `v ↛ Q` if `y ↛ z`
    intro hη q hq
    rw [hA (v, q) (m4 hη q hq), hvalf v q (key 2 3 (by decide) q hq)]
  · -- (h7) the pool
    intro u hu huv h1 h2
    have huU : u ∉ s062U ω := by
      rw [hU]; simp only [mem_union, not_or] at hu; tauto
    exact (s107sm_out_spec huU hv (hO u (mem_sdiff.2 ⟨mem_univ _, huU⟩))).2 h1 h2
  · -- (h8)
    intro u hu hη
    by_cases huU : u ∈ s062U ω
    · refine hJ' u 2 huU (Or.inr (Or.inr rfl)) (fun h => absurd h (by decide)) fun _ => ⟨hu, ?_⟩
      rcases hη with h | h
      · left; rw [hv, mem_singleton]; exact h
      · right; exact h
    · exact (s107sm_out_spec huU hv (hO u (mem_sdiff.2 ⟨mem_univ _, huU⟩))).1 2 (by decide)

/-- The sum of the failure probabilities of the requirements of the support. -/
lemma s107sm_sum_J (hω : ω ∈ s062Cfg n (s107smS k c e)) :
    ∑ j ∈ s107smJ η ω, (1 / 2 : ℝ) ^ (s107smH ω j).card ≤
      (k + c + e + 1 : ℕ) * ((1 / 2 : ℝ) ^ k + (1 / 2 : ℝ) ^ c + (1 / 2 : ℝ) ^ e) := by
  obtain ⟨h0, h1, h2, -⟩ := s107sm_cfg hω
  calc ∑ j ∈ s107smJ η ω, (1 / 2 : ℝ) ^ (s107smH ω j).card
      ≤ ∑ j ∈ s062U ω ×ˢ ({0, 1, 2} : Finset (Fin 4)), (1 / 2 : ℝ) ^ (s107smH ω j).card :=
        Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ = ∑ u ∈ s062U ω, ((1 / 2 : ℝ) ^ k + (1 / 2 : ℝ) ^ c + (1 / 2 : ℝ) ^ e) := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        simp only [s107smH, card_product, card_singleton, one_mul, h0, h1, h2]
        ring
    _ = _ := by rw [Finset.sum_const, s107sm_card_U hω, nsmul_eq_mul]

/-- **The first moment**: `Pr(H⁺_ω) ≥ 2^{-α} ι e₀^{n - t}`. -/
theorem s107sm_pr_good_ge (hω : ω ∈ s062Cfg n (s107smS k c e)) :
    (1 - 1 / 2 : ℝ) ^ s107smα η k c e * s107smι k c e *
        s107smE0 η k c e ^ (n - ∑ a, s107smS k c e a) ≤ pr (1 / 2) (s107smGood b₁ b₂ ℓ η ω) := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hmono := pr_mono (p := (1 / 2 : ℝ)) hp hp1
    (fun x (h : s107smIn b₁ b₂ ℓ η ω x ∧ ∀ u ∈ univ \ s062U ω, s107smOut η ω u x) =>
      s107sm_good_of hω h.1 h.2)
  rw [Modal.GenSM.gsm_pr_in_out (s107sm_dep_in b₁ b₂ ℓ η ω) (s107smOut η ω)
    fun u _ => s107sm_dep_out η ω u] at hmono
  rw [Finset.prod_congr rfl fun u hu => s107sm_pr_out η hω (mem_sdiff.1 hu).2,
    Finset.prod_const, card_sdiff, inter_univ, card_univ, Fintype.card_fin,
    s107sm_card_U hω] at hmono
  rw [s107sm_sum_s]
  refine le_trans ?_ hmono
  have hin := psm_pr_in_ge (s107smP0 b₁ b₂ ℓ η ω) (s107smJ η ω) (s107smH ω)
    (s107sm_H_disj (b₁ := b₁) (b₂ := b₂) (ℓ := ℓ) hω)
  have hK : (s107smP0 b₁ b₂ ℓ η ω).K.card = s107smα η k c e := s107sm_card_A hω
  rw [hK] at hin
  have hsum := s107sm_sum_J (η := η) hω
  have he0 : 0 ≤ s107smE0 η k c e ^ (n - (k + c + e + 1)) := by
    have : 0 ≤ s107smE0 η k c e := by
      unfold s107smE0
      have h : ∀ j : ℕ, 0 ≤ 1 - (1 / 2 : ℝ) ^ j := fun j => by
        have := pow_le_one₀ (n := j) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num); linarith
      have := h k; have := h c; have := h e; have := h (k + 1 + s107smδ η)
      positivity
    positivity
  refine mul_le_mul_of_nonneg_right ?_ he0
  refine le_trans ?_ hin
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, s107smι]
  have : 0 ≤ (1 / 2 : ℝ) ^ s107smα η k c e := by positivity
  nlinarith

end First

end Modal.Random
