import Maths.Random.S107SMDefs

/-!
# S139 with the pattern engine, part 1: the data with `ζ = [z → y]`, validity, the first moment

Theorem 139 (monograph Theorem A.40), at `p = 1/2`: the data of `Maths/Random/S107SMDefs.lean`
for any value `ζ` of the arrow `z → y` (Theorem 107 is `ζ = true`). As the book says, only the
*values* change: the arrows `Q → v` are prescribed with the value `ζ` (absent if `z ↛ y`), and
the failure pattern of the last part of (h7\*) for an outside point `u` is "`u → v` iff `ζ`,
`v ↛ u` (if `y ↛ z`), and no arrow from `S` to `u`". The **sets** of arrows are those of
Theorem 107: the prescribed arrows are `s107smA η` and the failure patterns use the arrow sets
of `s107smPat η` (`s139smPat`), so the outside event has the same probability
`e₀ = s107smE0 η k c e` (`s139sm_pr_out`), and everything that depends only on the sets
(`|A|`, `Λ`, the shadow requirements, the sizes) is reused from the 107 files.

* `s139smD`: the data; `s139sm_valid`; `s139sm_pr_good_ge`: `Pr(H⁺_ω) ≥ 2^{-α} ι e₀^{n-t}`.

Not reviewed by a person.
-/

namespace Modal.Random

open Finset Modal.S045 Modal.PatSM

variable {n : ℕ}

/-! ## The data -/

/-- The values of the prescribed arrows: `S → v` is `b₁`, `C → v` is `b₂`, the loop at `v` is
`ℓ`, `Q → v` is `ζ`; all other prescribed arrows are absent. -/
def s139smVal (b₁ b₂ ℓ ζ : Bool) (ω : Fin 4 → Finset (Fin n)) (i : Fin n × Fin n) : Bool :=
  if i.2 ∈ ω 3 then (if i.1 ∈ ω 0 then b₁ else if i.1 ∈ ω 1 then b₂ else if i.1 ∈ ω 3 then ℓ
    else ζ) else false

/-- The good event: `H⁺` (with (h7\*)) at the point of `ω 3`. -/
def s139smGood (b₁ b₂ ℓ ζ η : Bool) (ω : Fin 4 → Finset (Fin n)) (x : Fin n × Fin n → Bool) :
    Prop :=
  ∀ v ∈ ω 3, s107Good b₁ b₂ ℓ ζ η v (ω 0) (ω 1) (ω 2) x

/-- The failure patterns: the arrow sets of Theorem 107, with `u → v` prescribed as `ζ`. -/
def s139smPat (ζ η : Bool) (ω : Fin 4 → Finset (Fin n)) (u : Fin n) (r : Fin 4) : Pat n :=
  ⟨(s107smPat η ω u r).K, fun i => if r = 3 then (decide (i.1 = u) && ζ) else false⟩

/-- The outside event. -/
def s139smOut (ζ η : Bool) (ω : Fin 4 → Finset (Fin n)) (u : Fin n)
    (x : Fin n × Fin n → Bool) : Prop :=
  Avoid univ (s139smPat ζ η ω u) x

/-- The data. -/
noncomputable def s139smD (n : ℕ) (b₁ b₂ ℓ ζ η : Bool) (k c e : ℕ) : PatData n 4 4 where
  s := s107smS k c e
  rq := s107smRq
  A := s107smA η
  Good := s139smGood b₁ b₂ ℓ ζ η
  Out := s139smOut ζ η
  e0 := s107smE0 η k c e

/-! ## The outside event -/

section Out

variable {ζ η : Bool} {k c e : ℕ} {ω : Fin 4 → Finset (Fin n)}

lemma s139sm_K (ζ η : Bool) (ω : Fin 4 → Finset (Fin n)) (u : Fin n) (r : Fin 4) :
    (s139smPat ζ η ω u r).K = (s107smPat η ω u r).K := rfl

lemma s139sm_dep_out (ζ η : Bool) (ω : Fin 4 → Finset (Fin n)) (u : Fin n) :
    DependsOn (s139smOut ζ η ω u) ↑(s062KK (s062U ω) u) :=
  psm_dep_avoid _ _ fun r _ => by rw [s139sm_K]; exact s107sm_pat_sub η ω u r

/-- **The outside event has probability exactly `e₀`** (that of Theorem 107). -/
theorem s139sm_pr_out (ζ η : Bool) (hω : ω ∈ s062Cfg n (s107smS k c e)) {u : Fin n}
    (hu : u ∉ s062U ω) : pr (1 / 2) (s139smOut ζ η ω u) = s107smE0 η k c e := by
  rw [← s107sm_pr_out η hω hu]
  unfold s139smOut s107smOut
  rw [psm_pr_avoid_eq univ _ fun r _ s _ hrs => s107sm_pat_disj η hω hu r s hrs,
    psm_pr_avoid_eq univ (s139smPat ζ η ω u) fun r _ s _ hrs => by
      rw [s139sm_K, s139sm_K]; exact s107sm_pat_disj η hω hu r s hrs]
  simp only [psm_pr_cyl_half, s139sm_K]

/-- **The per-point pair bound** (`out_pair`). -/
theorem s139sm_out_pair (ζ η : Bool) {ω ω' : Fin 4 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s107smS k c e)) (hω' : ω' ∈ s062Cfg n (s107smS k c e)) {u : Fin n}
    (hu : u ∉ s062U ω) (hu' : u ∉ s062U ω') :
    pr (1 / 2) (fun x => s139smOut ζ η ω u x ∧ s139smOut ζ η ω' u x) ≤
      s107smE0 η k c e ^ 2 + ∑ rs : Fin 4 × Fin 4,
        (1 - 1 / 2 : ℝ) ^ (s062H s107smRq ω u rs.1 ∪ s062H s107smRq ω' u rs.2).card :=
  psm_out_pair_of_avoid univ (s139smPat ζ η ω u) univ (s139smPat ζ η ω' u) s107smRq ω ω' u id id
    (fun r _ => by rw [s139sm_K]; exact s107sm_H_sub η ω u r)
    (fun r _ => by rw [s139sm_K]; exact s107sm_H_sub η ω' u r)
    (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (s139sm_pr_out ζ η hω hu)
    (s139sm_pr_out ζ η hω' hu')

end Out

/-! ## Validity -/

section Valid

variable {b₁ b₂ ℓ ζ η : Bool} {k c e : ℕ} {ω : Fin 4 → Finset (Fin n)}

lemma s139sm_good_A (hω : ω ∈ s062Cfg n (s107smS k c e)) {x : Fin n × Fin n → Bool}
    (hG : s139smGood b₁ b₂ ℓ ζ η ω x) :
    ∀ i ∈ s107smA η ω, x i = s139smVal b₁ b₂ ℓ ζ ω i := by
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
  simp only [s139smVal, hv, mem_singleton]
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

lemma s139sm_good_E (hω : ω ∈ s062Cfg n (s107smS k c e)) {x : Fin n × Fin n → Bool}
    (hG : s139smGood b₁ b₂ ℓ ζ η ω x) : ∀ u ∉ s062U ω, s139smOut ζ η ω u x := by
  obtain ⟨-, -, -, ⟨v, hv⟩, -⟩ := s107sm_cfg hω
  obtain ⟨-, -, -, -, g5, g6, -, -, -, g10, g11⟩ := hG v (by rw [hv]; simp)
  intro u hu r _ hcyl
  have hu' : ∀ a, u ∉ ω a := fun a h => hu (s062_sub_U ω a h)
  have huv : u ≠ v := fun h => hu' 3 (by rw [hv, h]; simp)
  by_cases hr : r = 3
  · subst hr
    have hK : (s139smPat ζ η ω u 3).K =
        {u} ×ˢ ω 3 ∪ (if η then ∅ else ω 3 ×ˢ {u}) ∪ ω 0 ×ˢ {u} := rfl
    have hval : (s139smPat ζ η ω u 3).val = fun i => (decide (i.1 = u) && ζ) := rfl
    have hc : ∀ i ∈ {u} ×ˢ ω 3 ∪ (if η then ∅ else ω 3 ×ˢ {u}) ∪ ω 0 ×ˢ {u},
        x i = (decide (i.1 = u) && ζ) := by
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
  · have hK : (s139smPat ζ η ω u r).K = {u} ×ˢ ω r := by
      rw [s139sm_K]; simp [s107smPat, hr]
    have hval : (s139smPat ζ η ω u r).val = fun _ => false := by
      funext i; simp [s139smPat, hr]
    have hc : ∀ w ∈ ω r, x (u, w) = false := fun w hw => by
      have := hcyl (u, w) (by rw [hK]; simp [hw]); rw [hval] at this; exact this
    have hno : ¬ ∃ w ∈ ω r, x (u, w) = true := fun ⟨w, hw, h⟩ => by
      rw [hc w hw] at h; exact Bool.noConfusion h
    fin_cases r
    · exact hno (g5 u (by simp [hu' 0, hu' 1]))
    · exact hno (g6 u)
    · exact hno (g11 u (hu' 0) (Or.inl huv))
    · exact hr rfl

/-- **The data are valid.** -/
theorem s139sm_valid (b₁ b₂ ℓ ζ η : Bool) {k c e : ℕ} (hk : 1 ≤ k) (hc : 1 ≤ c) (he : 1 ≤ e) :
    (s139smD n b₁ b₂ ℓ ζ η k c e).Valid where
  A_sub := s107sm_A_sub η
  good_A := fun ω hω => ⟨s139smVal b₁ b₂ ℓ ζ ω, fun _ hG => s139sm_good_A hω hG⟩
  good_E := fun _ hω _ hG => s139sm_good_E hω hG
  out_dep := fun _ _ _ _ => s139sm_dep_out ζ η _ _
  out_pair := fun _ hω _ hω' _ hu hu' => s139sm_out_pair ζ η hω hω' hu hu'
  e0_pos := s107sm_E0_pos η hk hc he
  e0_le := s107sm_E0_le η k c e

end Valid

/-! ## The first moment -/

section First

variable {b₁ b₂ ℓ ζ η : Bool} {k c e : ℕ} {ω : Fin 4 → Finset (Fin n)}

/-- What the outside event says. -/
lemma s139sm_out_spec {u v : Fin n} (hu : u ∉ s062U ω) (hv : ω 3 = {v})
    {x : Fin n × Fin n → Bool} (hO : s139smOut ζ η ω u x) :
    (∀ r : Fin 4, r ≠ 3 → ∃ w ∈ ω r, x (u, w) = true) ∧
      (x (u, v) = ζ → (η = false → x (v, u) = false) → ∃ w ∈ ω 0, x (w, u) = true) := by
  have hu' : ∀ a, u ∉ ω a := fun a h => hu (s062_sub_U ω a h)
  have huv : u ≠ v := fun h => hu' 3 (by rw [hv, h]; simp)
  constructor
  · intro r hr
    have h := hO r (mem_univ _)
    by_contra hno
    push Not at hno
    refine h fun i hi => ?_
    have hK : (s139smPat ζ η ω u r).K = {u} ×ˢ ω r := by
      rw [s139sm_K]; simp [s107smPat, hr]
    have hval : (s139smPat ζ η ω u r).val = fun _ => false := by
      funext i; simp [s139smPat, hr]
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
    change x i = (decide (i.1 = u) && ζ)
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

/-- The prescribed arrows as a pattern. -/
def s139smP0 (b₁ b₂ ℓ ζ η : Bool) (ω : Fin 4 → Finset (Fin n)) : Pat n :=
  ⟨s107smA η ω, s139smVal b₁ b₂ ℓ ζ ω⟩

lemma s139sm_H_disj (hω : ω ∈ s062Cfg n (s107smS k c e)) :
    ∀ j ∈ s107smJ η ω, Disjoint (s107smH ω j) (s139smP0 b₁ b₂ ℓ ζ η ω).K :=
  s107sm_H_disj (b₁ := b₁) (b₂ := b₂) (ℓ := ℓ) hω

/-- The inside event: prescribed arrows and the requirements of the points of the support. -/
def s139smIn (b₁ b₂ ℓ ζ η : Bool) (ω : Fin 4 → Finset (Fin n)) (x : Fin n × Fin n → Bool) :
    Prop :=
  (s139smP0 b₁ b₂ ℓ ζ η ω).Cyl x ∧ ∀ j ∈ s107smJ η ω, ∃ i ∈ s107smH ω j, x i = true

lemma s139sm_dep_in (b₁ b₂ ℓ ζ η : Bool) (ω : Fin 4 → Finset (Fin n)) :
    DependsOn (s139smIn b₁ b₂ ℓ ζ η ω) ↑(s062U ω ×ˢ s062U ω) := by
  have h1 : DependsOn (s139smP0 b₁ b₂ ℓ ζ η ω).Cyl ↑(s062U ω ×ˢ s062U ω) :=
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
lemma s139sm_good_of (hω : ω ∈ s062Cfg n (s107smS k c e)) {x : Fin n × Fin n → Bool}
    (hI : s139smIn b₁ b₂ ℓ ζ η ω x) (hO : ∀ u ∈ univ \ s062U ω, s139smOut ζ η ω u x) :
    s139smGood b₁ b₂ ℓ ζ η ω x := by
  obtain ⟨-, -, -, ⟨v, hv⟩, d01, d02, d03, d12, d13, d23⟩ := s107sm_cfg hω
  intro v' hv'
  rw [hv, mem_singleton] at hv'
  rw [hv']
  obtain ⟨hP, hJ⟩ := hI
  have key : ∀ a b : Fin 4, a ≠ b → ∀ w, w ∈ ω a → w ∉ ω b := fun a b hab w h1 h2 =>
    Finset.disjoint_left.1 ((s062_mem_cfg.1 hω).2 a b hab) h1 h2
  have hvv : v ∈ ω 3 := by rw [hv]; simp
  have hU : ∀ u, u ∈ s062U ω ↔ u ∈ ω 0 ∨ u ∈ ω 1 ∨ u ∈ ω 2 ∨ u = v := by
    intro u; rw [s107sm_U]; simp only [hv, mem_union, mem_singleton]; tauto
  -- the prescribed arrows
  have hA : ∀ i ∈ s107smA η ω, x i = s139smVal b₁ b₂ ℓ ζ ω i := hP
  have m1 : ∀ a b, a ∈ ω 0 ∪ ω 1 → b ∈ ω 0 → (a, b) ∈ s107smA η ω := fun a b ha hb =>
    mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_product.2 ⟨ha, hb⟩)))
  have m2 : ∀ a b, a ∈ ω 0 → b ∈ ω 2 → (a, b) ∈ s107smA η ω := fun a b ha hb =>
    mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_product.2 ⟨ha, hb⟩)))
  have m3 : ∀ a, a ∈ ω 0 ∪ ω 1 ∪ ω 2 ∪ ω 3 → (a, v) ∈ s107smA η ω := fun a ha =>
    mem_union_left _ (mem_union_right _ (mem_product.2 ⟨ha, hvv⟩))
  have m4 : η = false → ∀ b, b ∈ ω 2 → (v, b) ∈ s107smA η ω := fun hη b hb =>
    mem_union_right _ (by rw [hη]; simp only [Bool.false_eq_true, ↓reduceIte]
                          exact mem_product.2 ⟨hvv, hb⟩)
  have hval3 : ∀ a, s139smVal b₁ b₂ ℓ ζ ω (a, v) =
      (if a ∈ ω 0 then b₁ else if a ∈ ω 1 then b₂ else if a ∈ ω 3 then ℓ else ζ) := by
    intro a; simp [s139smVal, hvv]
  have hvalf : ∀ a b, b ∉ ω 3 → s139smVal b₁ b₂ ℓ ζ ω (a, b) = false := by
    intro a b hb; simp [s139smVal, hb]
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
    · exact (s139sm_out_spec huU hv (hO u (mem_sdiff.2 ⟨mem_univ _, huU⟩))).1 0 (by decide)
  · -- (h6)
    intro u
    by_cases huU : u ∈ s062U ω
    · exact hJ' u 1 huU (Or.inr (Or.inl rfl)) (fun h => absurd h (by decide))
        (fun h => absurd h (by decide))
    · exact (s139sm_out_spec huU hv (hO u (mem_sdiff.2 ⟨mem_univ _, huU⟩))).1 1 (by decide)
  · -- (h7*) `Q → v` has the value `ζ`
    intro q hq
    rw [hA (q, v) (m3 q (by simp [hq])), hval3]
    simp [key 2 0 (by decide) q hq, key 2 1 (by decide) q hq, key 2 3 (by decide) q hq]
  · -- (h7*) `S ↛ Q`
    intro u hu q hq
    rw [hA (u, q) (m2 u q hu hq), hvalf u q (key 2 3 (by decide) q hq)]
  · -- (h7*) `v ↛ Q` if `y ↛ z`
    intro hη q hq
    rw [hA (v, q) (m4 hη q hq), hvalf v q (key 2 3 (by decide) q hq)]
  · -- (h7*) the pool
    intro u hu huv h1 h2
    have huU : u ∉ s062U ω := by
      rw [hU]; simp only [mem_union, not_or] at hu; tauto
    exact (s139sm_out_spec huU hv (hO u (mem_sdiff.2 ⟨mem_univ _, huU⟩))).2 h1 h2
  · -- (h8)
    intro u hu hη
    by_cases huU : u ∈ s062U ω
    · refine hJ' u 2 huU (Or.inr (Or.inr rfl)) (fun h => absurd h (by decide)) fun _ => ⟨hu, ?_⟩
      rcases hη with h | h
      · left; rw [hv, mem_singleton]; exact h
      · right; exact h
    · exact (s139sm_out_spec huU hv (hO u (mem_sdiff.2 ⟨mem_univ _, huU⟩))).1 2 (by decide)

/-- **The first moment**: `Pr(H⁺_ω) ≥ 2^{-α} ι e₀^{n - t}`, for every `ζ`. -/
theorem s139sm_pr_good_ge (hω : ω ∈ s062Cfg n (s107smS k c e)) :
    (1 - 1 / 2 : ℝ) ^ s107smα η k c e * s107smι k c e *
        s107smE0 η k c e ^ (n - ∑ a, s107smS k c e a) ≤
      pr (1 / 2) (s139smGood b₁ b₂ ℓ ζ η ω) := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hmono := pr_mono (p := (1 / 2 : ℝ)) hp hp1
    (fun x (h : s139smIn b₁ b₂ ℓ ζ η ω x ∧ ∀ u ∈ univ \ s062U ω, s139smOut ζ η ω u x) =>
      s139sm_good_of hω h.1 h.2)
  rw [Modal.GenSM.gsm_pr_in_out (s139sm_dep_in b₁ b₂ ℓ ζ η ω) (s139smOut ζ η ω)
    fun u _ => s139sm_dep_out ζ η ω u] at hmono
  rw [Finset.prod_congr rfl fun u hu => s139sm_pr_out ζ η hω (mem_sdiff.1 hu).2,
    Finset.prod_const, card_sdiff, inter_univ, card_univ, Fintype.card_fin,
    s107sm_card_U hω] at hmono
  rw [s107sm_sum_s]
  refine le_trans ?_ hmono
  have hin := psm_pr_in_ge (s139smP0 b₁ b₂ ℓ ζ η ω) (s107smJ η ω) (s107smH ω)
    (s139sm_H_disj (b₁ := b₁) (b₂ := b₂) (ℓ := ℓ) (ζ := ζ) hω)
  have hK : (s139smP0 b₁ b₂ ℓ ζ η ω).K.card = s107smα η k c e := s107sm_card_A hω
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
