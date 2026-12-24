import Maths.Random.S142SMLam

/-!
# S142 with the pattern engine, part 3: multiplicity, dependence, domination

Theorem 142 (monograph Theorem A.46), at `p = 1/2`. The tools for the close pairs
(`S142SMClose`).

* **The class is determined by the seed and the anchor**: `C₁ ∪ C₂ = Z(S) \ (S ∪ {v})`
  (`s142sm_class`). **The split is determined** when `P.uniq` (the book's "each pair (anchor,
  seed) carries at most one configuration", case (D)): `C₁` is the set of points of the class
  that send an arrow to `v` iff `a₁` (if `a₁ ≠ a₂`), or that receive one from `v` iff `b₁`
  (if `a₁ = a₂`, then both `rᵢ` hold and `b₁ ≠ b₂`) (`s142sm_split`). Otherwise (the twin case
  (T)) the split is free: at most `C(2c, c)` good configurations have a given seed and anchor
  (`s142sm_mult`). The book fixes the split by a rule in case (T) (the lower half by the
  numbering); here every split is counted and the factor `C(2c, c) ≤ 4^c` is paid in the close
  pairs instead, which is the same cost (`4^{-c}`) as the book's.
* `s142sm_dep_heads`: **the good event depends only on the arrows that end in the support**.
* `s142sm_pr_anchor`: for a seed `S'` and a point `v' ∉ U ∪ S'`, the `k` arrows `S' → v'`
  prescribed by a second configuration are independent of `H_ω ∧ S'` independent: a factor
  `2^{-k}` (the book's range III, `ι = 0`, uses the same arrows).
* `s142sm_pr_dom`, `s142sm_pr_ind`: **another seed** (the book's range II): `Pr(H_ω ∧ S'
  independent) ≤ Pr(H_ω) ∏_{u ∈ S' \ S} ψ(u) / ι` with `ψ(v) = 1`, `ψ(u) = 2^{-|S ∩ S'|}` for
  the other points of the support and `ψ(u) = 2^{-(2|S ∩ S'| + |S' \ S|)}/e₀` outside (as in
  Theorem 107, `s107sm_pr_ind`; the anchor `v` pays nothing, which is the book's `ζ = 1`).

Not reviewed by a person.
-/

namespace Modal.Random

open Finset Modal.S045 Modal.PatSM

variable {n : ℕ} {P : S142Par} {k c : ℕ}

/-! ## The class and the split -/

section Uniq

/-- The class of a seed `S` and an anchor `v`: the points outside `S ∪ {v}` without an arrow into
`S`. -/
def s142Cls (S : Finset (Fin n)) (v : Fin n) (x : Fin n × Fin n → Bool) : Finset (Fin n) :=
  univ.filter fun u => u ∉ S ∧ u ≠ v ∧ ∀ w ∈ S, x (u, w) = false

/-- **The class is determined by the seed and the anchor.** -/
lemma s142sm_class {ω : Fin 4 → Finset (Fin n)} (hω : ω ∈ s062Cfg n (s142smS k c)) {v : Fin n}
    (hv : ω 3 = {v}) {x : Fin n × Fin n → Bool} (hG : s142smGood P ω x) :
    ω 1 ∪ ω 2 = s142Cls (ω 0) v x := by
  have key := s142sm_key hω
  have hvv : v ∈ ω 3 := by rw [hv]; simp
  obtain ⟨g1, -, -, -, -, -, -, -, g9, -⟩ := hG v hvv
  ext u
  simp only [s142Cls, mem_union, mem_filter, mem_univ, true_and]
  constructor
  · rintro (hu | hu)
    · exact ⟨key 1 0 (by decide) u hu, fun h => key 1 3 (by decide) u hu (h ▸ hvv),
        fun w hw => g1 u (by simp [hu]) w hw⟩
    · exact ⟨key 2 0 (by decide) u hu, fun h => key 2 3 (by decide) u hu (h ▸ hvv),
        fun w hw => g1 u (by simp [hu]) w hw⟩
  · rintro ⟨hu0, huv, hu⟩
    by_contra hno
    push Not at hno
    obtain ⟨w, hw, hx⟩ := g9 u (by simp [hu0, hno.1, hno.2]) (Or.inl huv)
    rw [hu w hw] at hx
    exact Bool.false_ne_true hx

lemma s142_uniq_eq {P : S142Par} (hu : P.uniq = true) (h : P.a₁ = P.a₂) :
    P.r₁ = true ∧ P.r₂ = true ∧ P.b₁ ≠ P.b₂ := by
  rcases P with ⟨sy, ly, ys, a₁, b₁, a₂, b₂, r₁, r₂⟩
  simp only [S142Par.uniq] at hu h ⊢
  subst h
  cases a₁ <;> cases r₁ <;> cases r₂ <;> cases b₁ <;> cases b₂ <;> simp_all

/-- The split of a class by the anchor. -/
def s142Spl (P : S142Par) (K : Finset (Fin n)) (v : Fin n) (x : Fin n × Fin n → Bool) :
    Finset (Fin n) :=
  K.filter fun u => if P.a₁ = P.a₂ then x (v, u) = P.b₁ else x (u, v) = P.a₁

/-- **The split is determined** when `P.uniq`. -/
lemma s142sm_split {ω : Fin 4 → Finset (Fin n)} (hω : ω ∈ s062Cfg n (s142smS k c)) {v : Fin n}
    (hv : ω 3 = {v}) {x : Fin n × Fin n → Bool} (hG : s142smGood P ω x) (hu : P.uniq = true) :
    ω 1 = s142Spl P (ω 1 ∪ ω 2) v x := by
  have key := s142sm_key hω
  have hvv : v ∈ ω 3 := by rw [hv]; simp
  obtain ⟨-, -, -, g4, g5, g6, g7, -⟩ := hG v hvv
  ext u
  simp only [s142Spl, mem_filter, mem_union]
  constructor
  · intro h1
    refine ⟨Or.inl h1, ?_⟩
    split_ifs with ha
    · exact g6 (s142_uniq_eq hu ha).1 u h1
    · exact g4 u h1
  · rintro ⟨h1 | h2, hc⟩
    · exact h1
    · exfalso
      split_ifs at hc with ha
      · obtain ⟨-, hr₂, hb⟩ := s142_uniq_eq hu ha
        rw [g7 hr₂ u h2] at hc
        exact hb hc.symm
      · rw [g5 u h2] at hc
        exact ha hc.symm

/-- `ω 2` is the class minus `ω 1`. -/
lemma s142sm_two {ω : Fin 4 → Finset (Fin n)} (hω : ω ∈ s062Cfg n (s142smS k c)) :
    ω 2 = (ω 1 ∪ ω 2) \ ω 1 := by
  obtain ⟨-, -, -, -, -, -, -, d12, -⟩ := s142sm_cfg hω
  exact (union_sdiff_cancel_left d12).symm

/-- Two configurations with the same seed, anchor and first part are equal, if both are good. -/
lemma s142sm_eq_of {ω₁ ω₂ : Fin 4 → Finset (Fin n)} (h₁ : ω₁ ∈ s062Cfg n (s142smS k c))
    (h₂ : ω₂ ∈ s062Cfg n (s142smS k c)) {x : Fin n × Fin n → Bool}
    (hG₁ : s142smGood P ω₁ x) (hG₂ : s142smGood P ω₂ x) (e0 : ω₁ 0 = ω₂ 0)
    (e1 : ω₁ 1 = ω₂ 1) (e3 : ω₁ 3 = ω₂ 3) : ω₁ = ω₂ := by
  obtain ⟨-, -, -, ⟨v, hv⟩, -⟩ := s142sm_cfg h₁
  have hv2 : ω₂ 3 = {v} := e3 ▸ hv
  have hK : ω₁ 1 ∪ ω₁ 2 = ω₂ 1 ∪ ω₂ 2 := by
    rw [s142sm_class h₁ hv hG₁, s142sm_class h₂ hv2 hG₂, e0]
  funext a
  fin_cases a
  · exact e0
  · exact e1
  · show ω₁ 2 = ω₂ 2
    rw [s142sm_two h₁, s142sm_two h₂, hK, e1]
  · exact e3

/-- **Uniqueness** (case (D)): two good configurations with the same seed and anchor are equal. -/
lemma s142sm_uniq {ω₁ ω₂ : Fin 4 → Finset (Fin n)} (h₁ : ω₁ ∈ s062Cfg n (s142smS k c))
    (h₂ : ω₂ ∈ s062Cfg n (s142smS k c)) {x : Fin n × Fin n → Bool}
    (hG₁ : s142smGood P ω₁ x) (hG₂ : s142smGood P ω₂ x) (hu : P.uniq = true) (e0 : ω₁ 0 = ω₂ 0)
    (e3 : ω₁ 3 = ω₂ 3) : ω₁ = ω₂ := by
  obtain ⟨-, -, -, ⟨v, hv⟩, -⟩ := s142sm_cfg h₁
  have hv2 : ω₂ 3 = {v} := e3 ▸ hv
  have hK : ω₁ 1 ∪ ω₁ 2 = ω₂ 1 ∪ ω₂ 2 := by
    rw [s142sm_class h₁ hv hG₁, s142sm_class h₂ hv2 hG₂, e0]
  have e1 : ω₁ 1 = ω₂ 1 := by
    rw [s142sm_split h₁ hv hG₁ hu, s142sm_split h₂ hv2 hG₂ hu, hK]
  exact s142sm_eq_of h₁ h₂ hG₁ hG₂ e0 e1 e3

/-- The multiplicity: `1` in case (D), `C(2c, c)` in the twin case. -/
def s142M (P : S142Par) (c : ℕ) : ℕ := if P.uniq then 1 else (2 * c).choose c

/-- **The multiplicity bound**: at most `M` good configurations have a given seed and anchor. -/
lemma s142sm_mult {S' V' : Finset (Fin n)} {x : Fin n × Fin n → Bool}
    (T : Finset (Fin 4 → Finset (Fin n))) (hT : T ⊆ s062Cfg n (s142smS k c))
    (hTk : ∀ ω ∈ T, (ω 0, ω 3) = (S', V') ∧ s142smGood P ω x) : T.card ≤ s142M P c := by
  classical
  unfold s142M
  split_ifs with hu
  · refine card_le_one.2 fun a ha b hb => ?_
    obtain ⟨ka, ga⟩ := hTk a ha
    obtain ⟨kb, gb⟩ := hTk b hb
    simp only [Prod.mk.injEq] at ka kb
    exact s142sm_uniq (hT ha) (hT hb) ga gb hu (ka.1.trans kb.1.symm) (ka.2.trans kb.2.symm)
  · rcases T.eq_empty_or_nonempty with h0 | ⟨ω₀, hω₀⟩
    · simp [h0]
    obtain ⟨-, -, -, ⟨v, hv⟩, -⟩ := s142sm_cfg (hT hω₀)
    have hK : ∀ ω ∈ T, ω 1 ∪ ω 2 = s142Cls S' v x := by
      intro ω hω
      obtain ⟨kω, gω⟩ := hTk ω hω
      obtain ⟨k0, -⟩ := hTk ω₀ hω₀
      simp only [Prod.mk.injEq] at kω k0
      have hv' : ω 3 = {v} := by rw [kω.2, ← k0.2, hv]
      rw [s142sm_class (hT hω) hv' gω, kω.1]
    have hKc : (s142Cls S' v x).card = 2 * c := by
      obtain ⟨-, h1, h2, -, -, -, -, d12, -⟩ := s142sm_cfg (hT hω₀)
      rw [← hK ω₀ hω₀, card_union_of_disjoint d12, h1, h2]; ring
    have hinj : Set.InjOn (fun ω : Fin 4 → Finset (Fin n) => ω 1) ↑T := by
      intro a ha b hb hab
      obtain ⟨ka, ga⟩ := hTk a ha
      obtain ⟨kb, gb⟩ := hTk b hb
      simp only [Prod.mk.injEq] at ka kb
      exact s142sm_eq_of (hT ha) (hT hb) ga gb (ka.1.trans kb.1.symm) hab (ka.2.trans kb.2.symm)
    have hsub : T.image (fun ω : Fin 4 → Finset (Fin n) => ω 1) ⊆
        (s142Cls S' v x).powersetCard c := by
      intro C hC
      obtain ⟨ω, hω, rfl⟩ := mem_image.1 hC
      obtain ⟨-, h1, -⟩ := s142sm_cfg (hT hω)
      exact mem_powersetCard.2 ⟨(hK ω hω) ▸ subset_union_left, h1⟩
    calc T.card = (T.image (fun ω : Fin 4 → Finset (Fin n) => ω 1)).card :=
          (card_image_of_injOn hinj).symm
      _ ≤ ((s142Cls S' v x).powersetCard c).card := card_le_card hsub
      _ = (2 * c).choose c := by rw [card_powersetCard, hKc]

/-- A good configuration has an independent seed. -/
lemma s142sm_ind {ω : Fin 4 → Finset (Fin n)} (hω : ω ∈ s062Cfg n (s142smS k c))
    {x : Fin n × Fin n → Bool} (hG : s142smGood P ω x) : Ind (ω 0) x := by
  obtain ⟨-, -, -, ⟨v, hv⟩, -⟩ := s142sm_cfg hω
  obtain ⟨g1, -⟩ := hG v (by rw [hv]; simp)
  rintro ⟨a, w⟩ hi
  simp only [mem_product] at hi
  exact g1 a (by simp [hi.1]) w hi.2

end Uniq

/-! ## The good event depends only on the arrows that end in the support -/

section Heads

lemma s142_good_congr {v : Fin n} {S C₁ C₂ : Finset (Fin n)} {x y : Fin n × Fin n → Bool}
    (hxy : ∀ a b, (b ∈ S ∨ b ∈ C₁ ∨ b ∈ C₂ ∨ b = v) → x (a, b) = y (a, b))
    (hG : s142Good P v S C₁ C₂ x) : s142Good P v S C₁ C₂ y := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11⟩ := hG
  have hv : v = v ∨ False := Or.inl rfl
  refine ⟨fun u hu w hw => ?_, fun h w hw => ?_, fun u hu => ?_, fun u hu => ?_,
    fun u hu => ?_, fun h u hu => ?_, fun h u hu => ?_, ?_, fun u hu h => ?_, fun u h => ?_,
    fun u h => ?_⟩
  · rw [← hxy u w (Or.inl hw)]; exact g1 u hu w hw
  · rw [← hxy v w (Or.inl hw)]; exact g2 h w hw
  · rw [← hxy u v (Or.inr (Or.inr (Or.inr rfl)))]; exact g3 u hu
  · rw [← hxy u v (Or.inr (Or.inr (Or.inr rfl)))]; exact g4 u hu
  · rw [← hxy u v (Or.inr (Or.inr (Or.inr rfl)))]; exact g5 u hu
  · rw [← hxy v u (Or.inr (Or.inl hu))]; exact g6 h u hu
  · rw [← hxy v u (Or.inr (Or.inr (Or.inl hu)))]; exact g7 h u hu
  · rw [← hxy v v (Or.inr (Or.inr (Or.inr rfl)))]; exact g8
  · obtain ⟨w, hw, hx⟩ := g9 u hu h
    exact ⟨w, hw, by rw [← hxy u w (Or.inl hw)]; exact hx⟩
  · obtain ⟨w, hw, hx⟩ := g10 u h
    exact ⟨w, hw, by rw [← hxy u w (Or.inr (Or.inl hw))]; exact hx⟩
  · obtain ⟨w, hw, hx⟩ := g11 u h
    exact ⟨w, hw, by rw [← hxy u w (Or.inr (Or.inr (Or.inl hw)))]; exact hx⟩

/-- **The good event depends only on the arrows that end in the support.** -/
lemma s142sm_dep_heads (ω : Fin 4 → Finset (Fin n)) :
    DependsOn (s142smGood P ω) {i | i.2 ∈ s062U ω} := by
  have hsub := s062_sub_U ω
  have hmem : ∀ v ∈ ω 3, ∀ b, (b ∈ ω 0 ∨ b ∈ ω 1 ∨ b ∈ ω 2 ∨ b = v) → b ∈ s062U ω := by
    rintro v hv b (h | h | h | rfl)
    · exact hsub 0 h
    · exact hsub 1 h
    · exact hsub 2 h
    · exact hsub 3 hv
  intro x y hxy
  constructor
  · intro hG v hv
    exact s142_good_congr (fun a b hb => hxy (a, b) (hmem v hv b hb)) (hG v hv)
  · intro hG v hv
    exact s142_good_congr (fun a b hb => (hxy (a, b) (hmem v hv b hb)).symm) (hG v hv)

/-- **Another anchor outside the support**: the `k` arrows `S' → v'`. -/
theorem s142sm_pr_anchor (ω : Fin 4 → Finset (Fin n)) {S' : Finset (Fin n)} (hS' : S'.card = k)
    {v' : Fin n} (hv' : v' ∉ s062U ω ∪ S') :
    pr (1 / 2) (fun x => (s142smGood P ω x ∧ Ind S' x) ∧ ∀ i ∈ S' ×ˢ {v'}, x i = P.sy) =
      pr (1 / 2) (fun x => s142smGood P ω x ∧ Ind S' x) * (1 / 2 : ℝ) ^ k := by
  have hA : DependsOn (fun x => s142smGood P ω x ∧ Ind S' x) {i | i.2 ∈ s062U ω ∪ S'} := by
    refine ((s142sm_dep_heads (P := P) ω).and (dep_allFalse (S' ×ˢ S'))).mono ?_
    rintro ⟨a, b⟩ (h | h)
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_product.1 (Finset.mem_coe.1 h)).2
  have hB := psm_dep_cyl (n := n) ⟨S' ×ˢ {v'}, fun _ => P.sy⟩
  have hd : Disjoint {i : Fin n × Fin n | i.2 ∈ s062U ω ∪ S'} ↑(S' ×ˢ {v'}) := by
    rw [Set.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    have := (mem_product.1 (Finset.mem_coe.1 h2)).2
    rw [mem_singleton] at this
    exact hv' (this ▸ h1)
  have e := pr_and (p := (1 / 2 : ℝ)) hA hB hd
  rw [psm_pr_cyl_half] at e
  simp only [card_product, card_singleton, mul_one, hS'] at e
  exact e

end Heads

/-! ## Domination and another seed -/

section Dom

variable {ω : Fin 4 → Finset (Fin n)}

lemma s142sm_card_out (hω : ω ∈ s062Cfg n (s142smS k c)) :
    (univ \ s062U ω).card = n - (k + 2 * c + 1) := by
  rw [card_univ_sdiff, s142sm_card_U hω]

/-- **Domination** (as `s107sm_pr_dom`). -/
theorem s142sm_pr_dom (hω : ω ∈ s062Cfg n (s142smS k c)) (hι : 0 < s142smι k c)
    (Img : Finset (Fin n × Fin n)) (hImgU : Img ⊆ s062U ω ×ˢ s062U ω)
    (hImgA : Disjoint Img (s142smA P ω)) (Du : Fin n → Finset (Fin n × Fin n))
    (g : Fin n × Fin n → Bool) (hDu : ∀ u ∉ s062U ω, Du u ⊆ s062KK (s062U ω) u)
    (F : Finset (Fin n × Fin n)) (hF : ∀ i ∈ F, i.1 ∉ s062U ω ∧ i.2 ∉ s062U ω)
    (b : Fin n → ℝ)
    (hb : ∀ u ∉ s062U ω, pr (1 / 2) (fun x => s142smOut ω u x ∧ ∀ i ∈ Du u, x i = g i) ≤ b u)
    {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∏ u ∈ univ \ s062U ω, b u ≤ s142smE0 k c ^ (n - (k + 2 * c + 1)) * B) :
    pr (1 / 2) (fun x => s142smGood P ω x ∧ (∀ i ∈ Img, x i = false) ∧
        (∀ u ∈ univ \ s062U ω, ∀ i ∈ Du u, x i = g i) ∧ ∀ i ∈ F, x i = false) ≤
      pr (1 / 2) (s142smGood P ω) *
        ((1 / 2 : ℝ) ^ Img.card * B * (1 / 2 : ℝ) ^ F.card / s142smι k c) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set U := s062U ω with hUdef
  set P0 := s142smP0 P ω with hP0
  let σ : PSpec n := ⟨U, fun x => P0.Cyl x ∧ ∀ i ∈ Img, x i = false,
    fun u x => s142smOut ω u x ∧ ∀ i ∈ Du u, x i = g i⟩
  have hA : (P0.K : Set (Fin n × Fin n)) ⊆ ↑(U ×ˢ U) := Finset.coe_subset.2 (s142sm_A_sub P ω)
  have hval : σ.Valid := by
    refine ⟨?_, fun u hu => ?_⟩
    · exact ((psm_dep_cyl P0).mono hA).and ((dep_allFalse Img).mono
        (Finset.coe_subset.2 hImgU)) |>.mono (Set.union_subset subset_rfl subset_rfl)
    · exact ((s142sm_dep_out ω u).and ((psm_dep_cyl ⟨Du u, g⟩).mono
        (Finset.coe_subset.2 (hDu u hu)))).mono (Set.union_subset subset_rfl subset_rfl)
  have himp : ∀ x, (s142smGood P ω x ∧ (∀ i ∈ Img, x i = false) ∧
      (∀ u ∈ univ \ U, ∀ i ∈ Du u, x i = g i) ∧ ∀ i ∈ F, x i = false) →
      σ.Holds x ∧ ∀ i ∈ F, x i = false := by
    rintro x ⟨hG, hI, hD, hF'⟩
    exact ⟨⟨⟨s142sm_good_A hω hG, hI⟩, fun u hu => ⟨s142sm_good_E hω hG u (mem_sdiff.1 hu).2,
      hD u hu⟩⟩, hF'⟩
  have hdepH : DependsOn σ.Holds (↑(U ×ˢ U) ∪ ⋃ u ∈ univ \ U, ↑(s062KK U u)) :=
    hval.dep_in.and (DependsOn.forall_finset (univ \ U) σ.E (fun u => ↑(s062KK U u))
      fun u hu => hval.dep_E u (mem_sdiff.1 hu).2)
  have hdisj : Disjoint (↑(U ×ˢ U) ∪ ⋃ u ∈ univ \ U, (↑(s062KK U u) : Set (Fin n × Fin n)))
      ↑F := by
    rw [Set.disjoint_left]
    intro i hi hiF
    obtain ⟨h1, h2⟩ := hF i hiF
    rcases hi with hi | hi
    · exact h1 (mem_product.1 (Finset.mem_coe.1 hi)).1
    · simp only [Set.mem_iUnion, Finset.mem_coe] at hi
      obtain ⟨u, -, hi⟩ := hi
      unfold s062KK at hi
      rcases mem_union.1 hi with hi | hi
      · exact h2 (mem_product.1 hi).2
      · exact h1 (mem_product.1 hi).1
  have hpr1 : pr (1 / 2) (fun x => σ.Holds x ∧ ∀ i ∈ F, x i = false) =
      pr (1 / 2) σ.Holds * (1 / 2 : ℝ) ^ F.card := by
    rw [pr_and hdepH (dep_allFalse F) hdisj, pr_allFalse]; norm_num
  have hin : pr (1 / 2) σ.In = (1 / 2 : ℝ) ^ s142smα P k c * (1 / 2 : ℝ) ^ Img.card := by
    show pr (1 / 2) (fun x => P0.Cyl x ∧ ∀ i ∈ Img, x i = false) = _
    rw [pr_and (psm_dep_cyl P0) (dep_allFalse Img) (Finset.disjoint_coe.2 hImgA.symm),
      psm_pr_cyl_half, pr_allFalse]
    have : P0.K.card = s142smα P k c := s142sm_card_A hω
    rw [this]; norm_num
  have hout : ∏ u ∈ univ \ U, pr (1 / 2) (σ.E u) ≤ ∏ u ∈ univ \ U, b u :=
    Finset.prod_le_prod₀ (fun u _ => pr_nonneg hp hp1 _) fun u hu => hb u (mem_sdiff.1 hu).2
  have hholds := psm_pr_holds (p := 1 / 2) σ hval
  have hπ := s142sm_pr_good_ge (P := P) hω
  rw [s142sm_sum_s, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at hπ
  set E := s142smE0 k c ^ (n - (k + 2 * c + 1)) with hE
  have hX0 : 0 ≤ (1 / 2 : ℝ) ^ Img.card * B * (1 / 2 : ℝ) ^ F.card := by positivity
  calc _ ≤ pr (1 / 2) (fun x => σ.Holds x ∧ ∀ i ∈ F, x i = false) := pr_mono hp hp1 himp
    _ = pr (1 / 2) σ.In * (∏ u ∈ univ \ U, pr (1 / 2) (σ.E u)) * (1 / 2 : ℝ) ^ F.card := by
        rw [hpr1, hholds]
    _ ≤ ((1 / 2 : ℝ) ^ s142smα P k c * (1 / 2 : ℝ) ^ Img.card) * (E * B) *
          (1 / 2 : ℝ) ^ F.card := by
        rw [hin]
        gcongr
        exact hout.trans hB
    _ = ((1 / 2 : ℝ) ^ s142smα P k c * s142smι k c * E) *
          ((1 / 2 : ℝ) ^ Img.card * B * (1 / 2 : ℝ) ^ F.card / s142smι k c) := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hπ (div_nonneg hX0 hι.le)

/-- The weight of a point of `S' \ S` (`i = |S ∩ S'|`, `m = |S' \ S|`): `1` at the anchor. -/
noncomputable def s142ψ (v : Fin n) (U : Finset (Fin n)) (i m : ℕ) (e0 : ℝ) (u : Fin n) : ℝ :=
  if u = v then 1 else if u ∈ U then (1 / 2 : ℝ) ^ i else (1 / 2 : ℝ) ^ (2 * i + m) / e0

/-- **Another seed**: `Pr(H_ω ∧ S' independent) ≤ Pr(H_ω) ∏_{u ∈ S' \ S} ψ(u) / ι`. -/
theorem s142sm_pr_ind (hω : ω ∈ s062Cfg n (s142smS k c)) {v : Fin n} (hv : ω 3 = {v})
    (hι : 0 < s142smι k c) (hk : 1 ≤ k) (hc : 1 ≤ c) (S' : Finset (Fin n)) :
    pr (1 / 2) (fun x => s142smGood P ω x ∧ Ind S' x) ≤
      pr (1 / 2) (s142smGood P ω) *
        ((∏ u ∈ S' \ ω 0, s142ψ v (s062U ω) (ω 0 ∩ S').card (S' \ ω 0).card
          (s142smE0 k c) u) / s142smι k c) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hsub : ∀ a, ω a ⊆ s062U ω := s062_sub_U ω
  have key := s142sm_key hω
  have hvv : v ∈ ω 3 := by rw [hv]; simp
  have hvU : v ∈ s062U ω := hsub 3 hvv
  set U := s062U ω with hUdef
  set W := S' \ ω 0 with hW
  set W' := W.filter (· ≠ v) with hW'
  set Wv := W.filter (· = v) with hWv
  set WU := W'.filter (· ∈ U) with hWU
  set Wo := W'.filter (· ∉ U) with hWo
  set I := ω 0 ∩ S' with hI
  set e0 := s142smE0 k c with he0
  have he0p : 0 < e0 := s142sm_E0_pos hk hc
  have hWUmem : ∀ w ∈ WU, w ∈ S' ∧ w ∉ ω 0 ∧ w ≠ v ∧ w ∈ U := fun w hw => by
    simp only [hWU, hW', hW, mem_filter, mem_sdiff] at hw
    exact ⟨hw.1.1.1, hw.1.1.2, hw.1.2, hw.2⟩
  have hWomem : ∀ u ∈ Wo, u ∈ S' ∧ u ∉ ω 0 ∧ u ∉ U := fun u hu => by
    simp only [hWo, hW', hW, mem_filter, mem_sdiff] at hu
    exact ⟨hu.1.1.1, hu.1.1.2, hu.2⟩
  have hImem : ∀ s ∈ I, s ∈ ω 0 ∧ s ∈ S' := fun s hs => mem_inter.1 hs
  -- the arrows inside the support: from `S ∩ S'` to the points of `W` in the support but `v`
  set Img := I ×ˢ WU with hImg
  have hImgcard : Img.card = I.card * WU.card := card_product _ _
  have hImgS' : ∀ i ∈ Img, i.1 ∈ S' ∧ i.2 ∈ S' := by
    intro i hi
    obtain ⟨h1, h2⟩ := mem_product.1 hi
    exact ⟨(hImem _ h1).2, (hWUmem _ h2).1⟩
  have hImgU : Img ⊆ U ×ˢ U := by
    intro i hi
    obtain ⟨h1, h2⟩ := mem_product.1 hi
    exact mem_product.2 ⟨hsub 0 (hImem _ h1).1, (hWUmem _ h2).2.2.2⟩
  have hImgA : Disjoint Img (s142smA P ω) := by
    rw [Finset.disjoint_left]
    rintro ⟨s, w⟩ hi hA
    obtain ⟨h1, h2⟩ := mem_product.1 hi
    have hs := hImem s h1
    have hw := hWUmem w h2
    rcases s142sm_A_mem hA with h | h | h
    · exact hw.2.1 h
    · rw [hv, mem_singleton] at h; exact hw.2.2.1 h
    · exact key 0 3 (by decide) s hs.1 h
  -- the arrows between an outside point of `S'` and the support
  set SU := S' ∩ U with hSU
  set Du : Fin n → Finset (Fin n × Fin n) := fun u =>
    if u ∈ Wo then SU ×ˢ {u} ∪ {u} ×ˢ SU else ∅ with hDu
  have hDuK : ∀ u ∉ U, Du u ⊆ s062KK U u := by
    intro u _ i hi
    simp only [hDu] at hi
    split_ifs at hi with h
    · unfold s062KK
      rcases mem_union.1 hi with hi | hi
      · exact mem_union_right _ (product_subset_product inter_subset_right subset_rfl hi)
      · exact mem_union_left _ (product_subset_product subset_rfl inter_subset_right hi)
    · simp at hi
  have hSUge : I.card + WU.card + Wv.card ≤ SU.card := by
    have hd1 : Disjoint I WU := by
      rw [Finset.disjoint_left]; intro u h1 h2; exact (hWUmem u h2).2.1 (hImem u h1).1
    have hd2 : Disjoint (I ∪ WU) Wv := by
      rw [Finset.disjoint_left]; intro u h1 h2
      simp only [hWv, mem_filter] at h2
      rcases mem_union.1 h1 with h1 | h1
      · exact (mem_sdiff.1 h2.1).2 (hImem u h1).1
      · exact (hWUmem u h1).2.2.1 h2.2
    have hss : I ∪ WU ∪ Wv ⊆ SU := by
      intro u hu
      rcases mem_union.1 hu with hu | hu
      · rcases mem_union.1 hu with hu | hu
        · exact mem_inter.2 ⟨(hImem u hu).2, hsub 0 (hImem u hu).1⟩
        · exact mem_inter.2 ⟨(hWUmem u hu).1, (hWUmem u hu).2.2.2⟩
      · simp only [hWv, hW, mem_filter, mem_sdiff] at hu
        exact mem_inter.2 ⟨hu.1.1, hu.2 ▸ hvU⟩
    have := card_le_card hss
    rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1] at this
    exact this
  have hDucard : ∀ u ∈ Wo, (Du u).card = 2 * SU.card := by
    intro u hu
    have huU := (hWomem u hu).2.2
    simp only [hDu, hu, ↓reduceIte]
    rw [card_union_of_disjoint, card_product, card_product, card_singleton]
    · ring
    · rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      simp only [mem_product, mem_singleton] at h1 h2
      exact huU (h2.1 ▸ (mem_inter.1 h1.1).2)
  set β : ℝ := (1 / 2 : ℝ) ^ (2 * SU.card) with hβ
  have hb : ∀ u ∉ U, pr (1 / 2) (fun x => s142smOut ω u x ∧
      ∀ i ∈ Du u, x i = (fun _ => false) i) ≤ if u ∈ Wo then β else e0 := by
    intro u hu
    by_cases h : u ∈ Wo
    · simp only [h, ↓reduceIte]
      refine (pr_mono hp hp1 fun x hx => hx.2).trans (le_of_eq ?_)
      rw [show (fun x : Fin n × Fin n → Bool => ∀ i ∈ Du u, x i = (fun _ => false) i) =
        (⟨Du u, fun _ => false⟩ : Pat n).Cyl from rfl, psm_pr_cyl_half]
      show (1 / 2 : ℝ) ^ (Du u).card = _
      rw [hDucard u h]
    · simp only [h, ↓reduceIte]
      exact le_of_eq ((pr_congr fun x => by simp [hDu, h]).trans (s142sm_pr_out hω u))
  have hWosub : Wo ⊆ univ \ U := fun u hu => mem_sdiff.2 ⟨mem_univ _, (hWomem u hu).2.2⟩
  have hfilt : (univ \ U).filter (· ∈ Wo) = Wo := by
    ext u; simp only [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hWosub h, h⟩⟩
  have hcardo : ((univ \ U).filter (· ∉ Wo)).card = (n - (k + 2 * c + 1)) - Wo.card := by
    have := card_filter_add_card_filter_not (s := univ \ U) (· ∈ Wo)
    rw [hfilt, s142sm_card_out hω] at this
    omega
  have hWole : Wo.card ≤ n - (k + 2 * c + 1) := by
    rw [← s142sm_card_out hω]; exact card_le_card hWosub
  have hB : ∏ u ∈ univ \ U, (if u ∈ Wo then β else e0) ≤
      e0 ^ (n - (k + 2 * c + 1)) * (β ^ Wo.card / e0 ^ Wo.card) := by
    rw [Finset.prod_ite, hfilt, Finset.prod_const, Finset.prod_const, hcardo,
      pow_sub₀ _ he0p.ne' hWole]
    field_simp
    rfl
  have key2 := s142sm_pr_dom (P := P) hω hι Img hImgU hImgA Du (fun _ => false) hDuK (Wo ×ˢ Wo)
    (fun i hi => ⟨(hWomem _ (mem_product.1 hi).1).2.2, (hWomem _ (mem_product.1 hi).2).2.2⟩)
    _ hb (by positivity) hB
  refine le_trans (pr_mono hp hp1 fun x hx => ?_) (key2.trans ?_)
  · obtain ⟨hG, hInd⟩ := hx
    refine ⟨hG, fun i hi => hInd i (mem_product.2 (hImgS' i hi)), fun u _ i hi => ?_,
      fun i hi => hInd i (mem_product.2 ⟨(hWomem _ (mem_product.1 hi).1).1,
        (hWomem _ (mem_product.1 hi).2).1⟩)⟩
    simp only [hDu] at hi
    split_ifs at hi with h
    · have hu := (hWomem u h).1
      refine hInd i (mem_product.2 ?_)
      rcases mem_union.1 hi with hi | hi <;> simp only [mem_product, mem_singleton] at hi
      · exact ⟨(mem_inter.1 hi.1).1, hi.2 ▸ hu⟩
      · exact ⟨hi.1 ▸ hu, (mem_inter.1 hi.2).1⟩
    · simp at hi
  -- the weights
  refine mul_le_mul_of_nonneg_left ?_ (pr_nonneg hp hp1 _)
  refine div_le_div_of_nonneg_right ?_ hι.le
  have hWcard : W.card = Wv.card + WU.card + Wo.card := by
    have h1 := card_filter_add_card_filter_not (s := W) (· = v)
    have h2 := card_filter_add_card_filter_not (s := W') (· ∈ U)
    rw [← h1, ← h2]
    simp only [hWv, hW', hWU, hWo]
    ring
  have hprod : ∏ u ∈ W, s142ψ v U I.card W.card e0 u =
      ((1 / 2 : ℝ) ^ I.card) ^ WU.card * ((1 / 2 : ℝ) ^ (2 * I.card + W.card) / e0) ^ Wo.card := by
    unfold s142ψ
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul]
    have e : W.filter (fun u => ¬ u = v) = W' := rfl
    rw [e, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  rw [hprod, hImgcard]
  have hβle : β ≤ (1 / 2 : ℝ) ^ (2 * (I.card + WU.card + Wv.card)) :=
    pow_le_pow_of_le_one hp hp1 (by omega)
  calc (1 / 2 : ℝ) ^ (I.card * WU.card) * (β ^ Wo.card / e0 ^ Wo.card) *
        (1 / 2 : ℝ) ^ (Wo ×ˢ Wo).card
      ≤ (1 / 2 : ℝ) ^ (I.card * WU.card) *
          (((1 / 2 : ℝ) ^ (2 * (I.card + WU.card + Wv.card))) ^ Wo.card / e0 ^ Wo.card) *
          (1 / 2 : ℝ) ^ (Wo ×ˢ Wo).card := by
        gcongr
    _ = (1 / 2 : ℝ) ^ (I.card * WU.card + 2 * (I.card + WU.card + Wv.card) * Wo.card +
          Wo.card * Wo.card) / e0 ^ Wo.card := by
        rw [card_product, ← pow_mul, pow_add, pow_add]; ring
    _ ≤ (1 / 2 : ℝ) ^ (I.card * WU.card + (2 * I.card + W.card) * Wo.card) / e0 ^ Wo.card := by
        refine div_le_div_of_nonneg_right (pow_le_pow_of_le_one hp hp1 ?_) (by positivity)
        rw [hWcard]
        nlinarith
    _ = _ := by
        rw [div_pow ((1 / 2 : ℝ) ^ (2 * I.card + W.card)) e0, ← pow_mul, ← pow_mul, pow_add]
        ring

end Dom

end Modal.Random
