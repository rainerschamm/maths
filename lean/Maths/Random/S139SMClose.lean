import Maths.Random.S139SMDefs
import Maths.Random.S107SMClose

/-!
# S139 with the pattern engine, part 2: the close pairs, for every `ζ`

Theorem 139 (monograph Theorem A.40), at `p = 1/2`: `s107sm_close` of
`Maths/Random/S107SMClose.lean` for the data `s139smD` with any value `ζ` of `z → y`
(`s139sm_close`), with the same bound `Pr(H⁺_ω) Cl`, `Cl = s107Cl η n k c e i₀`. The proofs are
those of Theorem 107 with `ζ` in place of `true`; the only step that reads the value is that
`(v, S)` determines `Q` (`s139sm_pool_eq`: `Q` is the set of points outside `S ∪ C ∪ {v}` with
`u → v` iff `ζ`, `v ↛ u` if `y ↛ z`, and no arrow from `S`), as the book says
("`Q` is determined by `(v, S)`"). The weights `s107ψ`, the sum over the seeds
(`s107sm_sum_cost`) and `Cl` are reused.

Not reviewed by a person.
-/

namespace Modal.Random

open Finset Modal.S045 Modal.PatSM

variable {n : ℕ}

section Uniq

variable {b₁ b₂ ℓ ζ η : Bool} {k c e : ℕ}

/-- **The class is determined by the seed**: `C = {u ∉ S : no arrow from u into S}`. -/
lemma s139sm_class_eq {ω : Fin 4 → Finset (Fin n)} (hω : ω ∈ s062Cfg n (s107smS k c e))
    {x : Fin n × Fin n → Bool} (hG : s139smGood b₁ b₂ ℓ ζ η ω x) :
    ω 1 = univ.filter (fun u => u ∉ ω 0 ∧ ∀ w ∈ ω 0, x (u, w) = false) := by
  obtain ⟨-, -, -, ⟨v, hv⟩, d01, -⟩ := s107sm_cfg hω
  obtain ⟨g1, -, -, -, g5, -⟩ := hG v (by rw [hv]; simp)
  ext u
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro hu
    exact ⟨fun h => Finset.disjoint_left.1 d01 h hu,
      fun w hw => g1 u (mem_union_right _ hu) w hw⟩
  · rintro ⟨hu0, hu⟩
    by_contra hu1
    obtain ⟨w, hw, hx⟩ := g5 u (by simp [hu0, hu1])
    rw [hu w hw] at hx
    exact Bool.false_ne_true hx

/-- **The pool is determined by the seed, the class and the anchor.** -/
lemma s139sm_pool_eq {ω : Fin 4 → Finset (Fin n)} (hω : ω ∈ s062Cfg n (s107smS k c e))
    {v : Fin n} (hv : ω 3 = {v}) {x : Fin n × Fin n → Bool} (hG : s139smGood b₁ b₂ ℓ ζ η ω x) :
    ω 2 = univ.filter (fun u => u ∉ ω 0 ∧ u ∉ ω 1 ∧ u ≠ v ∧ x (u, v) = ζ ∧
      (η = false → x (v, u) = false) ∧ ∀ w ∈ ω 0, x (w, u) = false) := by
  obtain ⟨-, -, -, -, -, d02, -, d12, -, d23⟩ := s107sm_cfg hω
  obtain ⟨-, -, -, -, -, -, g7, g8, g9, g10, -⟩ := hG v (by rw [hv]; simp)
  ext u
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro hu
    refine ⟨fun h => Finset.disjoint_left.1 d02 h hu, fun h => Finset.disjoint_left.1 d12 h hu,
      fun h => Finset.disjoint_left.1 d23 hu (by rw [hv, h]; simp), g7 u hu,
      fun hη => g9 hη u hu, fun w hw => g8 w hw u hu⟩
  · rintro ⟨hu0, hu1, huv, hx, hη, hS⟩
    by_contra hu2
    obtain ⟨w, hw, hxw⟩ := g10 u (by simp [hu0, hu1, hu2]) huv hx hη
    rw [hS w hw] at hxw
    exact Bool.false_ne_true hxw

/-- **Uniqueness**: two good configurations with the same seed and anchor are equal. -/
lemma s139sm_uniq {ω₁ ω₂ : Fin 4 → Finset (Fin n)} (h₁ : ω₁ ∈ s062Cfg n (s107smS k c e))
    (h₂ : ω₂ ∈ s062Cfg n (s107smS k c e)) {x : Fin n × Fin n → Bool}
    (hG₁ : s139smGood b₁ b₂ ℓ ζ η ω₁ x) (hG₂ : s139smGood b₁ b₂ ℓ ζ η ω₂ x) (e0 : ω₁ 0 = ω₂ 0)
    (e3 : ω₁ 3 = ω₂ 3) : ω₁ = ω₂ := by
  obtain ⟨-, -, -, ⟨v, hv⟩, -⟩ := s107sm_cfg h₁
  have hv2 : ω₂ 3 = {v} := e3 ▸ hv
  have e1 : ω₁ 1 = ω₂ 1 := by rw [s139sm_class_eq h₁ hG₁, s139sm_class_eq h₂ hG₂, e0]
  funext a
  fin_cases a
  · exact e0
  · exact e1
  · show ω₁ 2 = ω₂ 2
    rw [s139sm_pool_eq h₁ hv hG₁, s139sm_pool_eq h₂ hv2 hG₂, e0, e1]
  · exact e3

/-- A good configuration has an independent seed. -/
lemma s139sm_ind {ω : Fin 4 → Finset (Fin n)} (hω : ω ∈ s062Cfg n (s107smS k c e))
    {x : Fin n × Fin n → Bool} (hG : s139smGood b₁ b₂ ℓ ζ η ω x) : Ind (ω 0) x := by
  obtain ⟨-, -, -, ⟨v, hv⟩, -⟩ := s107sm_cfg hω
  obtain ⟨g1, -⟩ := hG v (by rw [hv]; simp)
  rintro ⟨a, w⟩ hi
  simp only [mem_product] at hi
  exact g1 a (mem_union_left _ hi.1) w hi.2

end Uniq

/-! ## Domination -/

section Dom

variable {b₁ b₂ ℓ ζ η : Bool} {k c e : ℕ} {ω : Fin 4 → Finset (Fin n)}

/-- **Domination.** The good event together with prescribed values on arrows `Img` inside the
support that `A ω` does not prescribe, on arrows `Du u` between an outside point `u` and the
support (with a bound `b u` for the outside event and these values together), and on arrows `F`
between outside points, has probability at most `Pr(H⁺_ω) 2^{-|Img|} B 2^{-|F|}/ι`, if
`∏_{u ∉ U} b u ≤ e₀^{n-t} B`. -/
theorem s139sm_pr_dom (hω : ω ∈ s062Cfg n (s107smS k c e)) (hι : 0 < s107smι k c e)
    (Img : Finset (Fin n × Fin n)) (hImgU : Img ⊆ s062U ω ×ˢ s062U ω)
    (hImgA : Disjoint Img (s107smA η ω)) (Du : Fin n → Finset (Fin n × Fin n))
    (g : Fin n × Fin n → Bool) (hDu : ∀ u ∉ s062U ω, Du u ⊆ s062KK (s062U ω) u)
    (F : Finset (Fin n × Fin n)) (hF : ∀ i ∈ F, i.1 ∉ s062U ω ∧ i.2 ∉ s062U ω)
    (b : Fin n → ℝ)
    (hb : ∀ u ∉ s062U ω, pr (1 / 2) (fun x => s139smOut ζ η ω u x ∧ ∀ i ∈ Du u, x i = g i) ≤ b u)
    {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∏ u ∈ univ \ s062U ω, b u ≤ s107smE0 η k c e ^ (n - (k + c + e + 1)) * B) :
    pr (1 / 2) (fun x => s139smGood b₁ b₂ ℓ ζ η ω x ∧ (∀ i ∈ Img, x i = false) ∧
        (∀ u ∈ univ \ s062U ω, ∀ i ∈ Du u, x i = g i) ∧ ∀ i ∈ F, x i = false) ≤
      pr (1 / 2) (s139smGood b₁ b₂ ℓ ζ η ω) *
        ((1 / 2 : ℝ) ^ Img.card * B * (1 / 2 : ℝ) ^ F.card / s107smι k c e) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set U := s062U ω with hUdef
  set P0 := s139smP0 b₁ b₂ ℓ ζ η ω with hP0
  let σ : PSpec n := ⟨U, fun x => P0.Cyl x ∧ ∀ i ∈ Img, x i = false,
    fun u x => s139smOut ζ η ω u x ∧ ∀ i ∈ Du u, x i = g i⟩
  have hA : (P0.K : Set (Fin n × Fin n)) ⊆ ↑(U ×ˢ U) := Finset.coe_subset.2 (s107sm_A_sub η ω)
  have hval : σ.Valid := by
    refine ⟨?_, fun u hu => ?_⟩
    · exact ((psm_dep_cyl P0).mono hA).and ((dep_allFalse Img).mono
        (Finset.coe_subset.2 hImgU)) |>.mono (Set.union_subset subset_rfl subset_rfl)
    · exact ((s139sm_dep_out ζ η ω u).and ((s107sm_dep_eq (Du u) g).mono
        (Finset.coe_subset.2 (hDu u hu)))).mono (Set.union_subset subset_rfl subset_rfl)
  -- the event implies `Holds σ ∧ Free`
  have himp : ∀ x, (s139smGood b₁ b₂ ℓ ζ η ω x ∧ (∀ i ∈ Img, x i = false) ∧
      (∀ u ∈ univ \ U, ∀ i ∈ Du u, x i = g i) ∧ ∀ i ∈ F, x i = false) →
      σ.Holds x ∧ ∀ i ∈ F, x i = false := by
    rintro x ⟨hG, hI, hD, hF'⟩
    refine ⟨⟨⟨s139sm_good_A hω hG, hI⟩, fun u hu => ⟨s139sm_good_E hω hG u (mem_sdiff.1 hu).2,
      hD u hu⟩⟩, hF'⟩
  -- independence of `Holds σ` and `Free`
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
  -- the inside part
  have hin : pr (1 / 2) σ.In = (1 / 2 : ℝ) ^ s107smα η k c e * (1 / 2 : ℝ) ^ Img.card := by
    show pr (1 / 2) (fun x => P0.Cyl x ∧ ∀ i ∈ Img, x i = false) = _
    rw [pr_and (psm_dep_cyl P0) (dep_allFalse Img) (Finset.disjoint_coe.2 hImgA.symm),
      psm_pr_cyl_half, pr_allFalse]
    have : P0.K.card = s107smα η k c e := s107sm_card_A hω
    rw [this]; norm_num
  have hout : ∏ u ∈ univ \ U, pr (1 / 2) (σ.E u) ≤ ∏ u ∈ univ \ U, b u :=
    Finset.prod_le_prod₀ (fun u _ => pr_nonneg hp hp1 _) fun u hu => hb u (mem_sdiff.1 hu).2
  have hholds := psm_pr_holds (p := 1 / 2) σ hval
  -- the first moment
  have hπ := s139sm_pr_good_ge (b₁ := b₁) (b₂ := b₂) (ℓ := ℓ) (ζ := ζ) (η := η) hω
  rw [s107sm_sum_s, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at hπ
  set E := s107smE0 η k c e ^ (n - (k + c + e + 1)) with hE
  have hprod0 : 0 ≤ ∏ u ∈ univ \ U, pr (1 / 2) (σ.E u) :=
    Finset.prod_nonneg fun u _ => pr_nonneg hp hp1 _
  have hX0 : 0 ≤ (1 / 2 : ℝ) ^ Img.card * B * (1 / 2 : ℝ) ^ F.card := by positivity
  calc _ ≤ pr (1 / 2) (fun x => σ.Holds x ∧ ∀ i ∈ F, x i = false) := pr_mono hp hp1 himp
    _ = pr (1 / 2) σ.In * (∏ u ∈ univ \ U, pr (1 / 2) (σ.E u)) * (1 / 2 : ℝ) ^ F.card := by
        rw [hpr1, hholds]
    _ ≤ ((1 / 2 : ℝ) ^ s107smα η k c e * (1 / 2 : ℝ) ^ Img.card) * (E * B) *
          (1 / 2 : ℝ) ^ F.card := by
        rw [hin]
        gcongr
        exact hout.trans hB
    _ = ((1 / 2 : ℝ) ^ s107smα η k c e * s107smι k c e * E) *
          ((1 / 2 : ℝ) ^ Img.card * B * (1 / 2 : ℝ) ^ F.card / s107smι k c e) := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hπ (div_nonneg hX0 hι.le)

/-- **The same seed, another anchor outside the support**: the `c` arrows `C → v'`. -/
theorem s139sm_pr_other_anchor (hω : ω ∈ s062Cfg n (s107smS k c e)) (hι : 0 < s107smι k c e)
    {v' : Fin n} (hv' : v' ∉ s062U ω) :
    pr (1 / 2) (fun x => s139smGood b₁ b₂ ℓ ζ η ω x ∧ ∀ u ∈ ω 1, x (u, v') = b₂) ≤
      pr (1 / 2) (s139smGood b₁ b₂ ℓ ζ η ω) * ((1 / 2 : ℝ) ^ c / s107smι k c e) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  obtain ⟨-, h1, -, ⟨v, hv⟩, d01, -, -, -, d13, -⟩ := s107sm_cfg hω
  have hsub : ∀ a, ω a ⊆ s062U ω := s062_sub_U ω
  have hv'1 : v' ∉ ω 1 := fun h => hv' (hsub 1 h)
  set Du : Fin n → Finset (Fin n × Fin n) := fun u => if u = v' then ω 1 ×ˢ {v'} else ∅ with hDu
  have hDuK : ∀ u ∉ s062U ω, Du u ⊆ s062KK (s062U ω) u := by
    intro u _ i hi
    simp only [hDu] at hi
    split_ifs at hi with h
    · subst h
      unfold s062KK
      exact mem_union_right _ (product_subset_product (hsub 1) subset_rfl hi)
    · simp at hi
  have hb : ∀ u ∉ s062U ω, pr (1 / 2) (fun x => s139smOut ζ η ω u x ∧
      ∀ i ∈ Du u, x i = (fun _ => b₂) i) ≤
      s107smE0 η k c e * (if u = v' then (1 / 2 : ℝ) ^ c else 1) := by
    intro u hu
    by_cases h : u = v'
    · subst h
      simp only [hDu, ↓reduceIte]
      set Z := (univ : Finset (Fin 4)).biUnion fun r => (s139smPat ζ η ω u r).K
      have hdep : DependsOn (s139smOut ζ η ω u) ↑Z :=
        psm_dep_avoid _ _ fun r _ => subset_biUnion_of_mem (fun r => (s139smPat ζ η ω u r).K)
          (mem_univ r)
      have hdisj : Disjoint (↑Z : Set (Fin n × Fin n)) ↑(ω 1 ×ˢ {u}) := by
        rw [Finset.disjoint_coe, Finset.disjoint_left]
        intro i hiZ hiC
        simp only [Z, mem_biUnion, mem_univ, true_and] at hiZ
        obtain ⟨r, hr⟩ := hiZ
        simp only [mem_product, mem_singleton] at hiC
        rcases s107sm_mem_pat hr with ⟨-, ha, -⟩ | ⟨-, (⟨ha, -⟩ | ⟨-, ha | ha⟩)⟩
        · exact hv'1 (ha ▸ hiC.1)
        · exact hv'1 (ha ▸ hiC.1)
        · exact Finset.disjoint_left.1 d13 hiC.1 ha
        · exact Finset.disjoint_left.1 d01 ha hiC.1
      rw [pr_and hdep (s107sm_dep_eq _ _) hdisj, s139sm_pr_out ζ η hω hu, s107sm_pr_eq,
        card_product, card_singleton, h1, mul_one]
    · simp only [h, ↓reduceIte, mul_one]
      exact le_of_eq ((pr_congr fun x => by simp [hDu, h]).trans (s139sm_pr_out ζ η hω hu))
  have hB : ∏ u ∈ univ \ s062U ω, s107smE0 η k c e * (if u = v' then (1 / 2 : ℝ) ^ c else 1) ≤
      s107smE0 η k c e ^ (n - (k + c + e + 1)) * (1 / 2 : ℝ) ^ c := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, s107sm_card_out hω, Finset.prod_ite_eq']
    simp [hv']
  have key := s139sm_pr_dom (b₁ := b₁) (b₂ := b₂) (ℓ := ℓ) (ζ := ζ) hω hι ∅ (empty_subset _)
    (disjoint_empty_left _) Du (fun _ => b₂) hDuK ∅ (by simp) _ hb (by positivity) hB
  refine le_trans (pr_mono hp hp1 fun x hx => ?_) (key.trans (le_of_eq (by simp)))
  refine ⟨hx.1, by simp, fun u hu i hi => ?_, by simp⟩
  simp only [hDu] at hi
  split_ifs at hi with h
  · obtain ⟨a, b⟩ := i
    simp only [mem_product, mem_singleton] at hi
    rw [hi.2]; exact hx.2 a hi.1
  · simp at hi

/-- **Another seed**: `Pr(H⁺_ω ∧ S' independent) ≤ Pr(H⁺_ω) ∏_{u ∈ S' \ S} ψ(u) / ι`. -/
theorem s139sm_pr_ind (hω : ω ∈ s062Cfg n (s107smS k c e)) (hι : 0 < s107smι k c e)
    (hk : 1 ≤ k) (hc : 1 ≤ c) (he : 1 ≤ e) (S' : Finset (Fin n)) :
    pr (1 / 2) (fun x => s139smGood b₁ b₂ ℓ ζ η ω x ∧ Ind S' x) ≤
      pr (1 / 2) (s139smGood b₁ b₂ ℓ ζ η ω) *
        ((∏ u ∈ S' \ ω 0, s107ψ (s062U ω) (ω 0 ∩ S').card (S' \ ω 0).card
          (s107smE0 η k c e) u) / s107smι k c e) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  obtain ⟨-, -, -, ⟨v, hv⟩, d01, d02, d03, d12, d13, d23⟩ := s107sm_cfg hω
  have hsub : ∀ a, ω a ⊆ s062U ω := s062_sub_U ω
  set U := s062U ω with hUdef
  set W := S' \ ω 0 with hW
  set WU := W.filter (· ∈ U) with hWU
  set Wo := W.filter (· ∉ U) with hWo
  set I := ω 0 ∩ S' with hI
  set e0 := s107smE0 η k c e with he0
  have he0p : 0 < e0 := s107sm_E0_pos η hk hc he
  have n01 : ∀ w, w ∈ ω 0 → w ∉ ω 1 := fun w h => Finset.disjoint_left.1 d01 h
  have n02 : ∀ w, w ∈ ω 0 → w ∉ ω 2 := fun w h => Finset.disjoint_left.1 d02 h
  have n03 : ∀ w, w ∈ ω 0 → w ∉ ω 3 := fun w h => Finset.disjoint_left.1 d03 h
  have n12 : ∀ w, w ∈ ω 1 → w ∉ ω 2 := fun w h => Finset.disjoint_left.1 d12 h
  have n13 : ∀ w, w ∈ ω 1 → w ∉ ω 3 := fun w h => Finset.disjoint_left.1 d13 h
  -- the arrows inside the support
  set f : Fin n × Fin n → Fin n × Fin n := fun p => if p.1 ∈ ω 1 then (p.2, p.1) else p with hf
  set Img := (WU ×ˢ I).image f with hImg
  have hWUmem : ∀ w ∈ WU, w ∈ S' ∧ w ∉ ω 0 ∧ w ∈ U := fun w hw => by
    simp only [hWU, hW, mem_filter, mem_sdiff] at hw; exact ⟨hw.1.1, hw.1.2, hw.2⟩
  have hImem : ∀ s ∈ I, s ∈ ω 0 ∧ s ∈ S' := fun s hs => mem_inter.1 hs
  have hinj : Set.InjOn f ↑(WU ×ˢ I) := by
    rintro ⟨w, s⟩ hp ⟨w', s'⟩ hp' h
    simp only [coe_product, Set.mem_prod, Finset.mem_coe] at hp hp'
    have hw := hWUmem w hp.1; have hw' := hWUmem w' hp'.1
    have hs := hImem s hp.2; have hs' := hImem s' hp'.2
    simp only [hf] at h
    by_cases h1 : w ∈ ω 1 <;> by_cases h1' : w' ∈ ω 1 <;>
      simp only [h1, h1', ↓reduceIte, Prod.mk.injEq] at h
    · rw [h.1, h.2]
    · rw [h.1] at hs; exact absurd hs.1 hw'.2.1
    · rw [← h.1] at hs'; exact absurd hs'.1 hw.2.1
    · rw [h.1, h.2]
  have hImgcard : Img.card = WU.card * I.card := by
    rw [hImg, card_image_of_injOn hinj, card_product]
  have hImgS' : ∀ i ∈ Img, i.1 ∈ S' ∧ i.2 ∈ S' := by
    intro i hi
    obtain ⟨⟨w, s⟩, hp, rfl⟩ := mem_image.1 hi
    obtain ⟨hw, hs⟩ := mem_product.1 hp
    have := hWUmem w hw; have := hImem s hs
    simp only [hf]; split_ifs <;> simp_all
  have hImgU : Img ⊆ U ×ˢ U := by
    intro i hi
    obtain ⟨⟨w, s⟩, hp, rfl⟩ := mem_image.1 hi
    obtain ⟨hw, hs⟩ := mem_product.1 hp
    have hw' := hWUmem w hw; have hs' := hImem s hs
    have hsU : s ∈ U := hsub 0 hs'.1
    simp only [hf]; split_ifs <;> simp [hw'.2.2, hsU]
  have hImgA : Disjoint Img (s107smA η ω) := by
    rw [Finset.disjoint_left]
    intro i hi hA
    obtain ⟨⟨w, s⟩, hp, rfl⟩ := mem_image.1 hi
    obtain ⟨hw, hs⟩ := mem_product.1 hp
    have hw' := hWUmem w hw; have hs' := hImem s hs
    simp only [hf] at hA
    simp only [s107smA, hv, mem_union, mem_product, mem_singleton] at hA
    have hsv : s ≠ v := fun h => n03 s hs'.1 (by rw [hv, h]; simp)
    by_cases h1 : w ∈ ω 1
    · simp only [h1, ↓reduceIte] at hA
      have hwv : w ≠ v := fun h => n13 w h1 (by rw [hv, h]; simp)
      rcases hA with ((⟨-, h⟩ | ⟨-, h⟩) | ⟨-, h⟩) | h
      · exact hw'.2.1 h
      · exact n12 w h1 h
      · exact hwv h
      · cases η <;> simp_all
    · simp only [h1, ↓reduceIte] at hA
      rcases hA with ((⟨h, -⟩ | ⟨-, h⟩) | ⟨-, h⟩) | h
      · have h' : w ∈ ω 0 := by simpa [h1] using h
        exact hw'.2.1 h'
      · exact n02 s hs'.1 h
      · exact hsv h
      · cases η <;> simp_all
  -- the arrows between an outside point of `S'` and the support
  set SU := S' ∩ U with hSU
  set Du : Fin n → Finset (Fin n × Fin n) := fun u =>
    if u ∈ Wo then SU ×ˢ {u} ∪ {u} ×ˢ SU else ∅ with hDu
  have hWomem : ∀ u ∈ Wo, u ∈ S' ∧ u ∉ ω 0 ∧ u ∉ U := fun u hu => by
    simp only [hWo, hW, mem_filter, mem_sdiff] at hu; exact ⟨hu.1.1, hu.1.2, hu.2⟩
  have hDuK : ∀ u ∉ U, Du u ⊆ s062KK U u := by
    intro u _ i hi
    simp only [hDu] at hi
    split_ifs at hi with h
    · unfold s062KK
      rcases mem_union.1 hi with hi | hi
      · exact mem_union_right _ (product_subset_product inter_subset_right subset_rfl hi)
      · exact mem_union_left _ (product_subset_product subset_rfl inter_subset_right hi)
    · simp at hi
  have hSUcard : SU.card = I.card + WU.card := by
    have e : SU = I ∪ WU := by
      ext u
      simp only [hSU, hI, hWU, hW, mem_inter, mem_union, mem_filter, mem_sdiff]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases h0 : u ∈ ω 0
        · exact Or.inl ⟨h0, h1⟩
        · exact Or.inr ⟨⟨h1, h0⟩, h2⟩
      · rintro (⟨h0, h1⟩ | ⟨⟨h1, -⟩, h2⟩)
        · exact ⟨h1, hsub 0 h0⟩
        · exact ⟨h1, h2⟩
    rw [e, card_union_of_disjoint]
    rw [Finset.disjoint_left]
    intro u h1 h2
    exact (hWUmem u h2).2.1 (hImem u h1).1
  have hDucard : ∀ u ∈ Wo, (Du u).card = 2 * (I.card + WU.card) := by
    intro u hu
    have huU := (hWomem u hu).2.2
    simp only [hDu, hu, ↓reduceIte]
    rw [card_union_of_disjoint, card_product, card_product, card_singleton, hSUcard]
    · ring
    · rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      simp only [mem_product, mem_singleton] at h1 h2
      exact huU (h2.1 ▸ (mem_inter.1 h1.1).2)
  set β : ℝ := (1 / 2 : ℝ) ^ (2 * (I.card + WU.card)) with hβ
  have hb : ∀ u ∉ U, pr (1 / 2) (fun x => s139smOut ζ η ω u x ∧
      ∀ i ∈ Du u, x i = (fun _ => false) i) ≤ if u ∈ Wo then β else e0 := by
    intro u hu
    by_cases h : u ∈ Wo
    · simp only [h, ↓reduceIte]
      refine (pr_mono hp hp1 fun x hx => hx.2).trans (le_of_eq ?_)
      rw [s107sm_pr_eq, hDucard u h]
    · simp only [h, ↓reduceIte]
      exact le_of_eq ((pr_congr fun x => by simp [hDu, h]).trans (s139sm_pr_out ζ η hω hu))
  -- the outside product
  have hWosub : Wo ⊆ univ \ U := fun u hu => mem_sdiff.2 ⟨mem_univ _, (hWomem u hu).2.2⟩
  have hfilt : (univ \ U).filter (· ∈ Wo) = Wo := by
    ext u; simp only [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hWosub h, h⟩⟩
  have hcardo : ((univ \ U).filter (· ∉ Wo)).card = (n - (k + c + e + 1)) - Wo.card := by
    have := card_filter_add_card_filter_not (s := univ \ U) (· ∈ Wo)
    rw [hfilt, s107sm_card_out hω] at this
    omega
  have hWole : Wo.card ≤ n - (k + c + e + 1) := by
    rw [← s107sm_card_out hω]; exact card_le_card hWosub
  have hB : ∏ u ∈ univ \ U, (if u ∈ Wo then β else e0) ≤
      e0 ^ (n - (k + c + e + 1)) * (β ^ Wo.card / e0 ^ Wo.card) := by
    rw [Finset.prod_ite, hfilt, Finset.prod_const, Finset.prod_const, hcardo,
      pow_sub₀ _ he0p.ne' hWole]
    field_simp
    rfl
  have key := s139sm_pr_dom (b₁ := b₁) (b₂ := b₂) (ℓ := ℓ) (ζ := ζ) hω hι Img hImgU hImgA Du
    (fun _ => false) hDuK (Wo ×ˢ Wo) (fun i hi => ⟨(hWomem _ (mem_product.1 hi).1).2.2,
      (hWomem _ (mem_product.1 hi).2).2.2⟩) _ hb (by positivity) hB
  refine le_trans (pr_mono hp hp1 fun x hx => ?_) (key.trans ?_)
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
  have hWcard : W.card = WU.card + Wo.card := (card_filter_add_card_filter_not _).symm
  have hprod : ∏ u ∈ W, s107ψ U I.card W.card e0 u =
      ((1 / 2 : ℝ) ^ I.card) ^ WU.card * ((1 / 2 : ℝ) ^ (2 * I.card + W.card) / e0) ^ Wo.card := by
    unfold s107ψ
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  rw [hprod, hImgcard]
  calc (1 / 2 : ℝ) ^ (WU.card * I.card) * (β ^ Wo.card / e0 ^ Wo.card) *
        (1 / 2 : ℝ) ^ (Wo ×ˢ Wo).card
      = (1 / 2 : ℝ) ^ (WU.card * I.card + 2 * (I.card + WU.card) * Wo.card +
          Wo.card * Wo.card) / e0 ^ Wo.card := by
        rw [hβ, card_product, ← pow_mul, pow_add, pow_add]; ring
    _ ≤ (1 / 2 : ℝ) ^ (I.card * WU.card + (2 * I.card + W.card) * Wo.card) / e0 ^ Wo.card := by
        refine div_le_div_of_nonneg_right (pow_le_pow_of_le_one hp hp1 ?_) (by positivity)
        rw [hWcard]
        nlinarith
    _ = _ := by
        rw [div_pow ((1 / 2 : ℝ) ^ (2 * I.card + W.card)) e0, ← pow_mul, ← pow_mul, pow_add]
        ring

end Dom

/-- **The close pairs**: `∑_{ω', |S ∩ S'| ≥ i₀} Pr(H⁺_ω ∧ H⁺_ω') ≤ Pr(H⁺_ω) Cl`. -/
theorem s139sm_close {b₁ b₂ ℓ ζ η : Bool} {k c e : ℕ} {ω : Fin 4 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s107smS k c e)) (hι : 0 < s107smι k c e) (hk : 1 ≤ k) (hc : 1 ≤ c)
    (he : 1 ≤ e) (i₀ : ℕ) :
    ∑ ω' ∈ (s062Cfg n (s107smS k c e)).filter (fun ω' => i₀ ≤ (ω 0 ∩ ω' 0).card),
        pr (1 / 2 : ℝ) (fun x => s139smGood b₁ b₂ ℓ ζ η ω x ∧ s139smGood b₁ b₂ ℓ ζ η ω' x) ≤
      pr (1 / 2 : ℝ) (s139smGood b₁ b₂ ℓ ζ η ω) * s107Cl η n k c e i₀ := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  obtain ⟨h0, -, -, ⟨v, hv⟩, -⟩ := s107sm_cfg hω
  set G := s139smGood b₁ b₂ ℓ ζ η (n := n) with hG
  set s := (s062Cfg n (s107smS k c e)).filter (fun ω' => i₀ ≤ (ω 0 ∩ ω' 0).card) with hs
  set tS := ((univ : Finset (Fin n)).powersetCard k).filter (fun S' => i₀ ≤ (ω 0 ∩ S').card)
  set tV := (univ : Finset (Fin n)).powersetCard 1
  set π := pr (1 / 2 : ℝ) (G ω) with hπ
  set U := s062U ω with hUdef
  set e0 := s107smE0 η k c e with he0d
  set ι := s107smι k c e with hιd
  have he0 : 0 < e0 := s107sm_E0_pos η hk hc he
  have hπ0 : 0 ≤ π := pr_nonneg hp hp1 _
  have hmaps : ∀ ω' ∈ s, (ω' 0, ω' 3) ∈ tS ×ˢ tV := by
    intro ω' hω'
    obtain ⟨hω'c, hi⟩ := mem_filter.1 hω'
    obtain ⟨h0', -, -, ⟨v', hv'⟩, -⟩ := s107sm_cfg hω'c
    simp only [tS, tV, mem_product, mem_filter, mem_powersetCard, subset_univ, true_and]
    exact ⟨⟨h0', hi⟩, by rw [hv']; simp⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_product]
  -- each fibre
  have hfib : ∀ S' ∈ tS, ∀ V' ∈ tV,
      ∑ ω' ∈ s with (ω' 0, ω' 3) = (S', V'), pr (1 / 2 : ℝ) (fun x => G ω x ∧ G ω' x) ≤
        pr (1 / 2 : ℝ) (fun x => G ω x ∧ s107smDom b₂ ω S' V' x) := by
    intro S' _ V' hV'
    have e : ∀ ω' ∈ s.filter (fun ω' => (ω' 0, ω' 3) = (S', V')),
        pr (1 / 2 : ℝ) (fun x => G ω x ∧ G ω' x) =
          pr (1 / 2 : ℝ) (fun x => G ω x ∧ (G ω x ∧ G ω' x)) := fun ω' _ =>
      pr_congr fun x => by tauto
    rw [Finset.sum_congr rfl e]
    refine s062_sum_uniq hp hp1 _ (G ω) (s107smDom b₂ ω S' V')
      (fun ω' x => G ω x ∧ G ω' x) ?_ ?_
    · intro x j hj j' hj' hb hb'
      obtain ⟨hj1, hj2⟩ := mem_filter.1 hj
      obtain ⟨hj1', hj2'⟩ := mem_filter.1 hj'
      simp only [Prod.mk.injEq] at hj2 hj2'
      exact s139sm_uniq (mem_filter.1 hj1).1 (mem_filter.1 hj1').1 hb.2 hb'.2
        (hj2.1.trans hj2'.1.symm) (hj2.2.trans hj2'.2.symm)
    · intro x j hj hb
      obtain ⟨hj1, hj2⟩ := mem_filter.1 hj
      simp only [Prod.mk.injEq] at hj2
      have hjc := (mem_filter.1 hj1).1
      obtain ⟨-, -, -, ⟨v', hv'⟩, -⟩ := s107sm_cfg hjc
      unfold s107smDom
      by_cases hS : S' = ω 0
      · simp only [hS, ↓reduceIte]
        by_cases hVU : V' ⊆ U
        · simp only [hUdef] at hVU
          simp only [hVU, ↓reduceIte]
        · simp only [hUdef] at hVU
          simp only [hVU, ↓reduceIte]
          have e0' : j 0 = ω 0 := hj2.1.trans hS
          have e1 : j 1 = ω 1 := by
            rw [s139sm_class_eq hjc hb.2, s139sm_class_eq hω hb.1, e0']
          intro w hw u hu
          rw [← hj2.2, hv', mem_singleton] at hw
          rw [hw]
          obtain ⟨-, -, g3, -⟩ := hb.2 v' (by rw [hv']; simp)
          exact g3 u (e1 ▸ hu)
      · simp only [hS, ↓reduceIte]
        rw [← hj2.1]; exact s139sm_ind hjc hb.2
  -- the bound for each `(S', V')`
  have hbound : ∀ S' ∈ tS, ∀ V' ∈ tV,
      pr (1 / 2 : ℝ) (fun x => G ω x ∧ s107smDom b₂ ω S' V' x) ≤
        if S' = ω 0 then (if V' ⊆ U then π else π * ((1 / 2 : ℝ) ^ c / ι))
          else π * ((∏ u ∈ S' \ ω 0, s107ψ U (ω 0 ∩ S').card (S' \ ω 0).card e0 u) / ι) := by
    intro S' _ V' hV'
    unfold s107smDom
    by_cases hS : S' = ω 0
    · simp only [hS, ↓reduceIte]
      by_cases hVU : V' ⊆ U
      · have hVU' : V' ⊆ s062U ω := hVU
        simp only [hVU, hVU', ↓reduceIte]
        exact le_of_eq (pr_congr fun x => by simp)
      · have hVU' : ¬ V' ⊆ s062U ω := hVU
        simp only [hVU, hVU', ↓reduceIte]
        obtain ⟨v', rfl⟩ := card_eq_one.1 (mem_powersetCard.1 hV').2
        have hv'U : v' ∉ U := fun h => hVU (singleton_subset_iff.2 h)
        refine le_trans (le_of_eq (pr_congr fun x => ?_)) (s139sm_pr_other_anchor hω hι hv'U)
        simp [hG]
    · simp only [hS, ↓reduceIte]
      exact s139sm_pr_ind hω hι hk hc he S'
  have htV : tV.card = n := by simp [tV, card_powersetCard]
  have hUc : U.card = k + c + e + 1 := s107sm_card_U hω
  -- summing
  calc ∑ S' ∈ tS, ∑ V' ∈ tV, ∑ ω' ∈ s with (ω' 0, ω' 3) = (S', V'),
        pr (1 / 2 : ℝ) (fun x => G ω x ∧ G ω' x)
      ≤ ∑ S' ∈ tS, ∑ V' ∈ tV, (if S' = ω 0 then
          (if V' ⊆ U then π else π * ((1 / 2 : ℝ) ^ c / ι))
          else π * ((∏ u ∈ S' \ ω 0, s107ψ U (ω 0 ∩ S').card (S' \ ω 0).card e0 u) / ι)) :=
        Finset.sum_le_sum fun S' hS' => Finset.sum_le_sum fun V' hV' =>
          (hfib S' hS' V' hV').trans (hbound S' hS' V' hV')
    _ = ∑ S' ∈ tS.filter (· = ω 0), ∑ V' ∈ tV,
          (if V' ⊆ U then π else π * ((1 / 2 : ℝ) ^ c / ι)) +
        ∑ S' ∈ tS.filter (fun S' => ¬ S' = ω 0), ∑ _V' ∈ tV,
          π * ((∏ u ∈ S' \ ω 0, s107ψ U (ω 0 ∩ S').card (S' \ ω 0).card e0 u) / ι) := by
        rw [← Finset.sum_filter_add_sum_filter_not tS (· = ω 0)]
        congr 1
        · exact Finset.sum_congr rfl fun S' hS' => by
            rw [(mem_filter.1 hS').2]; simp
        · exact Finset.sum_congr rfl fun S' hS' => by
            simp [(mem_filter.1 hS').2]
    _ ≤ π * (((k + c + e + 1 : ℕ) : ℝ) + n * ((1 / 2 : ℝ) ^ c / ι)) +
        π * (n / ι * ∑ m ∈ (Icc 1 k).filter (fun m => i₀ ≤ k - m), s107ρ η n k c e m ^ m) := by
        gcongr
        · -- the seed `S`
          have hsub : tS.filter (· = ω 0) ⊆ {ω 0} := fun S' hS' =>
            mem_singleton.2 (mem_filter.1 hS').2
          have hx0 : 0 ≤ π * ((1 / 2 : ℝ) ^ c / ι) := by positivity
          have hnn : ∀ S' ∈ ({ω 0} : Finset (Finset (Fin n))), S' ∉ tS.filter (· = ω 0) →
              0 ≤ ∑ V' ∈ tV, (if V' ⊆ U then π else π * ((1 / 2 : ℝ) ^ c / ι)) :=
            fun _ _ _ => Finset.sum_nonneg fun V' _ => by split_ifs <;> positivity
          refine (Finset.sum_le_sum_of_subset_of_nonneg hsub hnn).trans ?_
          rw [Finset.sum_singleton]
          have hcnt : (tV.filter (· ⊆ U)).card ≤ k + c + e + 1 := by
            rw [← hUc]
            calc (tV.filter (· ⊆ U)).card ≤ (U.powersetCard 1).card := by
                  refine card_le_card fun V' hV' => ?_
                  obtain ⟨h1, h2⟩ := mem_filter.1 hV'
                  exact mem_powersetCard.2 ⟨h2, (mem_powersetCard.1 h1).2⟩
              _ = U.card := by rw [card_powersetCard, Nat.choose_one_right]
          calc ∑ V' ∈ tV, (if V' ⊆ U then π else π * ((1 / 2 : ℝ) ^ c / ι))
              ≤ ∑ V' ∈ tV, ((if V' ⊆ U then π else 0) + π * ((1 / 2 : ℝ) ^ c / ι)) :=
                Finset.sum_le_sum fun V' _ => by split_ifs <;> linarith
            _ = (tV.filter (· ⊆ U)).card * π + n * (π * ((1 / 2 : ℝ) ^ c / ι)) := by
                rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
                  htV, nsmul_eq_mul, nsmul_eq_mul]
            _ ≤ ((k + c + e + 1 : ℕ) : ℝ) * π + n * (π * ((1 / 2 : ℝ) ^ c / ι)) := by
                gcongr
            _ = _ := by ring
        · -- the other seeds
          rw [Finset.sum_congr rfl fun S' _ => by rw [Finset.sum_const, htV, nsmul_eq_mul]]
          have hF : tS.filter (fun S' => ¬ S' = ω 0) =
              ((univ : Finset (Fin n)).powersetCard k).filter
              (fun S' => S' ≠ ω 0 ∧ i₀ ≤ (ω 0 ∩ S').card) := by
            rw [Finset.filter_filter]; congr 1; ext S'; tauto
          rw [hF]
          have := s107sm_sum_cost η (n := n) h0 hUc i₀ he0
          have e : ∑ S' ∈ ((univ : Finset (Fin n)).powersetCard k).filter
              (fun S' => S' ≠ ω 0 ∧ i₀ ≤ (ω 0 ∩ S').card), (n : ℝ) * (π * ((∏ u ∈ S' \ ω 0,
                s107ψ U (ω 0 ∩ S').card (S' \ ω 0).card e0 u) / ι)) =
              π * (n / ι * ∑ S' ∈ ((univ : Finset (Fin n)).powersetCard k).filter
                (fun S' => S' ≠ ω 0 ∧ i₀ ≤ (ω 0 ∩ S').card),
                ∏ u ∈ S' \ ω 0, s107ψ U (ω 0 ∩ S').card (S' \ ω 0).card e0 u) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun S' _ => by ring
          rw [e]
          have hι0 : 0 ≤ (n : ℝ) / ι := by positivity
          gcongr
    _ = π * s107Cl η n k c e i₀ := by unfold s107Cl; ring


end Modal.Random
