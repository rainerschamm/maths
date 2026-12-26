import Maths.Statements.S165Base
import Maths.Statements.S140

/-!
# S165 (Corollary 165 = Corollary 7.48), the rows 140 and 142 (class L)

**Statement (these rows).** Let `p = 1/2` and `r ≥ 0`. If `ℱ` satisfies the hypotheses of
Theorem 142 ((E1)–(E3) and (D) or (T), `S142Hyp`) or of Theorem 140 ((J1)–(J5), `S140Hyp`), then
`ℱ^{+r}` (`s081Plus RF r`) is present.

**Proof (the book's route, class L).** The partition of the Lean proof of Theorem 142
(`s142_partition`, map `s142map`) has `P_y = {v}`, `P_s = S`, `P_{c₁} = C₁`, `P_{c₂} = C₂`, and
sends a point outside `S ∪ C₁ ∪ C₂ ∪ {v}` to `x` iff it has an arrow to `v`. So its central
cluster contains `Pre^*({v}) \ X` with `X = S ∪ C₁ ∪ C₂`, `|X| < k + 2c + 1 ≤ 4L`
(`s142_sizes`). Lemma 163 (`S163`, `a = 1`, `κ = 1/(8(r+1))`) gives `ℱ^{+r}` present. The second
moment is the verified `S142_count`, unchanged. Theorem 140 is a case of Theorem 142 in Lean
(`S140Hyp.toS142Hyp`), as there; the book proves it directly with the same partition shape
(`P_y = {v}`, `S, C, R`, `A = Pre(v) \ T`).

* `s165_142_partition`: `s142_partition` with the map exposed (a copy of its proof, ending in
  `s165_pm_of_clusters` instead of `s059_mapsOnto`).
* `s165_142_plus_of`: the reduction `s142_present_of` for `ℱ^{+r}`, through `S163`.
* `S165_142`, `S165_140`: the rows.

**Not formalised.** Nothing for these rows (the book's `|T| ≤ 3L + 5`, resp. `< 3L + 6`, is
replaced by the Lean sizes `k + 2c + 1 ≤ 4L`).

Verified (AI session, 26 December 2026), not reviewed by a person.
-/

namespace Modal.Random

open Finset Filter Topology

section Partition

variable {X : Type*} {RF : X → X → Prop} {x y h s c₁ c₂ : X} {n : ℕ}

theorem s165_142_partition (H : S142Base RF x y h s c₁ c₂) {P : S142Par}
    (hF : S142Fits RF y s c₁ c₂ P)
    (hw₁ : P.r₁ = false → P.b₁ = true) (hw₂ : P.r₂ = false → P.b₂ = true) {k c : ℕ}
    (hk : 1 ≤ k) (hc : 1 ≤ c) {v : Fin n} {S C₁ C₂ : Finset (Fin n)}
    (hω : s142Cfg k c v S C₁ C₂) {xs : Fin n × Fin n → Bool}
    (hG : s142Good P v S C₁ C₂ xs) (hE : s064Ev (k + 2 * c + 1) xs) :
    Function.Surjective (s142map x y h s c₁ c₂ S C₁ C₂ v xs) ∧
      IsPMorphism (fun u w : Fin n => xs (u, w) = true) RF
        (s142map x y h s c₁ c₂ S C₁ C₂ v xs) := by
  classical
  obtain ⟨hyh, hys, hyc, hyz, hhs, hhc, hhz, hsc, hsz, hcz, hxy, hxh, hxs, hxc, hxz⟩ :=
    H.distinct
  have := hyh.symm; have := hys.symm; have := hyc.symm; have := hyz.symm; have := hhs.symm
  have := hhc.symm; have := hhz.symm; have := hsc.symm; have := hsz.symm; have := hcz.symm
  have := hxy.symm; have := hxh.symm; have := hxs.symm; have := hxc.symm; have := hxz.symm
  obtain ⟨hS, hC₁, hC₂, hvS, hvC₁, hvC₂, dSC₁, dSC₂, dC₁C₂⟩ := hω
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11⟩ := hG
  have hTc : (S ∪ C₁ ∪ C₂).card < k + 2 * c + 1 := by
    have := card_union_le (S ∪ C₁) C₂
    have := card_union_le S C₁
    omega
  set f := s142map x y h s c₁ c₂ S C₁ C₂ v xs with hfdef
  have fv : f v = y := by simp [f, s142map]
  have fS : ∀ u ∈ S, f u = s := fun u hu => by
    have : u ≠ v := fun e => hvS (e ▸ hu)
    simp [f, s142map, this, hu]
  have fC₁ : ∀ u ∈ C₁, f u = c₁ := fun u hu => by
    have : u ≠ v := fun e => hvC₁ (e ▸ hu)
    have : u ∉ S := fun h' => Finset.disjoint_left.1 dSC₁ h' hu
    simp [f, s142map, *]
  have fC₂ : ∀ u ∈ C₂, f u = c₂ := fun u hu => by
    have : u ≠ v := fun e => hvC₂ (e ▸ hu)
    have : u ∉ S := fun h' => Finset.disjoint_left.1 dSC₂ h' hu
    have : u ∉ C₁ := fun h' => Finset.disjoint_left.1 dC₁C₂ h' hu
    simp [f, s142map, *]
  have fx : ∀ u, u ≠ v → u ∉ S ∪ C₁ ∪ C₂ → xs (u, v) = true → f u = x := fun u h1 h2 h3 => by
    simp only [mem_union, not_or] at h2
    simp [f, s142map, h1, h2.1.1, h2.1.2, h2.2, h3]
  have fh : ∀ u, u ≠ v → u ∉ S ∪ C₁ ∪ C₂ → xs (u, v) = false → f u = h := fun u h1 h2 h3 => by
    simp only [mem_union, not_or] at h2
    simp [f, s142map, h1, h2.1.1, h2.1.2, h2.2, h3]
  have key : ∀ u, (u = v ∧ f u = y) ∨ (u ∈ S ∧ f u = s) ∨ (u ∈ C₁ ∧ f u = c₁) ∨
      (u ∈ C₂ ∧ f u = c₂) ∨ (u ≠ v ∧ u ∉ S ∪ C₁ ∪ C₂ ∧ xs (u, v) = true ∧ f u = x) ∨
      (u ≠ v ∧ u ∉ S ∪ C₁ ∪ C₂ ∧ xs (u, v) = false ∧ f u = h) := by
    intro u
    by_cases h1 : u = v
    · exact Or.inl ⟨h1, h1 ▸ fv⟩
    by_cases h2 : u ∈ S
    · exact Or.inr (Or.inl ⟨h2, fS u h2⟩)
    by_cases h3 : u ∈ C₁
    · exact Or.inr (Or.inr (Or.inl ⟨h3, fC₁ u h3⟩))
    by_cases h4 : u ∈ C₂
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, fC₂ u h4⟩)))
    have h5 : u ∉ S ∪ C₁ ∪ C₂ := by simp [h2, h3, h4]
    cases h6 : xs (u, v)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h5, rfl, fh u h1 h5 h6⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h5, rfl, fx u h1 h5 h6⟩))))
  have iy : ∀ u, f u = y → u = v := fun u hu => by
    rcases key u with ⟨h1, -⟩ | ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, -, -, h2⟩ | ⟨-, -, -, h2⟩
    · exact h1
    all_goals exact absurd (h2.symm.trans hu) ‹_›
  have is : ∀ u, f u = s → u ∈ S := fun u hu => by
    rcases key u with ⟨-, h2⟩ | ⟨h1, -⟩ | ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, -, -, h2⟩ | ⟨-, -, -, h2⟩
    · exact absurd (h2.symm.trans hu) ‹_›
    · exact h1
    all_goals exact absurd (h2.symm.trans hu) ‹_›
  have ic₁ : ∀ u, f u = c₁ → u ∈ C₁ := fun u hu => by
    rcases key u with ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨h1, -⟩ | ⟨-, h2⟩ | ⟨-, -, -, h2⟩ | ⟨-, -, -, h2⟩
    · exact absurd (h2.symm.trans hu) ‹_›
    · exact absurd (h2.symm.trans hu) ‹_›
    · exact h1
    all_goals exact absurd (h2.symm.trans hu) ‹_›
  have ic₂ : ∀ u, f u = c₂ → u ∈ C₂ := fun u hu => by
    rcases key u with ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨h1, -⟩ | ⟨-, -, -, h2⟩ | ⟨-, -, -, h2⟩
    · exact absurd (h2.symm.trans hu) ‹_›
    · exact absurd (h2.symm.trans hu) ‹_›
    · exact absurd (h2.symm.trans hu) ‹_›
    · exact h1
    all_goals exact absurd (h2.symm.trans hu) ‹_›
  have ih : ∀ u, f u = h → xs (u, v) = false := fun u hu => by
    rcases key u with ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, -, -, h2⟩ | ⟨-, -, h1, -⟩
    · exact absurd (h2.symm.trans hu) ‹_›
    · exact absurd (h2.symm.trans hu) ‹_›
    · exact absurd (h2.symm.trans hu) ‹_›
    · exact absurd (h2.symm.trans hu) ‹_›
    · exact absurd (h2.symm.trans hu) ‹_›
    · exact h1
  have hsuccx : ∀ w, ∃ u, f u = x ∧ xs (w, u) = true := by
    intro w
    obtain ⟨u, hu, huT⟩ := s064_exists_out (hE v w).1 hTc
    simp only [mem_filter, mem_univ, true_and] at hu
    exact ⟨u, fx u hu.1 huT hu.2.2, hu.2.1⟩
  have hsucch : ∀ w, ∃ u, f u = h ∧ xs (w, u) = true := by
    intro w
    obtain ⟨u, hu, huT⟩ := s064_exists_out (hE v w).2 hTc
    simp only [mem_filter, mem_univ, true_and] at hu
    exact ⟨u, fh u hu.1 huT hu.2.2, hu.2.1⟩
  have bfalse : ∀ {β : Bool} {a b : X}, ¬ RF a b → (RF a b ↔ β = true) → β = false :=
    fun {β} _ _ hab hβ => by
      cases hβ' : β
      · rfl
      · exact absurd (hβ.2 hβ') hab
  refine s165_pm_of_clusters RF xs f (fun t => univ.filter fun u => f u = t)
    (fun u t => by simp) ?_ ?_ ?_
  · -- nonempty clusters
    intro t
    rcases H.points t with rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨u, hu, -⟩ := hsuccx v
      exact ⟨u, by simp [hu]⟩
    · exact ⟨v, by simp [fv]⟩
    · obtain ⟨u, hu, -⟩ := hsucch v
      exact ⟨u, by simp [hu]⟩
    · obtain ⟨u, hu⟩ := card_pos.1 (by rw [hS]; omega : 0 < S.card)
      exact ⟨u, by simp [fS u hu]⟩
    · obtain ⟨u, hu⟩ := card_pos.1 (by rw [hC₁]; omega : 0 < C₁.card)
      exact ⟨u, by simp [fC₁ u hu]⟩
    · obtain ⟨u, hu⟩ := card_pos.1 (by rw [hC₂]; omega : 0 < C₂.card)
      exact ⟨u, by simp [fC₂ u hu]⟩
  · -- no arrows where the frame has none
    intro a b hab u hu w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hw
    rcases s142_noArrow H hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [iy w hw]; exact ih u hu
    · exact g1 u (mem_union_left _ (mem_union_left _ (is u hu))) w (is w hw)
    · exact g1 u (mem_union_left _ (mem_union_right _ (ic₁ u hu))) w (is w hw)
    · exact g1 u (mem_union_right _ (ic₂ u hu)) w (is w hw)
    · rw [iy u hu]; exact g2 (bfalse hab hF.ys) w (is w hw)
    · rw [iy w hw, g3 u (is u hu)]; exact bfalse hab hF.sy
    · rw [iy w hw, g4 u (ic₁ u hu)]; exact bfalse hab hF.a₁
    · rw [iy w hw, g5 u (ic₂ u hu)]; exact bfalse hab hF.a₂
    · have hb := bfalse hab hF.b₁
      have hr : P.r₁ = true := by
        cases hr : P.r₁
        · rw [hw₁ hr] at hb; exact absurd hb (by decide)
        · rfl
      rw [iy u hu, g6 hr w (ic₁ w hw), hb]
    · have hb := bfalse hab hF.b₂
      have hr : P.r₂ = true := by
        cases hr : P.r₂
        · rw [hw₂ hr] at hb; exact absurd hb (by decide)
        · rfl
      rw [iy u hu, g7 hr w (ic₂ w hw), hb]
    · rw [iy u hu, iy w hw, g8]; exact bfalse hab hF.ly
  · -- arrows where the frame has them
    intro a t hat u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    subst hu
    rcases H.points t with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hsuccx u
    · -- `t = y`
      refine ⟨v, fv, ?_⟩
      rcases key u with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨-, -, h3, -⟩ |
        ⟨-, -, -, h2⟩
      · rw [h2] at hat; rw [h1, g8]; exact hF.ly.1 hat
      · rw [h2] at hat; rw [g3 u h1]; exact hF.sy.1 hat
      · rw [h2] at hat; rw [g4 u h1]; exact hF.a₁.1 hat
      · rw [h2] at hat; rw [g5 u h1]; exact hF.a₂.1 hat
      · exact h3
      · rw [h2] at hat; exact absurd hat H.e1.2.2.2.1
    · exact hsucch u
    · -- `t = s`: only `x`, `h` and possibly `y` see `s`
      have huT : u ∉ S ∪ C₁ ∪ C₂ := by
        intro huT
        rcases mem_union.1 huT with huT | hC'
        · rcases mem_union.1 huT with hS' | hC'
          · rw [fS u hS'] at hat; exact H.e2.1 hat
          · rw [fC₁ u hC'] at hat; exact H.e2.2.1 hat
        · rw [fC₂ u hC'] at hat; exact H.e2.2.2.1 hat
      have hv : u ≠ v ∨ P.ys = true := by
        by_cases huv : u = v
        · right; rw [huv, fv] at hat; exact hF.ys.1 hat
        · exact Or.inl huv
      obtain ⟨w, hw, hx⟩ := g9 u huT hv
      exact ⟨w, fS w hw, hx⟩
    · -- `t = c₁`
      by_cases huv : u = v
      · rw [huv, fv] at hat
        have hb := hF.b₁.1 hat
        cases hr : P.r₁
        · obtain ⟨w, hw, hx⟩ := g10 u (Or.inr ⟨hb, hr⟩)
          exact ⟨w, fC₁ w hw, hx⟩
        · obtain ⟨w, hw⟩ := card_pos.1 (by rw [hC₁]; omega : 0 < C₁.card)
          refine ⟨w, fC₁ w hw, ?_⟩
          rw [huv, g6 hr w hw, hb]
      · obtain ⟨w, hw, hx⟩ := g10 u (Or.inl huv)
        exact ⟨w, fC₁ w hw, hx⟩
    · -- `t = c₂`
      by_cases huv : u = v
      · rw [huv, fv] at hat
        have hb := hF.b₂.1 hat
        cases hr : P.r₂
        · obtain ⟨w, hw, hx⟩ := g11 u (Or.inr ⟨hb, hr⟩)
          exact ⟨w, fC₂ w hw, hx⟩
        · obtain ⟨w, hw⟩ := card_pos.1 (by rw [hC₂]; omega : 0 < C₂.card)
          refine ⟨w, fC₂ w hw, ?_⟩
          rw [huv, g7 hr w hw, hb]
      · obtain ⟨w, hw, hx⟩ := g11 u (Or.inl huv)
        exact ⟨w, fC₂ w hw, hx⟩

end Partition

section Reduction

variable {X : Type*} {RF : X → X → Prop} {x y h s c₁ c₂ : X}

/-- **The reduction for `ℱ^{+r}`** (Lemma 163 on the partition of Theorem 142). -/
theorem s165_142_plus_of (H : S142Base RF x y h s c₁ c₂) {P : S142Par}
    (hF : S142Fits RF y s c₁ c₂ P) (hw₁ : P.r₁ = false → P.b₁ = true)
    (hw₂ : P.r₂ = false → P.b₂ = true) (K C : ℕ → ℕ)
    (hsz : ∀ᶠ n : ℕ in atTop, 1 ≤ K n ∧ 1 ≤ C n ∧
      ((K n + 2 * C n + 1 : ℕ) : ℝ) ≤ 4 * s059L n)
    (hW : Tendsto (fun n => pr (1 / 2) (fun xs : Fin n × Fin n → Bool =>
      s142W0 P (K n) (C n) xs)) atTop (𝓝 0)) (r : ℕ) :
    Modal.Present (1 / 2) (Modal.s081Plus RF r) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set κ : ℝ := (1 / 2 : ℝ) ^ (1 + 1) / (2 * (r + 1)) with hκ
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hEv : Tendsto (fun n => pr (1 / 2) (fun xs : Fin n × Fin n → Bool =>
      ¬ s064Ev (K n + 2 * C n + 1) xs)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (s064_notEv_tendsto (fun n => K n + 2 * C n + 1) (by
        filter_upwards [hsz] with n hs; exact hs.2.2))
      (Eventually.of_forall fun n => pr_nonneg hp hp1 _) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact s064_pr_not_Ev hn _
  let Good : (n : ℕ) → (Fin n × Fin n → Bool) → Prop := fun n xs =>
    ∃ f : Fin n → X, Function.Surjective f ∧
      IsPMorphism (fun u v : Fin n => xs (u, v) = true) RF f ∧
      ∃ V Y : Finset (Fin n), V.card ≤ 1 ∧ (Y.card : ℝ) ≤ κ * n ∧
        ∀ z', z' ∉ V → (∀ v ∈ V, xs (z', v) = true) → z' ∉ Y → f z' = x
  have hbound : ∀ᶠ n : ℕ in atTop,
      pr (1 / 2) (fun xs : Fin n × Fin n → Bool => ¬ Good n xs) ≤
      pr (1 / 2) (fun xs : Fin n × Fin n → Bool => s142W0 P (K n) (C n) xs) +
        pr (1 / 2) (fun xs : Fin n × Fin n → Bool => ¬ s064Ev (K n + 2 * C n + 1) xs) := by
    filter_upwards [hsz, s165_L_pow_le 1 4 hκ0] with n hs hLn
    refine (pr_mono hp hp1 fun xs hxs => ?_).trans (pr_or_le hp hp1 _ _)
    by_contra hno
    push Not at hno
    obtain ⟨hW0, hE⟩ := hno
    simp only [s142W0, not_not] at hW0
    obtain ⟨v, S, C₁, C₂, hω, hG⟩ := hW0
    obtain ⟨hsurj, hpm⟩ := s165_142_partition H hF hw₁ hw₂ hs.1 hs.2.1 hω hG hE
    refine hxs ⟨_, hsurj, hpm, {v}, S ∪ C₁ ∪ C₂, by simp, ?_, fun z' hz hzv hzY => ?_⟩
    · obtain ⟨hS, hC₁, hC₂, -⟩ := hω
      have h1 : ((S ∪ C₁ ∪ C₂).card : ℝ) ≤ K n + 2 * C n := by
        have := card_union_le (S ∪ C₁) C₂
        have := card_union_le S C₁
        have h2 : (S ∪ C₁ ∪ C₂).card ≤ K n + 2 * C n := by omega
        exact_mod_cast h2
      have h3 : ((K n + 2 * C n + 1 : ℕ) : ℝ) ≤ 4 * s059L n := hs.2.2
      push_cast at h3
      simp only [pow_one] at hLn
      linarith
    · have hzv' : z' ≠ v := by simpa using hz
      have hx : xs (z', v) = true := hzv v (mem_singleton_self v)
      simp only [mem_union, not_or] at hzY
      simp [s142map, hzv', hzY.1.1, hzY.1.2, hzY.2, hx]
  have hnot : Tendsto (fun n => pr (1 / 2) (fun xs : Fin n × Fin n → Bool => ¬ Good n xs))
      atTop (𝓝 0) := by
    have hlim := hW.add hEv
    rw [add_zero] at hlim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun n => pr_nonneg hp hp1 _) hbound
  refine Modal.S163 (by norm_num) hp1 H.central r 1 ?_
  have e : ∀ n, prob (1 / 2) (fun E : Config n => ∃ f : Fin n → X,
      Function.Surjective f ∧ IsPMorphism (rel E) RF f ∧ ∃ V Y : Finset (Fin n), V.card ≤ 1 ∧
        (Y.card : ℝ) ≤ (1 / 2 : ℝ) ^ (1 + 1) / (2 * (r + 1)) * n ∧
        ∀ z', z' ∉ V → (∀ v ∈ V, E z' v = true) → z' ∉ Y → f z' = x) =
      1 - pr (1 / 2) (fun xs : Fin n × Fin n → Bool => ¬ Good n xs) := by
    intro n
    rw [prob_eq_pr]
    have := pr_add_not (p := (1 / 2 : ℝ)) (fun xs : Fin n × Fin n → Bool => Good n xs)
    change pr (1 / 2) (fun xs : Fin n × Fin n → Bool => Good n xs) = _
    linarith
  simp only [e]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hnot

end Reduction

/-- **Corollary 165, row 142** (class L): a frame with the hypotheses of Theorem 142 and `r`
further complete points is present at `p = 1/2`. -/
theorem S165_142 {X : Type*} {RF : X → X → Prop} {x y h s c₁ c₂ : X}
    (H : S142Hyp RF x y h s c₁ c₂) (r : ℕ) : Modal.Present (1 / 2) (Modal.s081Plus RF r) := by
  classical
  obtain ⟨sy, hsy⟩ : ∃ b : Bool, (RF s y ↔ b = true) := ⟨decide (RF s y), by simp⟩
  obtain ⟨ly, hly⟩ : ∃ b : Bool, (RF y y ↔ b = true) := ⟨decide (RF y y), by simp⟩
  obtain ⟨ys, hys⟩ : ∃ b : Bool, (RF y s ↔ b = true) := ⟨decide (RF y s), by simp⟩
  obtain ⟨a₁, ha₁⟩ : ∃ b : Bool, (RF c₁ y ↔ b = true) := ⟨decide (RF c₁ y), by simp⟩
  obtain ⟨b₁, hb₁⟩ : ∃ b : Bool, (RF y c₁ ↔ b = true) := ⟨decide (RF y c₁), by simp⟩
  obtain ⟨a₂, ha₂⟩ : ∃ b : Bool, (RF c₂ y ↔ b = true) := ⟨decide (RF c₂ y), by simp⟩
  obtain ⟨b₂, hb₂⟩ : ∃ b : Bool, (RF y c₂ ↔ b = true) := ⟨decide (RF y c₂), by simp⟩
  have hcase := H.case
  unfold S142Case at hcase
  rw [hys, ha₁, hb₁, ha₂, hb₂] at hcase
  have hok := s142_parOf_ok sy ly ys a₁ b₁ a₂ b₂ hcase
  have hF : S142Fits RF y s c₁ c₂ (s142ParOf sy ly ys a₁ b₁ a₂ b₂) :=
    ⟨hsy, hly, hys, ha₁, hb₁, ha₂, hb₂⟩
  exact s165_142_plus_of H.base hF hok.1 hok.2.1 s142k s107c s142_sizes (S142_count _ hok) r

/-- **Corollary 165, row 140** (class L): a frame with (J1)–(J5) of Theorem 140 and `r`
further complete points is present at `p = 1/2` (through Theorem 142, as in Lean). -/
theorem S165_140 {X : Type*} {RF : X → X → Prop} {x y h s c z : X}
    (H : S140Hyp RF x y h s c z) (r : ℕ) : Modal.Present (1 / 2) (Modal.s081Plus RF r) :=
  S165_142 H.toS142Hyp r

end Modal.Random
