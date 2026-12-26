import Maths.Statements.S165Base
import Maths.Statements.S139Full

/-!
# S165 (Corollary 165 = Corollary 7.48), the rows 107 and 139 (class L)

**Statement (these rows).** Let `p = 1/2` and `r ≥ 0`. If `ℱ` satisfies the hypotheses of
Theorem 107 ((I1)–(I4), `S107Hyp`) or of Theorem 139 ((I1)–(I3), (I4\*), `S139Hyp`), then
`ℱ^{+r}` (`s081Plus RF r`) is present.

**Proof (the book's route, class L).** The partition of the Lean proof of Theorems 107 and 139
(`s107_partition`, map `s107map`) has `P_y = {v}`, `P_s = S`, `P_c = C`, `P_z = Q`, and sends a
point outside `S ∪ C ∪ Q ∪ {v}` to `x` iff it has an arrow to `v`. So its central cluster
contains `Pre^*({v}) \ X` with `X = S ∪ C ∪ Q`, `|X| < k + c + e + 1 ≤ 4L` (`s107_sizes`).
Lemma 163 (`S163`, `a = 1`, `κ = 1/(8(r+1))`) gives `ℱ^{+r}` present, since `4L ≤ κ n`
eventually. The second moments are the verified `S107_count` and `S139_count`, unchanged.

* `s165_107_partition`: `s107_partition` with the map exposed (a copy of its proof, ending in
  `s165_pm_of_clusters` instead of `s059_mapsOnto`).
* `s165_107_plus_of`: the reduction `s107_present_of` for `ℱ^{+r}`, through `S163`.
* `S165_107`, `S165_139`: the rows.

**Not formalised.** Nothing for these rows (the book's bound `|T ∪ Q| < 5L` is replaced by the
Lean sizes `k + c + e + 1 ≤ 4L`).

Verified (AI session, 26 December 2026), not reviewed by a person.
-/

namespace Modal.Random

open Finset Filter Topology

section Partition

variable {X : Type*} {RF : X → X → Prop} {x y h s c z : X} {n : ℕ}

theorem s165_107_partition (H : S107Base RF x y h s c z) {b₁ b₂ ℓ ζ η : Bool}
    (hb₁ : RF s y ↔ b₁ = true) (hb₂ : RF c y ↔ b₂ = true) (hℓ : RF y y ↔ ℓ = true)
    (hζ : RF z y ↔ ζ = true) (hη : RF y z ↔ η = true) {k c' e : ℕ} (hk : 1 ≤ k)
    (hc : 1 ≤ c') (he : 1 ≤ e) {v : Fin n} {S C Q : Finset (Fin n)}
    (hω : s107Cfg k c' e v S C Q) {xs : Fin n × Fin n → Bool}
    (hG : s107Good b₁ b₂ ℓ ζ η v S C Q xs) (hE : s064Ev (k + c' + e + 1) xs) :
    Function.Surjective (s107map x y h s c z S C Q v xs) ∧
      IsPMorphism (fun u w : Fin n => xs (u, w) = true) RF (s107map x y h s c z S C Q v xs) := by
  classical
  obtain ⟨hyh, hys, hyc, hyz, hhs, hhc, hhz, hsc, hsz, hcz, hxy, hxh, hxs, hxc, hxz⟩ :=
    H.distinct
  have := hyh.symm; have := hys.symm; have := hyc.symm; have := hyz.symm; have := hhs.symm
  have := hhc.symm; have := hhz.symm; have := hsc.symm; have := hsz.symm; have := hcz.symm
  have := hxy.symm; have := hxh.symm; have := hxs.symm; have := hxc.symm; have := hxz.symm
  obtain ⟨hS, hC, hQ, hvS, hvC, hvQ, dSC, dSQ, dCQ⟩ := hω
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, -, g11⟩ := hG
  have hTc : (S ∪ C ∪ Q).card < k + c' + e + 1 := by
    have := card_union_le (S ∪ C) Q
    have := card_union_le S C
    omega
  set f := s107map x y h s c z S C Q v xs with hfdef
  -- the map, forwards
  have fv : f v = y := by simp [f, s107map]
  have fS : ∀ u ∈ S, f u = s := fun u hu => by
    have : u ≠ v := fun e => hvS (e ▸ hu)
    simp [f, s107map, this, hu]
  have fC : ∀ u ∈ C, f u = c := fun u hu => by
    have : u ≠ v := fun e => hvC (e ▸ hu)
    have : u ∉ S := fun h' => Finset.disjoint_left.1 dSC h' hu
    simp [f, s107map, *]
  have fQ : ∀ u ∈ Q, f u = z := fun u hu => by
    have : u ≠ v := fun e => hvQ (e ▸ hu)
    have : u ∉ S := fun h' => Finset.disjoint_left.1 dSQ h' hu
    have : u ∉ C := fun h' => Finset.disjoint_left.1 dCQ h' hu
    simp [f, s107map, *]
  have fx : ∀ u, u ≠ v → u ∉ S ∪ C ∪ Q → xs (u, v) = true → f u = x := fun u h1 h2 h3 => by
    simp only [mem_union, not_or] at h2
    simp [f, s107map, h1, h2.1.1, h2.1.2, h2.2, h3]
  have fh : ∀ u, u ≠ v → u ∉ S ∪ C ∪ Q → xs (u, v) = false → f u = h := fun u h1 h2 h3 => by
    simp only [mem_union, not_or] at h2
    simp [f, s107map, h1, h2.1.1, h2.1.2, h2.2, h3]
  -- the map, backwards
  have key : ∀ u, (u = v ∧ f u = y) ∨ (u ∈ S ∧ f u = s) ∨ (u ∈ C ∧ f u = c) ∨
      (u ∈ Q ∧ f u = z) ∨ (u ≠ v ∧ u ∉ S ∪ C ∪ Q ∧ xs (u, v) = true ∧ f u = x) ∨
      (u ≠ v ∧ u ∉ S ∪ C ∪ Q ∧ xs (u, v) = false ∧ f u = h) := by
    intro u
    by_cases h1 : u = v
    · exact Or.inl ⟨h1, h1 ▸ fv⟩
    by_cases h2 : u ∈ S
    · exact Or.inr (Or.inl ⟨h2, fS u h2⟩)
    by_cases h3 : u ∈ C
    · exact Or.inr (Or.inr (Or.inl ⟨h3, fC u h3⟩))
    by_cases h4 : u ∈ Q
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, fQ u h4⟩)))
    have h5 : u ∉ S ∪ C ∪ Q := by simp [h2, h3, h4]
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
  have ic : ∀ u, f u = c → u ∈ C := fun u hu => by
    rcases key u with ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨h1, -⟩ | ⟨-, h2⟩ | ⟨-, -, -, h2⟩ | ⟨-, -, -, h2⟩
    · exact absurd (h2.symm.trans hu) ‹_›
    · exact absurd (h2.symm.trans hu) ‹_›
    · exact h1
    all_goals exact absurd (h2.symm.trans hu) ‹_›
  have iz : ∀ u, f u = z → u ∈ Q := fun u hu => by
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
  -- successors in the two big clusters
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
    · obtain ⟨u, hu⟩ := card_pos.1 (by rw [hC]; omega : 0 < C.card)
      exact ⟨u, by simp [fC u hu]⟩
    · obtain ⟨u, hu⟩ := card_pos.1 (by rw [hQ]; omega : 0 < Q.card)
      exact ⟨u, by simp [fQ u hu]⟩
  · -- no arrows where the frame has none
    intro a b hab u hu w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hw
    rcases s107_noArrow H hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [iy w hw]; exact ih u hu
    · exact g1 u (mem_union_right _ (ic u hu)) w (is w hw)
    · exact g1 u (mem_union_left _ (is u hu)) w (is w hw)
    · rw [iy w hw, g2 u (is u hu)]; exact bfalse hab hb₁
    · rw [iy w hw, g3 u (ic u hu)]; exact bfalse hab hb₂
    · rw [iy u hu, iy w hw, g4]; exact bfalse hab hℓ
    · exact g8 u (is u hu) w (iz w hw)
    · rw [iy u hu]; exact g9 (bfalse hab hη) w (iz w hw)
    · rw [iy w hw, g7 u (iz u hu)]; exact bfalse hab hζ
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
      · rw [h2] at hat; rw [h1, g4]; exact hℓ.1 hat
      · rw [h2] at hat; rw [g2 u h1]; exact hb₁.1 hat
      · rw [h2] at hat; rw [g3 u h1]; exact hb₂.1 hat
      · rw [h2] at hat; rw [g7 u h1]; exact hζ.1 hat
      · exact h3
      · rw [h2] at hat; exact absurd hat H.i1.2.2.2.1
    · exact hsucch u
    · -- `t = s`: only `x`, `h`, `y`, `z` see `s`
      have huT : u ∉ S ∪ C := by
        intro huT
        rcases mem_union.1 huT with hS' | hC'
        · rw [fS u hS'] at hat
          exact ((H.i2 _ _ (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))).2
            (Or.inr ⟨rfl, rfl⟩)) hat
        · rw [fC u hC'] at hat
          exact ((H.i2 _ _ (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl))).2
            (Or.inl ⟨rfl, rfl⟩)) hat
      obtain ⟨w, hw, hx⟩ := g5 u huT
      exact ⟨w, fS w hw, hx⟩
    · obtain ⟨w, hw, hx⟩ := g6 u
      exact ⟨w, fC w hw, hx⟩
    · -- `t = z`: every point but those of `S` (and `v` if `y ↛ z`)
      have huS : u ∉ S := fun hS' => H.i4.2.1 (by rw [fS u hS'] at hat; exact hat)
      have hv : u ≠ v ∨ η = true := by
        by_cases huv : u = v
        · right; rw [huv, fv] at hat; exact hη.1 hat
        · exact Or.inl huv
      obtain ⟨w, hw, hx⟩ := g11 u huS hv
      exact ⟨w, fQ w hw, hx⟩

end Partition

section Reduction

variable {X : Type*} {RF : X → X → Prop} {x y h s c z : X}

/-- **The reduction for `ℱ^{+r}`** (Lemma 163 on the partition of Theorems 107 and 139): for
sizes with `1 ≤ k, c, e` and `k + c + e + 1 ≤ 4 log₂ n`, if the probability that no extended
configuration is good tends to `0`, then `ℱ^{+r}` is present. -/
theorem s165_107_plus_of (H : S107Base RF x y h s c z) {b₁ b₂ ℓ ζ η : Bool}
    (hb₁ : RF s y ↔ b₁ = true) (hb₂ : RF c y ↔ b₂ = true) (hℓ : RF y y ↔ ℓ = true)
    (hζ : RF z y ↔ ζ = true) (hη : RF y z ↔ η = true) (K C E : ℕ → ℕ)
    (hsz : ∀ᶠ n : ℕ in atTop, 1 ≤ K n ∧ 1 ≤ C n ∧ 1 ≤ E n ∧
      ((K n + C n + E n + 1 : ℕ) : ℝ) ≤ 4 * s059L n)
    (hW : Tendsto (fun n => pr (1 / 2) (fun xs : Fin n × Fin n → Bool =>
      s107W0 b₁ b₂ ℓ ζ η (K n) (C n) (E n) xs)) atTop (𝓝 0)) (r : ℕ) :
    Modal.Present (1 / 2) (Modal.s081Plus RF r) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set κ : ℝ := (1 / 2 : ℝ) ^ (1 + 1) / (2 * (r + 1)) with hκ
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hEv : Tendsto (fun n => pr (1 / 2) (fun xs : Fin n × Fin n → Bool =>
      ¬ s064Ev (K n + C n + E n + 1) xs)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (s064_notEv_tendsto (fun n => K n + C n + E n + 1) (by
        filter_upwards [hsz] with n hs; exact hs.2.2.2))
      (Eventually.of_forall fun n => pr_nonneg hp hp1 _) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact s064_pr_not_Ev hn _
  -- the event of the hypothesis of `S163`
  let Good : (n : ℕ) → (Fin n × Fin n → Bool) → Prop := fun n xs =>
    ∃ f : Fin n → X, Function.Surjective f ∧
      IsPMorphism (fun u v : Fin n => xs (u, v) = true) RF f ∧
      ∃ V Y : Finset (Fin n), V.card ≤ 1 ∧ (Y.card : ℝ) ≤ κ * n ∧
        ∀ z', z' ∉ V → (∀ v ∈ V, xs (z', v) = true) → z' ∉ Y → f z' = x
  have hbound : ∀ᶠ n : ℕ in atTop,
      pr (1 / 2) (fun xs : Fin n × Fin n → Bool => ¬ Good n xs) ≤
      pr (1 / 2) (fun xs : Fin n × Fin n → Bool => s107W0 b₁ b₂ ℓ ζ η (K n) (C n) (E n) xs) +
        pr (1 / 2) (fun xs : Fin n × Fin n → Bool => ¬ s064Ev (K n + C n + E n + 1) xs) := by
    filter_upwards [hsz, s165_L_pow_le 1 4 hκ0] with n hs hLn
    refine (pr_mono hp hp1 fun xs hxs => ?_).trans (pr_or_le hp hp1 _ _)
    by_contra hno
    push Not at hno
    obtain ⟨hW0, hE⟩ := hno
    simp only [s107W0, not_not] at hW0
    obtain ⟨v, S, C', Q, hω, hG⟩ := hW0
    obtain ⟨hsurj, hpm⟩ := s165_107_partition H hb₁ hb₂ hℓ hζ hη hs.1 hs.2.1 hs.2.2.1 hω hG hE
    refine hxs ⟨_, hsurj, hpm, {v}, S ∪ C' ∪ Q, by simp, ?_, fun z' hz hzv hzY => ?_⟩
    · obtain ⟨hS, hC, hQ, -⟩ := hω
      have h1 : ((S ∪ C' ∪ Q).card : ℝ) ≤ K n + C n + E n := by
        have := card_union_le (S ∪ C') Q
        have := card_union_le S C'
        have h2 : (S ∪ C' ∪ Q).card ≤ K n + C n + E n := by omega
        exact_mod_cast h2
      have h3 : ((K n + C n + E n + 1 : ℕ) : ℝ) ≤ 4 * s059L n := hs.2.2.2
      push_cast at h3
      simp only [pow_one] at hLn
      linarith
    · have hzv' : z' ≠ v := by simpa using hz
      have hx : xs (z', v) = true := hzv v (mem_singleton_self v)
      simp only [mem_union, not_or] at hzY
      simp [s107map, hzv', hzY.1.1, hzY.1.2, hzY.2, hx]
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

/-- **Corollary 165, row 107** (class L): a frame with (I1)–(I4) of Theorem 107 and `r`
further complete points is present at `p = 1/2`. -/
theorem S165_107 {X : Type*} {RF : X → X → Prop} {x y h s c z : X}
    (H : S107Hyp RF x y h s c z) (r : ℕ) : Modal.Present (1 / 2) (Modal.s081Plus RF r) := by
  classical
  obtain ⟨b₁, hb₁⟩ : ∃ b : Bool, (RF s y ↔ b = true) := ⟨decide (RF s y), by simp⟩
  obtain ⟨b₂, hb₂⟩ : ∃ b : Bool, (RF c y ↔ b = true) := ⟨decide (RF c y), by simp⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ b : Bool, (RF y y ↔ b = true) := ⟨decide (RF y y), by simp⟩
  obtain ⟨η, hη⟩ : ∃ b : Bool, (RF y z ↔ b = true) := ⟨decide (RF y z), by simp⟩
  exact s165_107_plus_of H.toS107Base hb₁ hb₂ hℓ (by simp [H.zy]) hη s107k s107c s107e
    s107_sizes (S107_count b₁ b₂ ℓ η) r

/-- **Corollary 165, row 139** (class L): a frame with (I1)–(I3), (I4\*) of Theorem 139 and
`r` further complete points is present at `p = 1/2`. -/
theorem S165_139 {X : Type*} {RF : X → X → Prop} {x y h s c z : X}
    (H : S139Hyp RF x y h s c z) (r : ℕ) : Modal.Present (1 / 2) (Modal.s081Plus RF r) := by
  classical
  obtain ⟨b₁, hb₁⟩ : ∃ b : Bool, (RF s y ↔ b = true) := ⟨decide (RF s y), by simp⟩
  obtain ⟨b₂, hb₂⟩ : ∃ b : Bool, (RF c y ↔ b = true) := ⟨decide (RF c y), by simp⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ b : Bool, (RF y y ↔ b = true) := ⟨decide (RF y y), by simp⟩
  obtain ⟨ζ, hζ⟩ : ∃ b : Bool, (RF z y ↔ b = true) := ⟨decide (RF z y), by simp⟩
  obtain ⟨η, hη⟩ : ∃ b : Bool, (RF y z ↔ b = true) := ⟨decide (RF y z), by simp⟩
  exact s165_107_plus_of H hb₁ hb₂ hℓ hζ hη s107k s107c s107e s107_sizes
    (S139_count b₁ b₂ ℓ ζ η) r

end Modal.Random
