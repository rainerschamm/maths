import Maths.Random.S155Core
import Maths.Random.S158Prob

/-!
# S155, part 2: `Pr(G_κ ∧ Q) ≥ Pr(G_κ) Pr(Q)` (Harris)

`G_κ = G_c ∧ G_m`, where `G_m` (requirement (d5): every point outside the configuration
receives an arrow from `T`) reads the arrows `T → O` and `G_c` (the forbidden arrows and the
requirements (d1)–(d3)) reads the arrows that end in `Q ∪ R ∪ T` and the arrows `T → D`. The
event `Q` of stage 2 reads the arrows that end in `O` and the arrows into `D` from outside `T`,
and it is increasing in the arrows `T → O`. So `G_c` is independent of `G_m ∧ Q`, and Harris's
inequality (`s100_harris`) gives `Pr(G_m ∧ Q) ≥ Pr(G_m) Pr(Q)`. This replaces the book's
conditioning on `G_κ` in hypotheses (i), (ii) of Lemma 154.
-/

namespace Modal.Random

open Finset

variable {n : ℕ}

/-- `G_c`: the forbidden arrows and the requirements other than (d5). -/
def s155Gc (ω : Fin 4 → Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  (∀ i ∈ s131A false true ω, x i = false) ∧
    ∀ ur ∈ (s131J false ω).filter (fun ur => ur.2 ≠ 3), ∃ i ∈ s062H s131rq ω ur.1 ur.2,
      x i = true

/-- `G_m`: (d5). -/
def s155Gm (ω : Fin 4 → Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  ∀ u ∈ univ \ s062U ω, ∃ t ∈ ω 2, x (t, u) = true

/-- The arrows read by `G_c`. -/
def s155KG (ω : Fin 4 → Finset (Fin n)) : Finset (Fin n × Fin n) :=
  univ.filter fun i => i.2 ∈ ω 0 ∨ i.2 ∈ ω 1 ∨ i.2 ∈ ω 2 ∨ (i.1 ∈ ω 2 ∧ i.2 ∈ ω 3)

/-- The arrows read by `G_m ∧ Q`. -/
def s155KQ (ω : Fin 4 → Finset (Fin n)) : Finset (Fin n × Fin n) :=
  univ.filter fun i => i.2 ∉ s062U ω ∨ (i.2 ∈ ω 3 ∧ i.1 ∉ ω 2)

lemma s155_H3 (ω : Fin 4 → Finset (Fin n)) (u : Fin n) :
    s062H s131rq ω u 3 = ω 2 ×ˢ {u} := by
  simp [s062H, s131rq]

lemma s155_G_split (ω : Fin 4 → Finset (Fin n)) (x : Fin n × Fin n → Bool) :
    s131G false true ω x ↔ s155Gc ω x ∧ s155Gm ω x := by
  unfold s131G s155Gc s155Gm
  constructor
  · rintro ⟨hA, hJ⟩
    refine ⟨⟨hA, fun ur hur => hJ ur (mem_filter.1 hur).1⟩, fun u hu => ?_⟩
    have hU : u ∉ s062U ω := (mem_sdiff.1 hu).2
    have hJ3 : (u, (3 : Fin 4)) ∈ s131J false ω := by
      rw [s131_mem_J]; simp only [s131Req]
      exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun _ => hU⟩
    obtain ⟨⟨t, u'⟩, hi, hx⟩ := hJ _ hJ3
    rw [s155_H3] at hi
    obtain ⟨ht, hu'⟩ := mem_product.1 hi
    rw [mem_singleton] at hu'
    subst hu'
    exact ⟨t, ht, hx⟩
  · rintro ⟨⟨hA, hJ⟩, hm⟩
    refine ⟨hA, fun ur hur => ?_⟩
    by_cases h3 : ur.2 = 3
    · obtain ⟨u, r⟩ := ur
      simp only at h3
      subst h3
      have hU : u ∉ s062U ω := by
        have := s131_mem_J.1 hur; exact this.2.2.2 rfl
      obtain ⟨t, ht, hx⟩ := hm u (mem_sdiff.2 ⟨mem_univ _, hU⟩)
      exact ⟨(t, u), by rw [s155_H3]; simp [ht], hx⟩
    · exact hJ ur (mem_filter.2 ⟨hur, h3⟩)

lemma s155_dep_Gc (ω : Fin 4 → Finset (Fin n)) : DependsOn (s155Gc ω) ↑(s155KG ω) := by
  intro x x' hxy
  unfold s155Gc
  refine and_congr (forall₂_congr fun i hi => ?_) (forall₂_congr fun ur hur => ?_)
  · obtain ⟨u, v⟩ := i
    have hm : (u, v) ∈ s155KG ω := by
      rcases s131_mem_A.1 hi with h | ⟨h, -⟩
      · simp only [s155KG, mem_filter, mem_univ, true_and]
        rcases s079_mem_A.1 h with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨h, -⟩ | ⟨-, h1, h2⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact absurd h (by decide)
        · exact Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))
      · exact absurd h (by decide)
    rw [hxy _ hm]
  · refine exists_congr fun i => and_congr_right fun hi => ?_
    obtain ⟨hur, h3⟩ := mem_filter.1 hur
    obtain ⟨u, r⟩ := ur
    have hm : i ∈ s155KG ω := by
      obtain ⟨u', v'⟩ := i
      simp only [s155KG, mem_filter, mem_univ, true_and]
      fin_cases r
      · simp [s062H, s131rq] at hi ⊢; tauto
      · simp [s062H, s131rq] at hi ⊢; tauto
      · simp [s062H, s131rq] at hi ⊢; tauto
      · exact absurd rfl h3
    rw [hxy _ hm]

lemma s155_dep_Gm (ω : Fin 4 → Finset (Fin n)) :
    DependsOn (s155Gm ω) ↑(ω 2 ×ˢ (univ \ s062U ω)) := by
  intro x x' hxy
  unfold s155Gm
  refine forall₂_congr fun u hu => exists_congr fun t => and_congr_right fun ht => ?_
  rw [hxy (t, u) (by simp only [coe_product, Set.mem_prod, mem_coe]; exact ⟨ht, hu⟩)]

/-- The leaf set does not change when the arrows from `V` into `O` agree. -/
lemma s155_X_congr {V O : Finset (Fin n)} {x y : Fin n × Fin n → Bool}
    (h : ∀ w ∈ V, ∀ o ∈ O, x (w, o) = y (w, o)) : s154X V O x = s154X V O y := by
  ext o
  simp only [s154X, mem_filter]
  exact and_congr_right fun ho => forall₂_congr fun w hw => by rw [h w hw o ho]

lemma s155_dep_Q (ω : Fin 4 → Finset (Fin n)) (v xs : ℕ) :
    DependsOn (s155Q v xs ω) ↑(s155KQ ω) := by
  intro x y hxy
  have hK : ∀ i, (i.2 ∉ s062U ω ∨ (i.2 ∈ ω 3 ∧ i.1 ∉ ω 2)) → x i = y i := fun i h =>
    hxy i (by simp only [s155KQ, coe_filter, mem_univ, true_and, Set.mem_setOf_eq]; exact h)
  unfold s155Q s154Ev
  refine exists_congr fun V => and_congr_right fun hV => ?_
  have hVD := (mem_powersetCard.1 hV).1
  have hX : s154X V (univ \ s062U ω) x = s154X V (univ \ s062U ω) y :=
    s155_X_congr fun w _ o ho => hK (w, o) (Or.inl (mem_sdiff.1 ho).2)
  unfold s154H
  rw [hX]
  refine and_congr (forall₂_congr fun u hu => exists_congr fun w => and_congr_right fun hw =>
    ?_) (and_congr Iff.rfl (forall₂_congr fun u _ => exists_congr fun o => and_congr_right
      fun ho => ?_))
  · rw [hK (u, w) (Or.inr ⟨hVD hw, hu⟩)]
  · have : o ∈ univ \ s062U ω := (mem_filter.1 ho).1
    rw [hK (u, o) (Or.inl (mem_sdiff.1 this).2)]

lemma s155_K_disj {s : Fin 4 → ℕ} {ω : Fin 4 → Finset (Fin n)} (hω : ω ∈ s062Cfg n s) :
    Disjoint (↑(s155KG ω) : Set (Fin n × Fin n)) ↑(s155KQ ω) := by
  rw [Finset.disjoint_coe, Finset.disjoint_left]
  intro i h1 h2
  simp only [s155KG, s155KQ, mem_filter, mem_univ, true_and] at h1 h2
  have hU : ∀ j, i.2 ∈ ω j → i.2 ∈ s062U ω := fun j h => s062_mem_U.2 ⟨j, h⟩
  rcases h2 with h2 | ⟨h3, h4⟩
  · rcases h1 with h | h | h | ⟨-, h⟩ <;> exact h2 (hU _ h)
  · rcases h1 with h | h | h | ⟨h, -⟩
    · exact s079_d hω (by decide : (0 : Fin 4) ≠ 3) h h3
    · exact s079_d hω (by decide : (1 : Fin 4) ≠ 3) h h3
    · exact s079_d hω (by decide : (2 : Fin 4) ≠ 3) h h3
    · exact h4 h

lemma s155_upd_ne {x : Fin n × Fin n → Bool} {i j : Fin n × Fin n} (h : j ≠ i) (b : Bool) :
    Function.update x i b j = x j := Function.update_of_ne h _ _

lemma s155_Q_incr {s : Fin 4 → ℕ} {ω : Fin 4 → Finset (Fin n)} (hω : ω ∈ s062Cfg n s)
    (v xs : ℕ) : s100Decr (ω 2 ×ˢ (univ \ s062U ω)) (fun x => ¬ s155Q v xs ω x) := by
  intro x i hi hno hq
  apply hno
  obtain ⟨hi2, hiO⟩ := mem_product.1 hi
  have hiU : i.2 ∉ s062U ω := (mem_sdiff.1 hiO).2
  obtain ⟨V, hV, hA, hB, hC⟩ := hq
  have hVD := (mem_powersetCard.1 hV).1
  have hagree : ∀ w ∈ V, ∀ o ∈ univ \ s062U ω,
      Function.update x i false (w, o) = Function.update x i true (w, o) := by
    intro w hw o _
    have : (w, o) ≠ i := fun e => s079_d hω (by decide : (3 : Fin 4) ≠ 2) (hVD hw)
      (by rw [show w = i.1 from congrArg Prod.fst e]; exact hi2)
    rw [s155_upd_ne this, s155_upd_ne this]
  have hX := s155_X_congr hagree
  refine ⟨V, hV, fun u hu => ?_, by rw [← hX]; exact hB, fun u hu => ?_⟩
  · obtain ⟨w, hw, hx⟩ := hA u hu
    have : (u, w) ≠ i := fun e => hiU (by
      rw [← show w = i.2 from congrArg Prod.snd e]; exact s062_mem_U.2 ⟨3, hVD hw⟩)
    refine ⟨w, hw, ?_⟩
    rw [s155_upd_ne this] at hx ⊢; exact hx
  · obtain ⟨o, ho, hx⟩ := hC u hu
    refine ⟨o, by rw [← hX]; exact ho, ?_⟩
    by_cases hji : (u, o) = i
    · rw [hji]; simp
    · rw [s155_upd_ne hji] at hx ⊢; exact hx

lemma s155_Gm_incr (ω : Fin 4 → Finset (Fin n)) :
    s100Incr (ω 2 ×ˢ (univ \ s062U ω)) (s155Gm ω) := by
  intro x i _ hx v hv
  obtain ⟨w, hw, hxw⟩ := hx v hv
  refine ⟨w, hw, ?_⟩
  by_cases hji : (w, v) = i
  · rw [hji]; simp
  · rw [s155_upd_ne hji] at hxw ⊢; exact hxw

/-- **`Pr(G_κ ∧ Q) ≥ Pr(G_κ) Pr(Q)`.** -/
theorem s155_pr_good_ge {s : Fin 4 → ℕ} {ω : Fin 4 → Finset (Fin n)} (hω : ω ∈ s062Cfg n s)
    (v xs : ℕ) :
    pr (1 / 2) (s131G false true ω) * pr (1 / 2) (s155Q v xs ω) ≤
      pr (1 / 2) (s155Good v xs ω) := by
  set Q := s155Q v xs ω
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hdm : DependsOn (s155Gm ω) ↑(s155KQ ω) := (s155_dep_Gm ω).mono (by
    intro i hi
    simp only [coe_product, Set.mem_prod, mem_coe, mem_sdiff, mem_univ, true_and] at hi
    simp only [s155KQ, coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
    exact Or.inl hi.2)
  have hdmQ : DependsOn (fun x => s155Gm ω x ∧ Q x) ↑(s155KQ ω) := by
    have := hdm.and (s155_dep_Q ω v xs)
    rwa [Set.union_self] at this
  have e1 : pr (1 / 2) (s155Good v xs ω) =
      pr (1 / 2) (s155Gc ω) * pr (1 / 2) (fun x => s155Gm ω x ∧ Q x) := by
    rw [← pr_and (s155_dep_Gc ω) hdmQ (s155_K_disj hω)]
    exact pr_congr fun x => by
      simp only [s155Good, s155_G_split]; exact and_assoc
  have e2 : pr (1 / 2) (s131G false true ω) =
      pr (1 / 2) (s155Gc ω) * pr (1 / 2) (s155Gm ω) := by
    rw [← pr_and (s155_dep_Gc ω) hdm (s155_K_disj hω)]
    exact pr_congr fun x => s155_G_split ω x
  have hH := s100_harris hp hp1 (ω 2 ×ˢ (univ \ s062U ω)) (s155Gm ω) (fun x => ¬ Q x)
    (s155_dep_Gm ω) (s155_Gm_incr ω) (s155_Q_incr hω v xs)
  have hs2 := pr_add_not (p := 1 / 2) Q
  have hs3 : pr (1 / 2) (fun x => s155Gm ω x ∧ Q x) +
      pr (1 / 2) (fun x => s155Gm ω x ∧ ¬ Q x) = pr (1 / 2) (s155Gm ω) := by
    have := s100_pr_add_compl (p := 1 / 2) Q (s155Gm ω)
    rw [← this]
    congr 1 <;> exact pr_congr fun x => and_comm
  have hm : pr (1 / 2) (s155Gm ω) * pr (1 / 2) Q ≤
      pr (1 / 2) (fun x => s155Gm ω x ∧ Q x) := by
    have hQ : pr (1 / 2) Q = 1 - pr (1 / 2) (fun x => ¬ Q x) := by linarith
    rw [hQ, mul_sub, mul_one]
    linarith
  have hc0 := pr_nonneg hp hp1 (s155Gc ω)
  rw [e1, e2, mul_assoc]
  exact mul_le_mul_of_nonneg_left hm hc0

end Modal.Random
