import Maths.Random.S158Core
import Maths.Random.S100Harris

/-!
# S158, part 3: the probability of the good event of a core

* `s158_pr_G_ge`: `Pr(G_ω) ≥ 2^{-|A|} (1 - ε)^{3t} e₀^{n-t}` (`s062_pr_good_ge`, `t = k + c + s`).
* `s158_pr_good_ge`: `Pr(G_ω ∧ Q_ω) ≥ Pr(G_ω) Pr(Q_ω)`. The book conditions on `G_ω` and uses
  Harris's inequality twice; here: `G_ω = G°_ω ∧ (m)`, where `G°_ω` (the forbidden arrows, (d0),
  (d1)) depends only on the arrows into `S ∪ C` and from `C` into `R`, and `(m) ∧ Q_ω` only on the
  arrows into the outside `O` and the arrows from outside `C` into `R`; so
  `Pr(G ∧ Q) = Pr(G°) Pr((m) ∧ Q)`. Both `(m)` (which depends only on the arrows `C → O`) and
  `Q_ω` are increasing in the arrows `C → O` (`H⁻_τ` does not involve them, `K_τ` is increasing),
  so Harris's inequality (`s100_harris`, applied to `(m)` and `¬Q`) gives
  `Pr((m) ∧ Q) ≥ Pr((m)) Pr(Q)`.
-/

namespace Modal.Random

open Finset Modal.S045 Modal.GenSM

variable {n : ℕ}

/-! ## The lower bound for `G_ω` -/

theorem s158_pr_G_ge {k c s : ℕ} {ω : Fin 3 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n ![k, c, s]) {ε : ℝ} (hk : (1 - 1 / 2 : ℝ) ^ k ≤ ε)
    (hc : (1 - 1 / 2 : ℝ) ^ c ≤ ε) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (1 - 1 / 2 : ℝ) ^ (s120Forb s156P ω).card * (1 - ε) ^ (3 * (k + c + s)) *
      s062e0 (1 - 1 / 2) ![k, c, s] s158rq ^ (n - (k + c + s)) ≤ pr (1 / 2) (s158G ω) := by
  have hsum : ∑ a, (s158DG n k c s).s a = k + c + s := by
    simp [s158DG, Fin.sum_univ_three]
  have h := s062_pr_good_ge (p := 1 / 2) (by norm_num) (by norm_num) (s158DG n k c s)
    s158_rq_inj hω (s158J ω) ?_ ?_ ?_ (fun x => Iff.rfl) (ε := ε) ?_ hε0 hε1
  · rw [hsum] at h
    exact h
  · intro u hu r
    simp only [s158J, mem_filter, mem_univ, true_and]
    refine ⟨fun _ h => hu (?_), fun _ => hu⟩
    rcases mem_union.1 h with h | h
    · exact s062_sub_U ω 0 h
    · exact s062_sub_U ω 1 h
  · rintro ⟨u, r⟩ hur hr
    simp only [s158J, mem_filter, mem_univ, true_and] at hur
    fin_cases r
    · simp [s158DG, s158rq] at hr
    · simp [s158DG, s158rq] at hr
    · exact hur.2 rfl
  · rintro ⟨u, r⟩ hur
    simp only [s158J, mem_filter, mem_univ, true_and] at hur
    obtain ⟨-, -, -, d01, d02, d12⟩ := s158_cfg hω
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ hA hH
    have hA' := s158_mem_A.1 hA
    fin_cases r
    · change (a, b) ∈ s062H s158rq ω u 0 at hH
      rw [s158_H0, mem_product, mem_singleton] at hH
      obtain ⟨rfl, hb⟩ := hH
      have hu := hur.1 rfl
      simp only [mem_union, not_or] at hu
      rcases hA' with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩
      · exact hu.1 h
      · exact hu.2 h
      · exact Finset.disjoint_left.1 d02 hb h
    · change (a, b) ∈ s062H s158rq ω u 1 at hH
      rw [s158_H1, mem_product, mem_singleton] at hH
      obtain ⟨-, hb⟩ := hH
      rcases hA' with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
      · exact Finset.disjoint_left.1 d01 h hb
      · exact Finset.disjoint_left.1 d01 h hb
      · exact Finset.disjoint_left.1 d12 hb h
    · change (a, b) ∈ s062H s158rq ω u 2 at hH
      rw [s158_H2, mem_product, mem_singleton] at hH
      obtain ⟨-, rfl⟩ := hH
      have hu := hur.2 rfl
      rcases hA' with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
      · exact hu (s062_sub_U ω 0 h)
      · exact hu (s062_sub_U ω 0 h)
      · exact hu (s062_sub_U ω 2 h)
  · intro r
    fin_cases r
    · simpa [s158DG, s158rq] using hk
    · simpa [s158DG, s158rq] using hc
    · simpa [s158DG, s158rq] using hc

/-! ## Splitting `G_ω` -/

/-- `G°_ω`: the forbidden arrows, (d0), (d1). -/
def s158Gc (ω : Fin 3 → Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  (∀ i ∈ s120Forb s156P ω, x i = false) ∧ (∀ v, v ∉ ω 0 ∪ ω 1 → s055Sees x v (ω 0)) ∧
    ∀ v, s055Sees x v (ω 1)

/-- `(m)`: every point outside the core receives an arrow from `C`. -/
def s158Gm (ω : Fin 3 → Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  ∀ v ∈ univ \ s062U ω, ∃ w ∈ ω 1, x (w, v) = true

lemma s158_G_split (ω : Fin 3 → Finset (Fin n)) (x : Fin n × Fin n → Bool) :
    s158G ω x ↔ s158Gc ω x ∧ s158Gm ω x := by
  rw [s158_G_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨fun i hi => h1 i.1 i.2 hi, h2, h3⟩, fun v hv => h4 v (mem_sdiff.1 hv).2⟩
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    exact ⟨fun u v h => h1 _ h, h2, h3, fun v hv => h4 v (mem_sdiff.2 ⟨mem_univ _, hv⟩)⟩

/-- The arrows of `G°`. -/
def s158Kc (ω : Fin 3 → Finset (Fin n)) : Set (Fin n × Fin n) :=
  {i | i.2 ∈ ω 0 ∪ ω 1} ∪ {i | i.1 ∈ ω 1 ∧ i.2 ∈ ω 2}

/-- The arrows of `H⁻_τ` (they begin outside `C`). -/
def s158KH (ω : Fin 3 → Finset (Fin n)) : Set (Fin n × Fin n) :=
  {i | i.1 ∉ ω 1 ∧ (i.2 ∉ s062U ω ∨ i.2 ∈ ω 2)}

/-- The arrows of `(m) ∧ Q`. -/
def s158KQ (ω : Fin 3 → Finset (Fin n)) : Set (Fin n × Fin n) :=
  s158KH ω ∪ {i | i.2 ∉ s062U ω}

lemma s158_K_disj {k c s : ℕ} {ω : Fin 3 → Finset (Fin n)} (hω : ω ∈ s062Cfg n ![k, c, s]) :
    Disjoint (s158Kc ω) (s158KQ ω) := by
  obtain ⟨-, -, -, -, -, d12⟩ := s158_cfg hω
  rw [Set.disjoint_left]
  rintro ⟨a, b⟩ h1 h2
  simp only [s158Kc, s158KQ, s158KH, Set.mem_union, Set.mem_ofPred_eq] at h1 h2
  have hU : b ∈ ω 0 ∪ ω 1 → b ∈ s062U ω := fun h => by
    rcases mem_union.1 h with h | h
    · exact s062_sub_U ω 0 h
    · exact s062_sub_U ω 1 h
  rcases h1 with h1 | ⟨ha, hb⟩
  · rcases h2 with ⟨-, h2 | h2⟩ | h2
    · exact h2 (hU h1)
    · rcases mem_union.1 h1 with h | h
      · exact absurd (s062_sub_U ω 0 h) (by
          intro _; exact Finset.disjoint_left.1 (s158_cfg hω).2.2.2.2.1 h h2)
      · exact Finset.disjoint_left.1 d12 h h2
    · exact h2 (hU h1)
  · rcases h2 with ⟨h2, -⟩ | h2
    · exact h2 ha
    · exact h2 (s062_sub_U ω 2 hb)

lemma s158_Gc_dep (ω : Fin 3 → Finset (Fin n)) : DependsOn (s158Gc ω) (s158Kc ω) := by
  have key : ∀ x y : Fin n × Fin n → Bool, (∀ i ∈ s158Kc ω, x i = y i) →
      s158Gc ω x → s158Gc ω y := by
    intro x y h ⟨h1, h2, h3⟩
    have tr : ∀ u (X : Finset (Fin n)), (∀ w ∈ X, (u, w) ∈ s158Kc ω) → s055Sees x u X →
        s055Sees y u X := by
      rintro u X hX ⟨w, hw, hx⟩
      exact ⟨w, hw, by rw [← h _ (hX w hw)]; exact hx⟩
    refine ⟨fun i hi => ?_, fun v hv => ?_, fun v => ?_⟩
    · have hK : i ∈ s158Kc ω := by
        obtain ⟨a, b⟩ := i
        rcases s158_mem_A.1 hi with ⟨-, h⟩ | ⟨-, h⟩ | ⟨ha, hb⟩
        · exact Or.inl (mem_union_left _ h)
        · exact Or.inl (mem_union_left _ h)
        · exact Or.inr ⟨ha, hb⟩
      rw [← h i hK]; exact h1 i hi
    · exact tr v _ (fun w hw => Or.inl (mem_union_left _ hw)) (h2 v hv)
    · exact tr v _ (fun w hw => Or.inl (mem_union_right _ hw)) (h3 v)
  intro x y h
  exact ⟨key x y h, key y x fun i hi => (h i hi).symm⟩

lemma s158_Gm_dep (ω : Fin 3 → Finset (Fin n)) :
    DependsOn (s158Gm ω) ↑(ω 1 ×ˢ (univ \ s062U ω)) := by
  have key : ∀ x y : Fin n × Fin n → Bool, (∀ i ∈ (↑(ω 1 ×ˢ (univ \ s062U ω)) : Set _),
      x i = y i) → s158Gm ω x → s158Gm ω y := by
    intro x y h hx v hv
    obtain ⟨w, hw, hx'⟩ := hx v hv
    exact ⟨w, hw, by rw [← h (w, v) (by simp [hw, (mem_sdiff.1 hv).2])]; exact hx'⟩
  intro x y h
  exact ⟨key x y h, key y x fun i hi => (h i hi).symm⟩

/-! ## The event `Q` -/

/-- A specification whose prescribed and required arrows lie in `K` depends only on `K`. -/
lemma s158_holds_dep (σ : Spec n) (K : Set (Fin n × Fin n)) (hPos : σ.Pos = ∅)
    (hNeg : ∀ i ∈ σ.Neg, i ∈ K) (hH : ∀ v, ∀ r ∈ σ.act v, ∀ i ∈ (σ.req r).H v, i ∈ K) :
    DependsOn σ.Holds K := by
  have key : ∀ x y : Fin n × Fin n → Bool, (∀ i ∈ K, x i = y i) → σ.Holds x → σ.Holds y := by
    intro x y h ⟨⟨hp, hn⟩, he⟩
    refine ⟨⟨fun i hi => by rw [hPos] at hi; simp at hi, fun i hi => ?_⟩, fun v r hr => ?_⟩
    · rw [← h i (hNeg i hi)]; exact hn i hi
    · obtain ⟨i, hi, hx⟩ := he v r hr
      exact ⟨i, hi, by rw [← h i (hH v r hr i hi)]; exact hx⟩
  intro x y h
  exact ⟨key x y h, key y x fun i hi => (h i hi).symm⟩

lemma s158_mem_O {ω : Fin 3 → Finset (Fin n)} {v : Fin n} :
    v ∈ s158O (ω 0) (ω 1) (ω 2) ↔ v ∉ s062U ω := by
  simp only [s158O, mem_sdiff, mem_univ, true_and, mem_union, s062_mem_U3]
  tauto

/-- `H⁻_τ` depends only on arrows that begin outside `C` and end outside the core or in `R`. -/
lemma s158_H_dep {ω : Fin 3 → Finset (Fin n)} {y a m : ℕ} {τ}
    (hτ : τ ∈ s158Comp (ω 2) (s158O (ω 0) (ω 1) (ω 2)) y a m) :
    DependsOn (s158σ (ω 1) (s158O (ω 0) (ω 1) (ω 2)) τ.1 τ.2.1 τ.2.2).Holds (s158KH ω) := by
  simp only [s158Comp, mem_filter, mem_product, mem_powersetCard] at hτ
  obtain ⟨⟨⟨hTR, -⟩, ⟨hBO, -⟩, ⟨hVO, -⟩⟩, -⟩ := hτ
  have hBC : ∀ b ∈ τ.2.1, b ∉ ω 1 := fun b hb hbC => by
    have := (s158_mem_O (ω := ω)).1 (hBO hb)
    exact this (s062_sub_U ω 1 hbC)
  refine s158_holds_dep _ _ rfl ?_ ?_
  · rintro ⟨a, b⟩ hi
    simp only [s158σ, mem_union, mem_product] at hi
    rcases hi with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨hBC a ha, Or.inr (hTR hb)⟩
    · exact ⟨hBC a ha, Or.inl (s158_mem_O.1 (hVO hb))⟩
  · intro v r hr i hi
    have hr' := (s158_act v r).1 hr
    change i ∈ (s158req (ω 1) (s158O (ω 0) (ω 1) (ω 2)) τ.1 τ.2.1 τ.2.2 r).H v at hi
    obtain ⟨a, b⟩ := i
    fin_cases r
    · change (a, b) ∈ ({v} ×ˢ τ.1 : Finset _) at hi
      change v ∉ ω 1 ∪ τ.2.1 at hr'
      rw [mem_product, mem_singleton] at hi
      obtain ⟨rfl, h2⟩ := hi
      rw [mem_union, not_or] at hr'
      exact ⟨hr'.1, Or.inr (hTR h2)⟩
    · change (a, b) ∈ ({v} ×ˢ τ.2.1 : Finset _) at hi
      change v ∉ ω 1 at hr'
      rw [mem_product, mem_singleton] at hi
      obtain ⟨rfl, h2⟩ := hi
      exact ⟨hr', Or.inl (s158_mem_O.1 (hBO h2))⟩
    · change (a, b) ∈ (τ.2.1 ×ˢ {v} : Finset _) at hi
      change v ∉ univ \ (s158O (ω 0) (ω 1) (ω 2) \ (τ.2.1 ∪ τ.2.2)) at hr'
      rw [mem_product, mem_singleton] at hi
      obtain ⟨h1, rfl⟩ := hi
      simp only [mem_sdiff, mem_univ, true_and, not_not] at hr'
      exact ⟨hBC a h1, Or.inl (s158_mem_O.1 hr'.1)⟩
    · change (a, b) ∈ ({v} ×ˢ τ.2.2 : Finset _) at hi
      change v ∉ τ.2.1 ∪ ω 1 at hr'
      rw [mem_product, mem_singleton] at hi
      obtain ⟨rfl, h2⟩ := hi
      rw [mem_union, not_or] at hr'
      exact ⟨hr'.2, Or.inl (s158_mem_O.1 (hVO h2))⟩

lemma s158_K_dep {ω : Fin 3 → Finset (Fin n)} {B V : Finset (Fin n)}
    (hB : B ⊆ s158O (ω 0) (ω 1) (ω 2)) (hV : V ⊆ s158O (ω 0) (ω 1) (ω 2)) :
    DependsOn (s158K (ω 1) B V) {i | i.2 ∉ s062U ω} := by
  have key : ∀ x y : Fin n × Fin n → Bool, (∀ i ∈ {i : Fin n × Fin n | i.2 ∉ s062U ω},
      x i = y i) → s158K (ω 1) B V x → s158K (ω 1) B V y := by
    intro x y h hx u hu
    obtain ⟨⟨b, hb, hxb⟩, ⟨w, hw, hxw⟩⟩ := hx u hu
    exact ⟨⟨b, hb, by rw [← h (u, b) (s158_mem_O.1 (hB hb))]; exact hxb⟩,
      ⟨w, hw, by rw [← h (u, w) (s158_mem_O.1 (hV hw))]; exact hxw⟩⟩
  intro x y h
  exact ⟨key x y h, key y x fun i hi => (h i hi).symm⟩

lemma s158_Q_dep {ω : Fin 3 → Finset (Fin n)} {y a m : ℕ} :
    DependsOn (s158Q (ω 0) (ω 1) (ω 2) y a m) (s158KQ ω) := by
  intro x x' h
  unfold s158Q
  refine exists_congr fun τ => and_congr_right fun hτ => and_congr
    ((s158_H_dep hτ).mono Set.subset_union_left x x' h) ?_
  have hτ' := hτ
  simp only [s158Comp, mem_filter, mem_product, mem_powersetCard] at hτ'
  exact (s158_K_dep hτ'.1.2.1.1 hτ'.1.2.2.1).mono Set.subset_union_right x x' h

/-! ## Harris -/

lemma s158_upd_ne {x : Fin n × Fin n → Bool} {i j : Fin n × Fin n} (h : j ≠ i) (b : Bool) :
    Function.update x i b j = x j := Function.update_of_ne h b x

/-- `Q` is increasing in the arrows `C → O`. -/
lemma s158_Q_incr {k c s : ℕ} {ω : Fin 3 → Finset (Fin n)} (hω : ω ∈ s062Cfg n ![k, c, s])
    {y a m : ℕ} : s100Decr (ω 1 ×ˢ (univ \ s062U ω))
      (fun x => ¬ s158Q (ω 0) (ω 1) (ω 2) y a m x) := by
  intro x i hi hno hq
  apply hno
  obtain ⟨τ, hτ, hH, hK⟩ := hq
  have hi1 : i.1 ∈ ω 1 := (mem_product.1 hi).1
  have hagree : ∀ j ∈ s158KH ω, Function.update x i false j = Function.update x i true j := by
    intro j hj
    have hji : j ≠ i := fun e => hj.1 (e ▸ hi1)
    rw [s158_upd_ne hji, s158_upd_ne hji]
  refine ⟨τ, hτ, (s158_H_dep hτ _ _ hagree).1 hH, fun u hu => ?_⟩
  obtain ⟨⟨b, hb, hxb⟩, ⟨w, hw, hxw⟩⟩ := hK u hu
  have up : ∀ j, Function.update x i false j = true → Function.update x i true j = true := by
    intro j hj
    by_cases hji : j = i
    · subst hji; simp
    · rw [s158_upd_ne hji] at hj ⊢; exact hj
  exact ⟨⟨b, hb, up _ hxb⟩, ⟨w, hw, up _ hxw⟩⟩

lemma s158_Gm_incr (ω : Fin 3 → Finset (Fin n)) :
    s100Incr (ω 1 ×ˢ (univ \ s062U ω)) (s158Gm ω) := by
  intro x i _ hx v hv
  obtain ⟨w, hw, hxw⟩ := hx v hv
  refine ⟨w, hw, ?_⟩
  by_cases hji : (w, v) = i
  · rw [hji]; simp
  · rw [s158_upd_ne hji] at hxw ⊢; exact hxw

/-- **`Pr(G_ω ∧ Q_ω) ≥ Pr(G_ω) Pr(Q_ω)`.** -/
theorem s158_pr_good_ge {k c s : ℕ} {ω : Fin 3 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n ![k, c, s]) (y a m : ℕ) :
    pr (1 / 2) (s158G ω) * pr (1 / 2) (s158Q (ω 0) (ω 1) (ω 2) y a m) ≤
      pr (1 / 2) (s158Good y a m ω) := by
  set Q := s158Q (ω 0) (ω 1) (ω 2) y a m
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hdm : DependsOn (s158Gm ω) (s158KQ ω) := (s158_Gm_dep ω).mono (by
    intro i hi
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, mem_sdiff, mem_univ,
      true_and] at hi
    exact Or.inr hi.2)
  have hdmQ : DependsOn (fun x => s158Gm ω x ∧ Q x) (s158KQ ω) := by
    have := hdm.and (s158_Q_dep (ω := ω) (y := y) (a := a) (m := m))
    rwa [Set.union_self] at this
  have e1 : pr (1 / 2) (s158Good y a m ω) =
      pr (1 / 2) (s158Gc ω) * pr (1 / 2) (fun x => s158Gm ω x ∧ Q x) := by
    rw [← pr_and (s158_Gc_dep ω) hdmQ (s158_K_disj hω)]
    exact pr_congr fun x => by
      simp only [s158Good, s158_G_split]; exact and_assoc
  have e2 : pr (1 / 2) (s158G ω) = pr (1 / 2) (s158Gc ω) * pr (1 / 2) (s158Gm ω) := by
    rw [← pr_and (s158_Gc_dep ω) hdm (s158_K_disj hω)]
    exact pr_congr fun x => s158_G_split ω x
  have hH := s100_harris hp hp1 (ω 1 ×ˢ (univ \ s062U ω)) (s158Gm ω) (fun x => ¬ Q x)
    (s158_Gm_dep ω) (s158_Gm_incr ω) (s158_Q_incr hω)
  have hs2 := pr_add_not (p := 1 / 2) Q
  have hs3 : pr (1 / 2) (fun x => s158Gm ω x ∧ Q x) +
      pr (1 / 2) (fun x => s158Gm ω x ∧ ¬ Q x) = pr (1 / 2) (s158Gm ω) := by
    have := s100_pr_add_compl (p := 1 / 2) Q (s158Gm ω)
    rw [← this]
    congr 1 <;> exact pr_congr fun x => and_comm
  have hm : pr (1 / 2) (s158Gm ω) * pr (1 / 2) Q ≤ pr (1 / 2) (fun x => s158Gm ω x ∧ Q x) := by
    have hQ : pr (1 / 2) Q = 1 - pr (1 / 2) (fun x => ¬ Q x) := by linarith
    rw [hQ, mul_sub, mul_one]
    linarith
  have hc0 := pr_nonneg hp hp1 (s158Gc ω)
  rw [e1, e2, mul_assoc]
  exact mul_le_mul_of_nonneg_left hm hc0

end Modal.Random
