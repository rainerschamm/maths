import Maths.Statements.S171.Defs
import Maths.Random.Indep
import Mathlib.Order.Interval.Finset.Nat

/-!
# S173, the combinatorial half: `Pr(𝒢_n has a Z_k-partition) ≤ tr(Π^k)`

Note, Lemmas "zk-eq" and "trace". For a set `S` of points let `N(S)` be the set of points with no
arrow into `S`.

* `zk_blocks`: the blocks `B_i` of the `y_i` of a `Z_k`-partition are non-empty, pairwise disjoint
and
  satisfy `B_i = N(B_{i+1})` (indices mod `k`).
* `pr_Aev`: for fixed sets `B`, `B'`, the event `B = N(B')` has probability
  `q^{|B||B'|} (1 - q^{|B'|})^{n - |B|}`; it depends only on the arrows ending in `B'`.
* For disjoint blocks these events are independent, and the union bound over the tuples gives the
  first moment.
-/

namespace Modal

open Modal.Random Finset

variable {n k : ℕ}

/-- The successor index mod `k`. -/
def succIdx (hk : 0 < k) (i : Fin k) : Fin k := ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩

/-- The blocks of a `Z_k`-partition. -/
theorem zk_blocks (hk : 0 < k) {R : Fin n → Fin n → Prop} (h : MapsOnto R (Zk k)) :
    ∃ B : Fin k → Finset (Fin n), (∀ i, (B i).Nonempty) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      ∀ i u, u ∈ B i ↔ ∀ v ∈ B (succIdx hk i), ¬ R u v := by
  classical
  obtain ⟨f, hs, hf⟩ := h
  refine ⟨fun i => univ.filter fun u => f u = some i, fun i => ?_, fun i j hij => ?_, ?_⟩
  · obtain ⟨u, hu⟩ := hs (some i)
    exact ⟨u, by simp [hu]⟩
  · rw [Finset.disjoint_left]
    intro u hu hu'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hu'
    exact hij (Option.some_injective _ (hu.symm.trans hu'))
  · intro i u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hu v hv huv
      have := hf.forth u v huv
      rw [hu, hv] at this
      exact this rfl
    · intro hno
      -- `f u` has an arrow to `y_{i+1}` in `Z_k` unless `f u = y_i`
      by_contra hne
      have harrow : Zk k (f u) (some (succIdx hk i)) := by
        cases hfu : f u with
        | none => trivial
        | some j =>
          simp only [Zk, succIdx]
          intro heq
          apply hne
          rw [hfu]
          congr 1
          apply Fin.ext
          have hj := j.isLt
          have hi := i.isLt
          rcases Nat.lt_or_ge (j.val + 1) k with h1 | h1 <;>
            rcases Nat.lt_or_ge (i.val + 1) k with h2 | h2
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at heq; omega
          · rw [Nat.mod_eq_of_lt h1, show i.val + 1 = k by omega, Nat.mod_self] at heq; omega
          · rw [show j.val + 1 = k by omega, Nat.mod_self, Nat.mod_eq_of_lt h2] at heq; omega
          · omega
      obtain ⟨v, huv, hv⟩ := hf.back u _ harrow
      exact hno v hv huv

/-- The event `B = N(B')`, on the arrows. -/
def Aev (B B' : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  ∀ u, (u ∈ B ↔ ∀ v ∈ B', x (u, v) = false)

/-- `B = N(B')` depends only on the arrows ending in `B'`. -/
lemma Aev_dependsOn (B B' : Finset (Fin n)) :
    Modal.Random.DependsOn (Aev B B') ↑((univ : Finset (Fin n)) ×ˢ B') := fun x y h =>
  forall_congr' fun u => iff_congr Iff.rfl (forall₂_congr fun v hv => by
    rw [h (u, v) (by simp [hv])])

variable {p : ℝ}

/-- The probability that `B = N(B')`. -/
theorem pr_Aev (B B' : Finset (Fin n)) :
    pr p (Aev B B') = (1 - p) ^ (B.card * B'.card) * (1 - (1 - p) ^ B'.card) ^ (n - B.card) := by
  classical
  -- one row per point `u`, on the arrows from `u` into `B'`
  let F : Fin n → (Fin n × Fin n → Bool) → Prop := fun u x =>
    if u ∈ B then ∀ i ∈ ({u} : Finset (Fin n)) ×ˢ B', x i = false
    else ∃ i ∈ ({u} : Finset (Fin n)) ×ˢ B', x i = true
  have hA : ∀ x, Aev B B' x ↔ ∀ u ∈ (univ : Finset (Fin n)), F u x := by
    intro x
    simp only [Aev, F, Finset.mem_univ, true_implies]
    refine forall_congr' fun u => ?_
    by_cases hu : u ∈ B
    · simp [hu]
    · simp only [hu, false_iff, ↓reduceIte, Finset.mem_product, Finset.mem_singleton]
      constructor
      · intro h
        push Not at h
        obtain ⟨v, hv, hx⟩ := h
        exact ⟨(u, v), ⟨rfl, hv⟩, by simpa using hx⟩
      · rintro ⟨⟨u', v⟩, ⟨rfl, hv⟩, hx⟩ h
        simp [h v hv] at hx
  rw [pr_congr hA, pr_forall_finset univ F (fun u => ↑(({u} : Finset (Fin n)) ×ˢ B'))]
  · have hrow : ∀ u ∈ (univ : Finset (Fin n)), pr p (F u) =
        if u ∈ B then (1 - p) ^ B'.card else 1 - (1 - p) ^ B'.card := by
      intro u _
      by_cases hu : u ∈ B
      · simp only [F, hu, ↓reduceIte]
        rw [pr_allFalse]; simp
      · simp only [F, hu, ↓reduceIte]
        rw [pr_someTrue]; simp
    have hc : (univ.filter fun u : Fin n => u ∉ B).card = n - B.card := by
      have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (· ∈ B)
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_univ,
        Fintype.card_fin] at this
      omega
    rw [Finset.prod_congr rfl hrow, Finset.prod_ite, Finset.prod_const, Finset.prod_const,
      Finset.filter_mem_eq_inter, Finset.univ_inter, ← pow_mul, hc, Nat.mul_comm]
  · intro u _
    by_cases hu : u ∈ B
    · simp only [F, hu, ↓reduceIte]
      intro x y h
      constructor
      · intro hx i hi; rw [← h i (Finset.mem_coe.2 hi)]; exact hx i hi
      · intro hy i hi; rw [h i (Finset.mem_coe.2 hi)]; exact hy i hi
    · simp only [F, hu, ↓reduceIte]
      intro x y h
      constructor
      · rintro ⟨i, hi, hx⟩; exact ⟨i, hi, by rw [← h i (Finset.mem_coe.2 hi)]; exact hx⟩
      · rintro ⟨i, hi, hy⟩; exact ⟨i, hi, by rw [h i (Finset.mem_coe.2 hi)]; exact hy⟩
  · intro u _ u' _ huu'
    rw [Finset.disjoint_coe, Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_singleton] at h1 h2
    exact huu' (h1.1.symm.trans h2.1)

lemma succIdx_injective (hk : 0 < k) : Function.Injective (succIdx hk) := by
  intro i j h
  simp only [succIdx, Fin.mk.injEq] at h
  apply Fin.ext
  have hi := i.isLt
  have hj := j.isLt
  rcases Nat.lt_or_ge (i.val + 1) k with h1 | h1 <;>
    rcases Nat.lt_or_ge (j.val + 1) k with h2 | h2
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; omega
  · rw [Nat.mod_eq_of_lt h1, show j.val + 1 = k by omega, Nat.mod_self] at h; omega
  · rw [show i.val + 1 = k by omega, Nat.mod_self, Nat.mod_eq_of_lt h2] at h; omega
  · omega

/-- The weight of a cycle of block sizes. -/
noncomputable def cycleW (p : ℝ) (hk : 0 < k) (n : ℕ) (s : Fin k → ℕ) : ℝ :=
  ∏ i, (n.choose (s i) : ℝ) * (1 - p) ^ (s i * s (succIdx hk i)) *
    (1 - (1 - p) ^ s (succIdx hk i)) ^ (n - s i)

/-- **The trace lemma** (S173, combinatorial half): `Pr(𝒢_n ↠ Z_k)` is at most the sum over the
cycles of block sizes `s_0, …, s_{k-1} ∈ {1, …, n}` of `∏_i C(n, s_i) q^{s_i s_{i+1}}(1 -
q^{s_{i+1}})^{n-s_i}`. -/
theorem prob_zk_le (hk : 0 < k) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    prob p (fun E : Config n => MapsOnto (rel E) (Zk k)) ≤
      ∑ s ∈ Fintype.piFinset (fun _ : Fin k => Icc 1 n), cycleW p hk n s := by
  classical
  set T : Finset (Fin k → Finset (Fin n)) := univ.filter fun B =>
    (∀ i, (B i).Nonempty) ∧ ∀ i j, i ≠ j → Disjoint (B i) (B j)
  set g : ℕ → ℕ → ℝ := fun a b => (1 - p) ^ (a * b) * (1 - (1 - p) ^ b) ^ (n - a)
  have hg0 : ∀ a b, 0 ≤ g a b := fun a b => by
    have h1 : 0 ≤ 1 - p := by linarith
    have h2 : (1 - p) ^ b ≤ 1 := pow_le_one₀ h1 (by linarith)
    exact mul_nonneg (pow_nonneg h1 _) (pow_nonneg (by linarith) _)
  -- the union bound over the tuples of blocks
  have step1 : prob p (fun E : Config n => MapsOnto (rel E) (Zk k)) ≤
      ∑ B ∈ T, ∏ i, g (B i).card (B (succIdx hk i)).card := by
    calc prob p (fun E : Config n => MapsOnto (rel E) (Zk k))
        ≤ prob p (fun E : Config n => ∃ B ∈ T,
            ∀ i, Aev (B i) (B (succIdx hk i)) (fun uv => E uv.1 uv.2)) := by
          refine prob_mono hp hp1 fun E h => ?_
          obtain ⟨B, hne, hdis, hB⟩ := zk_blocks hk h
          refine ⟨B, Finset.mem_filter.2 ⟨Finset.mem_univ _, hne, hdis⟩, fun i u => ?_⟩
          rw [hB i u]
          simp [rel]
      _ ≤ ∑ B ∈ T, prob p (fun E : Config n =>
            ∀ i, Aev (B i) (B (succIdx hk i)) (fun uv => E uv.1 uv.2)) := prob_exists_le hp hp1 _ _
      _ = ∑ B ∈ T, ∏ i, g (B i).card (B (succIdx hk i)).card := by
          refine Finset.sum_congr rfl fun B hB => ?_
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hB
          rw [prob_eq_pr]
          have := pr_forall_finset (p := p) (univ : Finset (Fin k))
            (fun i => Aev (B i) (B (succIdx hk i)))
            (fun i => ↑((univ : Finset (Fin n)) ×ˢ B (succIdx hk i)))
            (fun i _ => Aev_dependsOn _ _) (fun i _ j _ hij => by
              rw [Finset.disjoint_coe, Finset.disjoint_left]
              rintro ⟨a, b⟩ h1 h2
              simp only [Finset.mem_product, Finset.mem_univ, true_and] at h1 h2
              exact Finset.disjoint_left.1
                (hB.2 _ _ fun h => hij (succIdx_injective hk h)) h1 h2)
          simp only [Finset.mem_univ, true_implies] at this
          rw [this]
          exact Finset.prod_congr rfl fun i _ => pr_Aev _ _
  -- drop disjointness, then group by the sizes
  refine step1.trans ?_
  set T' : Finset (Fin k → Finset (Fin n)) :=
    Fintype.piFinset fun _ => univ.filter fun D : Finset (Fin n) => D.Nonempty
  have step2 : ∑ B ∈ T, ∏ i, g (B i).card (B (succIdx hk i)).card ≤
      ∑ B ∈ T', ∏ i, g (B i).card (B (succIdx hk i)).card := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun B hB => ?_)
      (fun B _ _ => Finset.prod_nonneg fun i _ => hg0 _ _)
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hB
    simp [T', Fintype.mem_piFinset, hB.1]
  refine step2.trans (le_of_eq ?_)
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun B : Fin k → Finset (Fin n) => fun i => (B i).card)
    (t := Fintype.piFinset fun _ : Fin k => Icc 1 n) (fun B hB => by
      simp only [T', Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hB
      simp only [Fintype.mem_piFinset, Finset.mem_Icc]
      exact fun i => ⟨Finset.card_pos.2 (hB i), by simpa using Finset.card_le_univ (B i)⟩)]
  refine Finset.sum_congr rfl fun s hs => ?_
  simp only [Fintype.mem_piFinset, Finset.mem_Icc] at hs
  have hfib : T'.filter (fun B => (fun i => (B i).card) = s) =
      Fintype.piFinset fun i => powersetCard (s i) (univ : Finset (Fin n)) := by
    ext B
    simp only [T', Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_univ, true_and,
      Finset.mem_powersetCard, Finset.subset_univ, funext_iff]
    exact ⟨fun h i => h.2 i, fun h => ⟨fun i => Finset.card_pos.1 (by rw [h i]; exact (hs i).1), h⟩⟩
  rw [hfib]
  have hconst : ∀ B ∈ Fintype.piFinset fun i => powersetCard (s i) (univ : Finset (Fin n)),
      ∏ i, g (B i).card (B (succIdx hk i)).card = ∏ i, g (s i) (s (succIdx hk i)) := by
    intro B hB
    simp only [Fintype.mem_piFinset, Finset.mem_powersetCard] at hB
    exact Finset.prod_congr rfl fun i _ => by rw [(hB i).2, (hB (succIdx hk i)).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Fintype.card_piFinset, nsmul_eq_mul,
    cycleW]
  simp only [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  push_cast
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [g]
  ring

end Modal
