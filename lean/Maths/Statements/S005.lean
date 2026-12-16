import Maths.Random.S005Sum
import Maths.Random.Indep
import Maths.Random.AlmostSure
import Maths.Modal.RandomFrame
import Maths.Statements.S171.Absent

/-!
# S5 (monograph Theorem 4.7): `K_5` is absent; S7 (Theorem 4.9): `K_9` is absent

Monograph, chapter 4, section "The three-point frames K_5 and K_9" (labels `thm:K5`, `thm:K9`).

The frames have three points on `Option (Fin 2)`: `none` is the central point `x` (a loop and
arrows to and from every point), `some 0` is `y₁`, `some 1` is `y₂`. Among `y₁, y₂` the arrows
are given by the pattern of chapter 2 for `m = 2`: bit `2i + j` of the code says whether
`y_{i+1} → y_{j+1}` (`pattern2`).

* `K5` (pattern `1`): only the loop at `y₁`.
* `K9` (pattern `9`): the two loops, no arrows between `y₁` and `y₂`.

## Statements

* **S5** (`S005`): for `0 < p < 1`, `K_5` is absent; `S005_chi`: `χ_{K_5} ∈ ML^as \ ML^r`.
* **S7** (`S007`): for `0 < p < 1`, `K_9` is absent; `S007_chi`: `χ_{K_9} ∈ ML^as \ ML^r`.

The book says "for every `p`"; here `0 < p < 1` (at `p = 0` or `1` the random frame is
deterministic and the statement is not meant).

## Proof of S5 (the book's structure, with one simplification)

Let `f` be a `K_5`-partition and `S = f⁻¹(y₂)` (the book's `P₃`). Then (`k5_structure`):
`S` is non-empty and independent (no loop at `y₂`), and every `u ∉ S` either sends an arrow into
`S` (if `f u = x`, by (back) for `x → y₂`) or receives no arrow from `S` (if `f u = y₁`, by (forth),
`y₂ ↛ y₁`). In the book's terms the points of the second kind are the cluster `P₂`, and the
condition "`u` sends no arrow into `S` and `S` sends an arrow to `u`" is excluded for each `u ∉ S`.

This event depends on the arrows `S × S` and, for each `u ∉ S`, on the arrows `{u} × S` and
`S × {u}`; these sets are pairwise disjoint, so (`k5_pr_ev`)

  `Pr = q^{s²} (1 - q^s (1 - q^s))^{n-s}`.

This is the book's bound `eq:K5-sum` (the three kept factors `eq:K5-Phi`) with the inner sum over
`t = |P₂|` done by the binomial theorem,
`∑_t C(N,t) (q^{2s})^t (1-q^s)^{N-t} = (1-q^s+q^{2s})^N`, the term `t = 0`
included (the book adds it too). The union bound over `S` grouped by `s = |S|` gives
`Pr(𝒢_n ↠ K_5) ≤ ∑_{s=1}^{n} C(n,s) q^{s²}(1 - q^s(1 - q^s))^{n-s}` (`prob_K5_le`), which tends to
`0` by `k5_sum_tendsto_zero` (`Maths/Random/S005Sum.lean`).

**Not verified:** the rate `O((log n)³/n)` of S5 (the book's Steps 1 and 3, the mean value theorem
and the Poisson bound). For the limit, the large clusters `s > (7/8) log_{1/q} n` are bounded by
`e^{1/p}` times the kernel sum of S1, which tends to `0` only like `1/√log n`.

## Proof of S7

`K_9` is literally the frame `Z_2` of chapter 11 (`K9_eq_Zk`, as the book remarks after S7), and
S173 (`Z_k` is absent for every `k ≥ 1`, `Maths/Statements/S171/Absent.lean`) gives the absence.
That proof is a union bound over the blocks with `B₁ = N(B₂)`, `B₂ = N(B₁)` and a trace estimate.

**Not verified:** the book's own proof of S7 (the four cases A to D, Lemma `lem:K9-poisson` with
its constants `δ`, `δ'`) and its rate `2e/(πL)(1 + o(1))`. Only the limit `0` is verified, by the
other route.
-/

namespace Modal

open Modal.Random Finset

/-- The frames of `𝒞` with two non-central points, by their pattern (code for `m = 2`):
bit `2i + j` of `c` is the arrow `y_{i+1} → y_{j+1}`; the central point is `none`. -/
def pattern2 (c : ℕ) : Option (Fin 2) → Option (Fin 2) → Prop
  | some i, some j => Nat.testBit c (2 * i.val + j.val) = true
  | _, _ => True

/-- `K_5`: among `y₁, y₂` only the loop at `y₁`. -/
def K5 : Option (Fin 2) → Option (Fin 2) → Prop
  | some i, some j => i = 0 ∧ j = 0
  | _, _ => True

/-- `K_9`: the loops at `y₁` and `y₂`, no arrows between them. -/
def K9 : Option (Fin 2) → Option (Fin 2) → Prop
  | some i, some j => i = j
  | _, _ => True

lemma K5_eq_pattern : K5 = pattern2 1 := by
  funext a b
  apply propext
  rcases a with _ | i <;> rcases b with _ | j <;> simp only [K5, pattern2]
  fin_cases i <;> fin_cases j <;> decide

lemma K9_eq_pattern : K9 = pattern2 9 := by
  funext a b
  apply propext
  rcases a with _ | i <;> rcases b with _ | j <;> simp only [K9, pattern2]
  fin_cases i <;> fin_cases j <;> decide

/-- `K_9` is the frame `Z_2`. -/
lemma K9_eq_Zk : K9 = Zk 2 := by
  funext a b
  apply propext
  rcases a with _ | i <;> rcases b with _ | j <;> simp only [K9, Zk]
  fin_cases i <;> fin_cases j <;> decide

lemma K5_central : IsCentral K5 none := ⟨trivial, fun u => by cases u <;> exact ⟨trivial, trivial⟩⟩

lemma K9_central : IsCentral K9 none := ⟨trivial, fun u => by cases u <;> exact ⟨trivial, trivial⟩⟩

variable {n : ℕ}

/-- **The structure of a `K_5`-partition**: `S = f⁻¹(y₂)` is non-empty and independent, and no
point outside `S` both misses `S` and receives an arrow from `S`. -/
theorem k5_structure {R : Fin n → Fin n → Prop} (h : MapsOnto R K5) :
    ∃ S : Finset (Fin n), S.Nonempty ∧ (∀ u ∈ S, ∀ v ∈ S, ¬ R u v) ∧
      ∀ u ∉ S, (∃ v ∈ S, R u v) ∨ ∀ v ∈ S, ¬ R v u := by
  classical
  obtain ⟨f, hs, hf⟩ := h
  refine ⟨univ.filter fun u => f u = some 1, ?_, ?_, ?_⟩
  · obtain ⟨u, hu⟩ := hs (some 1)
    exact ⟨u, by simp [hu]⟩
  · intro u hu v hv huv
    simp only [mem_filter, mem_univ, true_and] at hu hv
    have := hf.forth u v huv
    rw [hu, hv] at this
    exact absurd this.1 (by decide)
  · intro u hu
    simp only [mem_filter, mem_univ, true_and] at hu
    cases hfu : f u with
    | none =>
      left
      obtain ⟨v, huv, hv⟩ := hf.back u (some 1) (by rw [hfu]; trivial)
      exact ⟨v, by simp [hv], huv⟩
    | some i =>
      right
      have hi : i = 0 := by
        rw [hfu] at hu
        fin_cases i
        · rfl
        · exact absurd rfl hu
      intro v hv hvu
      simp only [mem_filter, mem_univ, true_and] at hv
      have := hf.forth v u hvu
      rw [hv, hfu] at this
      exact absurd this.1 (by decide)

/-- The row of a point `u ∉ S`: not (no arrow from `u` into `S`, and some arrow from `S` to `u`). -/
def k5Row (S : Finset (Fin n)) (u : Fin n) (x : Fin n × Fin n → Bool) : Prop :=
  ¬ ((∀ i ∈ ({u} : Finset (Fin n)) ×ˢ S, x i = false) ∧ ∃ i ∈ S ×ˢ ({u} : Finset (Fin n)),
    x i = true)

/-- The event of `k5_structure`, on the arrows. -/
def k5Ev (S : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  (∀ i ∈ S ×ˢ S, x i = false) ∧ ∀ u ∈ Sᶜ, k5Row S u x

lemma s005_dep_allFalse (K : Finset (Fin n × Fin n)) :
    Random.DependsOn (fun x : Fin n × Fin n → Bool => ∀ i ∈ K, x i = false) ↑K := fun x y h =>
  forall₂_congr fun i hi => by rw [h i (mem_coe.2 hi)]

lemma s005_dep_someTrue (K : Finset (Fin n × Fin n)) :
    Random.DependsOn (fun x : Fin n × Fin n → Bool => ∃ i ∈ K, x i = true) ↑K := fun x y h =>
  exists_congr fun i => and_congr_right fun hi => by rw [h i (mem_coe.2 hi)]

/-- The coordinates of the row of `u`. -/
def k5Ks (S : Finset (Fin n)) (u : Fin n) : Set (Fin n × Fin n) :=
  ↑(({u} : Finset (Fin n)) ×ˢ S ∪ S ×ˢ ({u} : Finset (Fin n)))

lemma k5Row_dep (S : Finset (Fin n)) (u : Fin n) : Random.DependsOn (k5Row S u) (k5Ks S u) := by
  have h := (s005_dep_allFalse (({u} : Finset (Fin n)) ×ˢ S)).and
    (s005_dep_someTrue (S ×ˢ ({u} : Finset (Fin n))))
  have h' := h.not
  unfold k5Ks
  rw [coe_union]
  exact h'

variable {p : ℝ}

lemma k5_pr_row (S : Finset (Fin n)) {u : Fin n} (hu : u ∉ S) :
    pr p (k5Row S u) = 1 - (1 - p) ^ S.card * (1 - (1 - p) ^ S.card) := by
  have hand := pr_and (p := p) (s005_dep_allFalse (({u} : Finset (Fin n)) ×ˢ S))
    (s005_dep_someTrue (S ×ˢ ({u} : Finset (Fin n)))) (by
      rw [disjoint_coe, disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      simp only [mem_product, mem_singleton] at h1 h2
      exact hu (h1.1 ▸ h2.1))
  rw [pr_allFalse, pr_someTrue, card_product, card_product, card_singleton, one_mul,
    mul_one] at hand
  have hn := pr_add_not (p := p) (fun x : Fin n × Fin n → Bool =>
    (∀ i ∈ ({u} : Finset (Fin n)) ×ˢ S, x i = false) ∧
      ∃ i ∈ S ×ˢ ({u} : Finset (Fin n)), x i = true)
  unfold k5Row
  linarith

/-- **The probability of the event**: `q^{s²} (1 - q^s(1 - q^s))^{n-s}`. -/
theorem k5_pr_ev (S : Finset (Fin n)) :
    pr p (k5Ev S) =
      (1 - p) ^ (S.card ^ 2) * (1 - (1 - p) ^ S.card * (1 - (1 - p) ^ S.card)) ^ (n - S.card) := by
  classical
  have hrows : Random.DependsOn (fun x => ∀ u ∈ Sᶜ, k5Row S u x) (⋃ u ∈ Sᶜ, k5Ks S u) :=
    DependsOn.forall_finset Sᶜ (k5Row S) (k5Ks S) fun u _ => k5Row_dep S u
  have hdis : Disjoint (↑(S ×ˢ S) : Set (Fin n × Fin n)) (⋃ u ∈ Sᶜ, k5Ks S u) := by
    refine Set.disjoint_iUnion₂_right.2 fun u hu => ?_
    rw [mem_compl] at hu
    unfold k5Ks
    rw [disjoint_coe, disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [mem_product, mem_union, mem_singleton] at h1 h2
    rcases h2 with ⟨rfl, -⟩ | ⟨-, rfl⟩
    · exact hu h1.1
    · exact hu h1.2
  unfold k5Ev
  rw [pr_and (s005_dep_allFalse _) hrows hdis, pr_allFalse, card_product,
    pr_forall_finset Sᶜ (k5Row S) (k5Ks S) (fun u _ => k5Row_dep S u) ?_]
  · rw [prod_congr rfl fun u hu => k5_pr_row S (mem_compl.1 hu), prod_const, card_compl,
      Fintype.card_fin, sq]
  · intro u hu u' hu' huu'
    rw [mem_compl] at hu hu'
    unfold k5Ks
    rw [disjoint_coe, disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [mem_product, mem_union, mem_singleton] at h1 h2
    rcases h1 with ⟨rfl, hb⟩ | ⟨ha, rfl⟩ <;> rcases h2 with ⟨h, hb'⟩ | ⟨ha', h⟩
    all_goals simp_all

/-- **The union bound**: `Pr(𝒢_n ↠ K_5) ≤ ∑_{s=1}^{n} C(n,s) q^{s²}(1 - q^s(1 - q^s))^{n-s}`. -/
theorem prob_K5_le (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    prob p (fun E : Config n => MapsOnto (rel E) K5) ≤ k5Sum p n := by
  classical
  set s : Finset (Finset (Fin n)) := univ.filter fun t => t.Nonempty
  set f : ℕ → ℝ := fun k => (1 - p) ^ (k ^ 2) * (1 - (1 - p) ^ k * (1 - (1 - p) ^ k)) ^ (n - k)
  calc prob p (fun E : Config n => MapsOnto (rel E) K5)
      ≤ prob p (fun E : Config n => ∃ t ∈ s, k5Ev t (fun uv => E uv.1 uv.2)) := by
        refine prob_mono hp hp1 fun E h => ?_
        obtain ⟨S, hne, hind, hout⟩ := k5_structure h
        refine ⟨S, by simpa [s] using hne, ?_, fun u hu => ?_⟩
        · rintro ⟨a, b⟩ hab
          simp only [mem_product] at hab
          have := hind a hab.1 b hab.2
          simpa [rel] using this
        · rw [mem_compl] at hu
          rintro ⟨h1, ⟨a, b⟩, hab, hx⟩
          simp only [mem_product, mem_singleton] at hab
          rcases hout u hu with ⟨v, hv, huv⟩ | hno
          · have := h1 (u, v) (by simp [hv])
            simp only [rel] at huv
            simp [huv] at this
          · obtain ⟨ha, rfl⟩ := hab
            exact hno a ha (by simpa [rel] using hx)
    _ ≤ ∑ t ∈ s, prob p (fun E : Config n => k5Ev t (fun uv => E uv.1 uv.2)) :=
        prob_exists_le hp hp1 _ _
    _ = ∑ t ∈ s, f t.card := by
        refine sum_congr rfl fun t _ => ?_
        rw [prob_eq_pr]
        exact k5_pr_ev t
    _ = ∑ k ∈ Icc 1 n, ∑ t ∈ s.filter (fun t => t.card = k), f t.card := by
        refine (sum_fiberwise_of_maps_to (fun t ht => ?_) _).symm
        have hne : t.Nonempty := by simpa [s] using ht
        have : t.card ≤ n := by simpa using card_le_univ t
        simp only [mem_Icc]
        exact ⟨card_pos.2 hne, this⟩
    _ = ∑ k ∈ Icc 1 n, (n.choose k : ℝ) * f k := by
        refine sum_congr rfl fun k hk => ?_
        have hk1 : 1 ≤ k := (mem_Icc.1 hk).1
        rw [sum_congr rfl fun t ht => by rw [(mem_filter.1 ht).2], sum_const, nsmul_eq_mul]
        congr 1
        have : s.filter (fun t => t.card = k) = powersetCard k (univ : Finset (Fin n)) := by
          ext t
          simp only [s, mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
          exact ⟨fun h => h.2, fun h => ⟨card_pos.1 (by omega), h⟩⟩
        rw [this, card_powersetCard, card_univ, Fintype.card_fin]
    _ = k5Sum p n := by
        unfold k5Sum
        refine sum_congr rfl fun k _ => ?_
        simp only [f]
        ring

/-- **S5** (monograph Theorem 4.7): for `0 < p < 1`, `K_5` is absent. -/
theorem S005 (hp0 : 0 < p) (hp1 : p < 1) : Absent p K5 :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (k5_sum_tendsto_zero hp0 hp1)
    (fun _ => prob_nonneg hp0.le hp1.le _) fun _ => prob_K5_le hp0.le hp1.le

/-- **S5**, the last claim: `χ_{K_5} ∈ ML^as \ ML^r`. -/
theorem S005_chi (hp0 : 0 < p) (hp1 : p < 1) :
    chi K5 ∈ MLas p (Option (Fin 2)) ∧ chi K5 ∉ MLr (Option (Fin 2)) :=
  ⟨(chi_mem_MLas_iff_absent hp0 hp1.le K5).2 (S005 hp0 hp1),
    (chi_notMem_MLr_iff K5).2 ⟨none, K5_central⟩⟩

/-- **S7** (monograph Theorem 4.9): for `0 < p < 1`, `K_9` is absent (via `K_9 = Z_2` and S173). -/
theorem S007 (hp0 : 0 < p) (hp1 : p < 1) : Absent p K9 := by
  rw [K9_eq_Zk]
  exact S173 hp0 hp1 (by norm_num)

/-- **S7**, the last claim: `χ_{K_9} ∈ ML^as \ ML^r`. -/
theorem S007_chi (hp0 : 0 < p) (hp1 : p < 1) :
    chi K9 ∈ MLas p (Option (Fin 2)) ∧ chi K9 ∉ MLr (Option (Fin 2)) :=
  ⟨(chi_mem_MLas_iff_absent hp0 hp1.le K9).2 (S007 hp0 hp1),
    (chi_notMem_MLr_iff K9).2 ⟨none, K9_central⟩⟩

end Modal
