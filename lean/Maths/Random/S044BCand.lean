import Maths.Random.S059Tools

/-!
# S44 (monograph Theorem 7.10, one link of precise size): the candidates

The new step of the book's proof of Theorem 44, for fixed `n`.

* `s044b_Z Q R x`: the points of `R` that send no arrow into `Q` (the book's `Z(Q)`, inside `R`);
  `s044b_Hit P Q x`: every point of `P` sends an arrow into `Q`.
* `s044b_pr_Z_eq`, `s044b_pr_card_Z`: `|Z(Q) ∩ R|` is binomial: it equals `k` with probability
  exactly `C(|R|, k) π^k (1-π)^{|R|-k}`, `π = q^{|Q|}`.
* The candidates `s044b_S kr j` (`j < M`): the `M` consecutive blocks of `kr` points; `s044b_V`
  their union (the book's `V*`), `s044b_W` the other points.
* `s044b_Succ`: the candidate `j` is successful: (s1), (s2) every point of `V*` sends an arrow
  into `S^j`; (s3) exactly `ks` points outside `V*` send no arrow into `S^j`.
* `s044b_pr_none_le`: the candidates are successful independently (their conditions concern
  the arrows that end in `S^j`), so if each succeeds with probability at least `ρ`, then
  `Pr(no candidate is successful) ≤ exp(-ρ M)`.
-/

namespace Modal.S044B

open Modal Modal.Random Finset

variable {n : ℕ} {p : ℝ}

/-- The points of `R` that send no arrow into `Q`. -/
def s044b_Z (Q R : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Finset (Fin n) :=
  R.filter fun u => ∀ v ∈ Q, x (u, v) = false

/-- Every point of `P` sends an arrow into `Q`. -/
def s044b_Hit (P Q : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  ∀ u ∈ P, ∃ v ∈ Q, x (u, v) = true

lemma s044b_Z_subset (Q R : Finset (Fin n)) (x : Fin n × Fin n → Bool) : s044b_Z Q R x ⊆ R :=
  Finset.filter_subset _ _

lemma s044b_mem_Z {Q R : Finset (Fin n)} {x : Fin n × Fin n → Bool} {u : Fin n} :
    u ∈ s044b_Z Q R x ↔ u ∈ R ∧ ∀ v ∈ Q, x (u, v) = false := by
  simp [s044b_Z]

lemma s044b_Z_congr {Q R : Finset (Fin n)} {x y : Fin n × Fin n → Bool}
    (h : ∀ u ∈ R, ∀ v ∈ Q, x (u, v) = y (u, v)) : s044b_Z Q R x = s044b_Z Q R y := by
  unfold s044b_Z
  refine Finset.filter_congr fun u hu => ?_
  exact forall₂_congr fun v hv => by rw [h u hu v hv]

lemma s044b_Hit_congr {P Q : Finset (Fin n)} {x y : Fin n × Fin n → Bool}
    (h : ∀ u ∈ P, ∀ v ∈ Q, x (u, v) = y (u, v)) : s044b_Hit P Q x ↔ s044b_Hit P Q y := by
  unfold s044b_Hit
  refine forall₂_congr fun u hu => exists_congr fun v => and_congr_right fun hv => ?_
  rw [h u hu v hv]

/-- A point of `P` that sends no arrow into `Q`, outside `Z`, when `P` does not hit `Q`. -/
lemma s044b_hit_of_not_mem_Z {Q R : Finset (Fin n)} {x : Fin n × Fin n → Bool} {u : Fin n}
    (hu : u ∈ R) (h : u ∉ s044b_Z Q R x) : ∃ v ∈ Q, x (u, v) = true := by
  by_contra hc
  refine h (s044b_mem_Z.2 ⟨hu, fun v hv => ?_⟩)
  by_contra hx
  exact hc ⟨v, hv, by simpa using hx⟩

/-- The union bound for `Hit`. -/
lemma s044b_pr_not_hit_le (hp : 0 ≤ p) (hp1 : p ≤ 1) (P Q : Finset (Fin n)) :
    pr p (fun x => ¬ s044b_Hit P Q x) ≤ P.card * (1 - p) ^ Q.card := by
  calc pr p (fun x => ¬ s044b_Hit P Q x)
      ≤ pr p (fun x : Fin n × Fin n → Bool => ∃ u ∈ P, ∀ v ∈ Q, x (u, v) = false) :=
        pr_mono hp hp1 fun x h => by
          simp only [s044b_Hit, not_forall, not_exists, not_and, Bool.not_eq_true] at h
          obtain ⟨u, hu, h⟩ := h
          exact ⟨u, hu, h⟩
    _ ≤ ∑ u ∈ P, pr p (fun x : Fin n × Fin n → Bool => ∀ v ∈ Q, x (u, v) = false) :=
        pr_exists_le hp hp1 _ _
    _ = P.card * (1 - p) ^ Q.card := by
        rw [Finset.sum_congr rfl fun u _ => s055_pr_noSee u Q, Finset.sum_const, nsmul_eq_mul]

/-! ## The binomial law of `|Z|` -/

/-- The set `Z(Q) ∩ R` equals a given `T ⊆ R` with probability `π^{|T|}(1-π)^{|R|-|T|}`. -/
lemma s044b_pr_Z_eq (Q R T : Finset (Fin n)) (hT : T ⊆ R) :
    pr p (fun x => s044b_Z Q R x = T) =
      ((1 - p) ^ Q.card) ^ T.card * (1 - (1 - p) ^ Q.card) ^ (R.card - T.card) := by
  classical
  set B : Fin n → (Fin n × Fin n → Bool) → Prop := fun u x => ∀ v ∈ Q, x (u, v) = false
  have hev : ∀ x : Fin n × Fin n → Bool, s044b_Z Q R x = T ↔ ∀ u ∈ R, (B u x ↔ u ∈ T) := by
    intro x
    constructor
    · intro h u hu
      rw [← h, s044b_mem_Z]
      exact ⟨fun hB => ⟨hu, hB⟩, fun hB => hB.2⟩
    · intro h
      ext u
      rw [s044b_mem_Z]
      constructor
      · rintro ⟨hu, hB⟩; exact (h u hu).1 hB
      · intro hu; exact ⟨hT hu, (h u (hT hu)).2 hu⟩
  have hdep : ∀ u ∈ R, Random.DependsOn (fun x => (B u x ↔ u ∈ T))
      ({i | i.1 = u} : Set (Fin n × Fin n)) := by
    intro u _ x y hxy
    change (B u x ↔ u ∈ T) ↔ (B u y ↔ u ∈ T)
    have : B u x ↔ B u y := forall₂_congr fun v _ => by rw [hxy (u, v) rfl]
    rw [this]
  have hone : ∀ u ∈ R, pr p (fun x => (B u x ↔ u ∈ T)) =
      if u ∈ T then (1 - p) ^ Q.card else 1 - (1 - p) ^ Q.card := by
    intro u _
    have h1 : pr p (B u) = (1 - p) ^ Q.card := s055_pr_noSee u Q
    by_cases hu : u ∈ T
    · simp only [hu, ↓reduceIte]; rw [← h1]; exact pr_congr fun x => by simp only [iff_true]
    · simp only [hu, ↓reduceIte]; rw [← h1]
      have := pr_add_not (p := p) (B u)
      rw [eq_sub_iff_add_eq, add_comm, ← this]
      congr 1
      exact pr_congr fun x => by simp only [iff_false]
  rw [pr_congr hev, pr_forall_finset R _ (fun u => ({i | i.1 = u} : Set (Fin n × Fin n))) hdep
    (fun u _ u' _ huu' => Set.disjoint_left.2 fun i hi hi' => huu' (Eq.trans (Eq.symm hi) hi')),
    Finset.prod_congr rfl hone, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have e1 : R.filter (fun u => u ∈ T) = T := by
    ext u; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hT h, h⟩⟩
  have e2 : R.filter (fun u => u ∉ T) = R \ T := by
    ext u; simp [mem_filter, mem_sdiff]
  rw [e1, e2, Finset.card_sdiff_of_subset hT]

/-- `|Z(Q) ∩ R|` is binomial. -/
theorem s044b_pr_card_Z (Q R : Finset (Fin n)) (k : ℕ) :
    pr p (fun x => (s044b_Z Q R x).card = k) =
      (R.card.choose k : ℝ) * ((1 - p) ^ Q.card) ^ k *
        (1 - (1 - p) ^ Q.card) ^ (R.card - k) := by
  classical
  have h1 : pr p (fun x => (s044b_Z Q R x).card = k) =
      ∑ T ∈ R.powersetCard k, pr p (fun x => s044b_Z Q R x = T) := by
    unfold pr
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    beta_reduce
    by_cases hk : (s044b_Z Q R x).card = k
    · have hm : s044b_Z Q R x ∈ R.powersetCard k :=
        Finset.mem_powersetCard.2 ⟨s044b_Z_subset Q R x, hk⟩
      rw [Finset.sum_eq_single_of_mem _ hm (fun T _ hT => by simp [Ne.symm hT])]
      simp [hk]
    · rw [Finset.sum_eq_zero fun T hT => ?_]
      · simp [hk]
      · have : s044b_Z Q R x ≠ T := fun h => hk (h ▸ (Finset.mem_powersetCard.1 hT).2)
        simp [this]
  rw [h1, Finset.sum_congr rfl fun T hT => by
    rw [s044b_pr_Z_eq Q R T (Finset.mem_powersetCard.1 hT).1, (Finset.mem_powersetCard.1 hT).2]]
  rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_assoc]

/-! ## The candidates -/

/-- The `j`-th candidate: the points `j·kr, …, (j+1)·kr - 1`. -/
def s044b_S (kr j : ℕ) : Finset (Fin n) :=
  univ.filter fun v => j * kr ≤ v.val ∧ v.val < (j + 1) * kr

/-- The union `V*` of the candidates `j < M`. -/
def s044b_V (kr M : ℕ) : Finset (Fin n) := univ.filter fun v => v.val < M * kr

/-- The points outside `V*`. -/
def s044b_W (kr M : ℕ) : Finset (Fin n) := univ.filter fun v => M * kr ≤ v.val

lemma s044b_card_Ico {a b : ℕ} (hb : b ≤ n) :
    (univ.filter fun v : Fin n => a ≤ v.val ∧ v.val < b).card = b - a := by
  rw [← Nat.card_Ico a b, ← Finset.card_map Fin.valEmbedding]
  congr 1
  ext i
  simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Ico]
  constructor
  · rintro ⟨v, hv, rfl⟩; exact hv
  · intro hi; exact ⟨⟨i, lt_of_lt_of_le hi.2 hb⟩, hi, rfl⟩

lemma s044b_card_S {kr j : ℕ} (h : (j + 1) * kr ≤ n) : (s044b_S (n := n) kr j).card = kr := by
  unfold s044b_S
  rw [s044b_card_Ico h, Nat.add_mul, one_mul, Nat.add_sub_cancel_left]

lemma s044b_card_V {kr M : ℕ} (h : M * kr ≤ n) : (s044b_V (n := n) kr M).card = M * kr := by
  have e : s044b_V (n := n) kr M = univ.filter fun v : Fin n => 0 ≤ v.val ∧ v.val < M * kr := by
    unfold s044b_V; ext v; simp
  rw [e, s044b_card_Ico h, Nat.sub_zero]

lemma s044b_card_W (kr M : ℕ) : (s044b_W (n := n) kr M).card = n - M * kr := by
  have e : s044b_W (n := n) kr M = univ.filter fun v : Fin n => M * kr ≤ v.val ∧ v.val < n := by
    unfold s044b_W; ext v; simp
  rw [e, s044b_card_Ico le_rfl]

lemma s044b_S_subset_V {kr M j : ℕ} (hj : j < M) : s044b_S (n := n) kr j ⊆ s044b_V kr M := by
  intro v hv
  simp only [s044b_S, s044b_V, mem_filter, mem_univ, true_and] at hv ⊢
  exact lt_of_lt_of_le hv.2 (Nat.mul_le_mul_right kr hj)

lemma s044b_V_disj_W (kr M : ℕ) : Disjoint (s044b_V (n := n) kr M) (s044b_W kr M) := by
  refine Finset.disjoint_left.2 fun v hv hw => ?_
  simp only [s044b_V, s044b_W, mem_filter, mem_univ, true_and] at hv hw
  omega

lemma s044b_V_union_W (kr M : ℕ) (v : Fin n) : v ∈ s044b_V kr M ∨ v ∈ s044b_W kr M := by
  simp only [s044b_V, s044b_W, mem_filter, mem_univ, true_and]
  omega

lemma s044b_S_disj {kr j j' : ℕ} (h : j ≠ j') :
    Disjoint (s044b_S (n := n) kr j) (s044b_S kr j') := by
  refine Finset.disjoint_left.2 fun v hv hv' => h ?_
  simp only [s044b_S, mem_filter, mem_univ, true_and] at hv hv'
  rw [← Nat.div_eq_of_lt_le hv.1 hv.2, ← Nat.div_eq_of_lt_le hv'.1 hv'.2]

/-- The candidate `j` is successful. -/
def s044b_Succ (kr M ks j : ℕ) (x : Fin n × Fin n → Bool) : Prop :=
  s044b_Hit (s044b_V kr M) (s044b_S kr j) x ∧
    (s044b_Z (s044b_S kr j) (s044b_W kr M) x).card = ks

lemma s044b_succ_dependsOn (kr M ks j : ℕ) :
    Random.DependsOn (s044b_Succ (n := n) kr M ks j)
      ({i | i.2 ∈ s044b_S (n := n) kr j} : Set (Fin n × Fin n)) := by
  intro x y hxy
  unfold s044b_Succ
  rw [s044b_Hit_congr (x := x) (y := y) fun u _ v hv => hxy (u, v) hv,
    s044b_Z_congr (x := x) (y := y) fun u _ v hv => hxy (u, v) hv]

lemma s044b_pr_le_one (hp : 0 ≤ p) (hp1 : p ≤ 1) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : (ι → Bool) → Prop) : pr p A ≤ 1 := by
  have h1 := pr_add_not (p := p) A
  have h2 := pr_nonneg hp hp1 (fun x => ¬ A x)
  linarith

/-- The probability that a candidate is successful: (s1), (s2) and (s3) concern different
arrows. -/
theorem s044b_pr_succ_ge (hp : 0 ≤ p) (hp1 : p ≤ 1) {kr M ks j : ℕ} (hM : M * kr ≤ n)
    (hj : j < M) :
    (1 - M * kr * (1 - p) ^ kr) * ((n - M * kr).choose ks * ((1 - p) ^ kr) ^ ks *
      (1 - (1 - p) ^ kr) ^ (n - M * kr - ks)) ≤ pr p (s044b_Succ (n := n) kr M ks j) := by
  have hjn : (j + 1) * kr ≤ n := (Nat.mul_le_mul_right kr hj).trans hM
  have hS := s044b_card_S (n := n) hjn
  have hand := pr_and (p := p)
    (A := s044b_Hit (s044b_V (n := n) kr M) (s044b_S kr j))
    (B := fun x => (s044b_Z (s044b_S (n := n) kr j) (s044b_W kr M) x).card = ks)
    (K := {i | i.1 ∈ s044b_V (n := n) kr M}) (K' := {i | i.1 ∈ s044b_W (n := n) kr M})
    (fun x y hxy => s044b_Hit_congr fun u hu v _ => hxy (u, v) hu)
    (fun x y hxy => by
      change (s044b_Z _ _ x).card = ks ↔ (s044b_Z _ _ y).card = ks
      rw [s044b_Z_congr (x := x) (y := y) fun u hu v _ => hxy (u, v) hu])
    (Set.disjoint_left.2 fun i hi hi' =>
      Finset.disjoint_left.1 (s044b_V_disj_W kr M) hi hi')
  have h1 : 1 - M * kr * (1 - p) ^ kr ≤
      pr p (s044b_Hit (s044b_V (n := n) kr M) (s044b_S kr j)) := by
    have := s044b_pr_not_hit_le (p := p) hp hp1 (s044b_V (n := n) kr M) (s044b_S kr j)
    rw [s044b_card_V hM, hS] at this
    have h2 := pr_add_not (p := p) (s044b_Hit (s044b_V (n := n) kr M) (s044b_S kr j))
    push_cast at this
    linarith
  have h3 := s044b_pr_card_Z (p := p) (s044b_S (n := n) kr j) (s044b_W kr M) ks
  rw [hS, s044b_card_W] at h3
  have h4 : 0 ≤ pr p (fun x => (s044b_Z (s044b_S (n := n) kr j) (s044b_W kr M) x).card = ks) :=
    pr_nonneg hp hp1 _
  change _ ≤ pr p (fun x => s044b_Hit (s044b_V kr M) (s044b_S kr j) x ∧
    (s044b_Z (s044b_S kr j) (s044b_W kr M) x).card = ks)
  rw [hand, ← h3]
  exact mul_le_mul_of_nonneg_right h1 h4

/-- **No candidate is successful** with probability at most `exp(-ρ M)`, if each one is
successful with probability at least `ρ`: the candidates are independent. -/
theorem s044b_pr_none_le (hp : 0 ≤ p) (hp1 : p ≤ 1) (kr M ks : ℕ) {ρ : ℝ}
    (hρ : ∀ j < M, ρ ≤ pr p (s044b_Succ (n := n) kr M ks j)) :
    pr p (fun x => ∀ j ∈ range M, ¬ s044b_Succ (n := n) kr M ks j x) ≤ Real.exp (-(ρ * M)) := by
  rw [pr_forall_finset (range M) (fun j x => ¬ s044b_Succ (n := n) kr M ks j x)
    (fun j => ({i | i.2 ∈ s044b_S (n := n) kr j} : Set (Fin n × Fin n)))
    (fun j _ => (s044b_succ_dependsOn kr M ks j).not)
    (fun j _ j' _ hjj' => Set.disjoint_left.2 fun i hi hi' =>
      Finset.disjoint_left.1 (s044b_S_disj hjj') hi hi')]
  calc ∏ j ∈ range M, pr p (fun x => ¬ s044b_Succ (n := n) kr M ks j x)
      ≤ ∏ _j ∈ range M, Real.exp (-ρ) := by
        refine Finset.prod_le_prod₀ (fun j _ => pr_nonneg hp hp1 _) fun j hj => ?_
        have h1 := pr_add_not (p := p) (s044b_Succ (n := n) kr M ks j)
        have h2 := hρ j (Finset.mem_range.1 hj)
        have h3 := Real.add_one_le_exp (-ρ)
        linarith
    _ = Real.exp (-(ρ * M)) := by
        rw [Finset.prod_const, Finset.card_range, ← Real.exp_natCast_mul]
        congr 1; ring

end Modal.S044B
