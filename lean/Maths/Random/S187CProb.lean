import Maths.Random.S187CDefs

/-!
# S187C, part 2: the probability of one configuration, and the number of configurations

`s187c_pr_good_ge`: `Pr(G⁺_ω) ≥ q^{|A|} (1-ε)^{Rt} (1 - Rtε - t q^j) e₀^{n-t}` (`t` the total
size, `j = |P_t|`): the outside part as in Theorem 184 (`s062_pr_good_ge`); the requirements of
the points of the clusters, including the new one (every point of a cluster of a point that sees
`t` sends an arrow into `P_t`), are arrows with both ends in `U` and outside `A`, independent of
the outside part, and fail with probability at most `Rtε + t q^j` (union bound). This is the
book's "the requirement that the `O(L)` points of the small clusters send an arrow into `P_t`
fails with probability `O(L 2^{-j})`".

`s187c_card_cfg_ge`: `|Cfg⁺| ≥ |Cfg| C(n - t, j)` (add `P_t` outside `U`); `s187c_e0`: `e₀` is
unchanged (no requirement concerns `P_t`).
-/

namespace Modal.Random

open Finset Modal.S045

variable {n k : ℕ} {p : ℝ}
variable {RP : Option (Fin (k + 1)) → Option (Fin (k + 1)) → Prop} [DecidableRel RP]
variable {sc : S184Scheme k}

/-- The outside part of `G⁺_ω`. -/
def s187cGood1 (RP : Option (Fin (k + 1)) → Option (Fin (k + 1)) → Prop) [DecidableRel RP]
    (sc : S184Scheme k) (ω : Fin (k + 1) → Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  (∀ i ∈ s184A RP ω, x i = false) ∧
    ∀ ur ∈ (univ \ s062U ω) ×ˢ (univ : Finset (Fin (s184R sc))),
      ∃ i ∈ s062H (s187cRq sc) ω ur.1 ur.2, x i = true

/-- The inner requirements of the scheme. -/
noncomputable def s187cM (RP : Option (Fin (k + 1)) → Option (Fin (k + 1)) → Prop)
    (sc : S184Scheme k) (ω : Fin (k + 1) → Finset (Fin n)) :
    Finset (Fin n × Fin (s184R sc)) := by
  classical
  exact (s062U ω ×ˢ univ).filter fun ur => s184App RP ω ur.1 (s187cRq sc ur.2)

/-- The inner part: the requirements of the points of the clusters, and (R2) for `t` there. -/
def s187cInner (RP : Option (Fin (k + 1)) → Option (Fin (k + 1)) → Prop) (sc : S184Scheme k)
    (ω : Fin (k + 1) → Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  (∀ ur ∈ s187cM RP sc ω, ∃ i ∈ s062H (s187cRq sc) ω ur.1 ur.2, x i = true) ∧
  (∀ c, RP (some c) (some (Fin.last k)) → ∀ u ∈ ω c, ∃ w ∈ ω (Fin.last k), x (u, w) = true)

omit [DecidableRel RP] in
lemma s187c_mem_M {ω : Fin (k + 1) → Finset (Fin n)} {ur : Fin n × Fin (s184R sc)} :
    ur ∈ s187cM RP sc ω ↔ ur.1 ∈ s062U ω ∧ s184App RP ω ur.1 (s187cRq sc ur.2) := by
  classical
  simp [s187cM]

lemma s187c_good_iff (ω : Fin (k + 1) → Finset (Fin n)) (x : Fin n × Fin n → Bool) :
    s187cGood RP sc ω x ↔ s187cGood1 RP sc ω x ∧ s187cInner RP sc ω x := by
  constructor
  · rintro ⟨hA, hR, hT⟩
    refine ⟨⟨hA, fun ur hur => hR _ _ fun c hc => ?_⟩,
      fun ur hur => hR _ _ (s187c_mem_M.1 hur).2, hT⟩
    simp only [mem_product, mem_sdiff, mem_univ, true_and, and_true] at hur
    exact absurd (s062_sub_U ω c hc) hur
  · rintro ⟨⟨hA, hO⟩, hI, hT⟩
    refine ⟨hA, fun u r happ => ?_, hT⟩
    by_cases hu : u ∈ s062U ω
    · exact hI (u, r) (s187c_mem_M.2 ⟨hu, happ⟩)
    · exact hO (u, r) (by simp [hu])

/-- An applicable inner requirement uses no forbidden arrow. -/
lemma s187c_H_notA {s : Fin (k + 1) → ℕ} {ω : Fin (k + 1) → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n s) {u : Fin n} {r : Fin (s184R sc)}
    (happ : s184App RP ω u (s187cRq sc r)) {i : Fin n × Fin n}
    (hi : i ∈ s062H (s187cRq sc) ω u r) : i ∉ s184A RP ω := by
  obtain ⟨a, b⟩ := i
  intro hA
  obtain ⟨a', b', hab, ha, hb⟩ := s184_mem_A.1 hA
  unfold s062H at hi
  unfold s184App at happ
  split_ifs at hi with h
  · obtain ⟨h1, h2⟩ := mem_product.1 hi
    rw [mem_singleton] at h1; subst h1
    have := happ a' ha
    simp only [h, ↓reduceIte] at this
    rw [s184_eq_of_mem hω hb h2] at hab
    exact hab this
  · obtain ⟨h1, h2⟩ := mem_product.1 hi
    rw [mem_singleton] at h2; subst h2
    have := happ b' hb
    simp only [h, Bool.false_eq_true, ↓reduceIte] at this
    rw [s184_eq_of_mem hω ha h1] at hab
    exact hab this

/-- **The probability of one configuration, from below.** -/
theorem s187c_pr_good_ge (hp : 0 ≤ p) (hp1 : p ≤ 1) {s : Fin (k + 1) → ℕ}
    {ω : Fin (k + 1) → Finset (Fin n)} (hω : ω ∈ s062Cfg n s) {ε : ℝ}
    (hε : ∀ r, (1 - p) ^ s (s187cRq sc r).1 ≤ ε) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (1 - p) ^ (s184A RP ω).card * ((1 - ε) ^ (s184R sc * ∑ a, s a) *
        (1 - (s184R sc * ∑ a, s a : ℕ) * ε - (∑ a, s a : ℕ) * (1 - p) ^ s (Fin.last k))) *
      s062e0 (1 - p) s (s187cRq sc) ^ (n - ∑ a, s a) ≤ pr p (s187cGood RP sc ω) := by
  classical
  set q := 1 - p with hq
  have hq0 : 0 ≤ q := by linarith
  have hq1 : q ≤ 1 := by linarith
  set U := s062U ω with hU
  set T := ∑ a, s a with hT
  -- the outside part
  let D1 : S062Data n (k + 1) (s184R sc) :=
    { s := s, a0 := sc.s.castSucc, rq := s187cRq sc, A := s184A RP, Good := s187cGood1 RP sc }
  have h1 := s062_pr_good_ge hp hp1 D1 (s187c_rq_inj sc) hω ((univ \ U) ×ˢ univ)
    (fun u hu r => mem_product.2 ⟨mem_sdiff.2 ⟨mem_univ _, hu⟩, mem_univ _⟩)
    (fun ur hur _ => (mem_sdiff.1 (mem_product.1 hur).1).2)
    (fun ur hur => by
      refine Finset.disjoint_left.2 fun i hiA hiH => ?_
      simp only [mem_product, mem_sdiff, mem_univ, true_and, and_true] at hur
      obtain ⟨a, b⟩ := i
      obtain ⟨a', b', -, ha, hb⟩ := s184_mem_A.1 hiA
      simp only [D1, s062H] at hiH
      split_ifs at hiH
      · obtain ⟨h1, -⟩ := mem_product.1 hiH
        rw [mem_singleton] at h1; subst h1; exact hur (s062_sub_U ω _ ha)
      · obtain ⟨-, h2⟩ := mem_product.1 hiH
        rw [mem_singleton] at h2; subst h2; exact hur (s062_sub_U ω _ hb))
    (fun x => Iff.rfl) hε hε0 hε1
  -- independence of the two parts
  set K1 : Set (Fin n × Fin n) := ↑(s184A RP ω) ∪ {i | i.1 ∉ U ∨ i.2 ∉ U} with hK1
  set K2 : Set (Fin n × Fin n) := {i | i.1 ∈ U ∧ i.2 ∈ U ∧ i ∉ s184A RP ω} with hK2
  have hd1 : DependsOn (s187cGood1 RP sc ω) K1 := by
    intro x y hxy
    have hA : ∀ i ∈ s184A RP ω, x i = y i := fun i hi => hxy i (Or.inl hi)
    have hH : ∀ ur ∈ (univ \ U) ×ˢ (univ : Finset (Fin (s184R sc))),
        ∀ i ∈ s062H (s187cRq sc) ω ur.1 ur.2, x i = y i := by
      intro ur hur i hi
      simp only [mem_product, mem_sdiff, mem_univ, true_and, and_true] at hur
      refine hxy i (Or.inr ?_)
      unfold s062H at hi
      split_ifs at hi
      · obtain ⟨h1, -⟩ := mem_product.1 hi; rw [mem_singleton] at h1
        exact Or.inl (h1 ▸ hur)
      · obtain ⟨-, h2⟩ := mem_product.1 hi; rw [mem_singleton] at h2
        exact Or.inr (h2 ▸ hur)
    unfold s187cGood1
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun i hi => (hA i hi) ▸ h1 i hi, fun ur hur => ?_⟩
      obtain ⟨i, hi, hx⟩ := h2 ur hur
      exact ⟨i, hi, (hH ur hur i hi) ▸ hx⟩
    · rintro ⟨h1, h2⟩
      refine ⟨fun i hi => (hA i hi).symm ▸ h1 i hi, fun ur hur => ?_⟩
      obtain ⟨i, hi, hx⟩ := h2 ur hur
      exact ⟨i, hi, (hH ur hur i hi).symm ▸ hx⟩
  have hd2 : DependsOn (s187cInner RP sc ω) K2 := by
    intro x y hxy
    have hH : ∀ ur ∈ s187cM RP sc ω, ∀ i ∈ s062H (s187cRq sc) ω ur.1 ur.2, x i = y i := by
      intro ur hur i hi
      obtain ⟨hu, happ⟩ := s187c_mem_M.1 hur
      refine hxy i ⟨?_, ?_, s187c_H_notA hω happ hi⟩ <;>
      · unfold s062H at hi
        split_ifs at hi
        · obtain ⟨h1, h2⟩ := mem_product.1 hi; rw [mem_singleton] at h1
          first | exact h1 ▸ hu | exact s062_sub_U ω _ h2
        · obtain ⟨h1, h2⟩ := mem_product.1 hi; rw [mem_singleton] at h2
          first | exact h2 ▸ hu | exact s062_sub_U ω _ h1
    have hT' : ∀ c, RP (some c) (some (Fin.last k)) → ∀ u ∈ ω c, ∀ w ∈ ω (Fin.last k),
        x (u, w) = y (u, w) := by
      intro c hc u hu w hw
      refine hxy _ ⟨s062_sub_U ω c hu, s062_sub_U ω _ hw, fun hA => ?_⟩
      obtain ⟨a', b', hab, ha, hb⟩ := s184_mem_A.1 hA
      rw [s184_eq_of_mem hω ha hu, s184_eq_of_mem hω hb hw] at hab
      exact hab hc
    unfold s187cInner
    constructor
    · rintro ⟨h, hT⟩
      refine ⟨fun ur hur => ?_, fun c hc u hu => ?_⟩
      · obtain ⟨i, hi, hx⟩ := h ur hur
        exact ⟨i, hi, (hH ur hur i hi) ▸ hx⟩
      · obtain ⟨w, hw, hx⟩ := hT c hc u hu
        exact ⟨w, hw, (hT' c hc u hu w hw) ▸ hx⟩
    · rintro ⟨h, hT⟩
      refine ⟨fun ur hur => ?_, fun c hc u hu => ?_⟩
      · obtain ⟨i, hi, hx⟩ := h ur hur
        exact ⟨i, hi, (hH ur hur i hi).symm ▸ hx⟩
      · obtain ⟨w, hw, hx⟩ := hT c hc u hu
        exact ⟨w, hw, (hT' c hc u hu w hw).symm ▸ hx⟩
  have hdisj : Disjoint K1 K2 := by
    rw [Set.disjoint_left]
    rintro i (hi | hi) ⟨h1, h2, h3⟩
    · exact h3 hi
    · rcases hi with hi | hi
      · exact hi h1
      · exact hi h2
  have hsplit : pr p (s187cGood RP sc ω) =
      pr p (s187cGood1 RP sc ω) * pr p (s187cInner RP sc ω) := by
    rw [pr_congr (s187c_good_iff ω)]
    exact pr_and hd1 hd2 hdisj
  -- the inner part
  have hUc : U.card = T := s062_card_U hω
  have hin1 : pr p (fun x : Fin n × Fin n → Bool => ¬ ∀ ur ∈ s187cM RP sc ω,
      ∃ i ∈ s062H (s187cRq sc) ω ur.1 ur.2, x i = true) ≤ (s184R sc * T : ℕ) * ε := by
    have hsub : ∀ x : Fin n × Fin n → Bool, (¬ ∀ ur ∈ s187cM RP sc ω,
        ∃ i ∈ s062H (s187cRq sc) ω ur.1 ur.2, x i = true) → ∃ ur ∈ s187cM RP sc ω,
        ∀ i ∈ s062H (s187cRq sc) ω ur.1 ur.2, x i = false := by
      intro x hx
      push Not at hx
      obtain ⟨ur, hur, h⟩ := hx
      exact ⟨ur, hur, fun i hi => by simpa using h i hi⟩
    have h2 := (pr_mono hp hp1 hsub).trans ((pr_exists_le hp hp1 (s187cM RP sc ω)
      (fun ur (x : Fin n × Fin n → Bool) =>
        ∀ i ∈ s062H (s187cRq sc) ω ur.1 ur.2, x i = false)).trans
        ((Finset.sum_le_sum (fun ur _ => by
          show pr p (fun x => ∀ i ∈ s062H (s187cRq sc) ω ur.1 ur.2, x i = false) ≤ ε
          rw [pr_allFalse, s062_card_H hω]; exact hε ur.2)).trans
          (le_of_eq (by simp : ∑ _ur ∈ s187cM RP sc ω, ε = (s187cM RP sc ω).card * ε))))
    have hM : ((s187cM RP sc ω).card : ℝ) ≤ (s184R sc * T : ℕ) := by
      have : (s187cM RP sc ω).card ≤ (U ×ˢ (univ : Finset (Fin (s184R sc)))).card :=
        card_le_card (filter_subset _ _)
      rw [card_product, card_univ, Fintype.card_fin, hUc] at this
      exact_mod_cast this.trans (le_of_eq (mul_comm _ _))
    have : ((s187cM RP sc ω).card : ℝ) * ε ≤ (s184R sc * T : ℕ) * ε :=
      mul_le_mul_of_nonneg_right hM hε0
    linarith
  have hin2 : pr p (fun x : Fin n × Fin n → Bool =>
      ¬ ∀ c, RP (some c) (some (Fin.last k)) → ∀ u ∈ ω c,
      ∃ w ∈ ω (Fin.last k), x (u, w) = true) ≤ (T : ℝ) * q ^ s (Fin.last k) := by
    have hsub : ∀ x : Fin n × Fin n → Bool, (¬ ∀ c, RP (some c) (some (Fin.last k)) → ∀ u ∈ ω c,
        ∃ w ∈ ω (Fin.last k), x (u, w) = true) →
        ∃ u ∈ U, ∀ i ∈ {u} ×ˢ ω (Fin.last k), x i = false := by
      intro x hx
      push Not at hx
      obtain ⟨c, -, u, hu, h⟩ := hx
      refine ⟨u, s062_sub_U ω c hu, fun i hi => ?_⟩
      obtain ⟨h1, h2⟩ := mem_product.1 hi
      rw [mem_singleton] at h1
      have := h i.2 h2
      rw [show i = (u, i.2) from Prod.ext h1 rfl]; simpa using this
    have hcard : ∀ u : Fin n, ({u} ×ˢ ω (Fin.last k)).card = s (Fin.last k) := fun u => by
      rw [card_product, card_singleton, one_mul, (s062_mem_cfg.1 hω).1]
    have h5 := pr_exists_le hp hp1 U
      (fun u (x : Fin n × Fin n → Bool) => ∀ i ∈ {u} ×ˢ ω (Fin.last k), x i = false)
    have h6 : ∑ u ∈ U, pr p (fun x : Fin n × Fin n → Bool =>
        ∀ i ∈ {u} ×ˢ ω (Fin.last k), x i = false) = (T : ℝ) * q ^ s (Fin.last k) := by
      rw [Finset.sum_congr rfl fun u _ => by rw [pr_allFalse, hcard u], sum_const,
        nsmul_eq_mul, hUc]
    exact (pr_mono hp hp1 hsub).trans (h5.trans h6.le)
  have hinner : 1 - (s184R sc * T : ℕ) * ε - (T : ℝ) * q ^ s (Fin.last k) ≤
      pr p (s187cInner RP sc ω) := by
    have h3 := pr_add_not (p := p) (s187cInner RP sc ω)
    have h4 : pr p (fun x => ¬ s187cInner RP sc ω x) ≤
        pr p (fun x : Fin n × Fin n → Bool => ¬ ∀ ur ∈ s187cM RP sc ω,
          ∃ i ∈ s062H (s187cRq sc) ω ur.1 ur.2, x i = true) +
        pr p (fun x : Fin n × Fin n → Bool => ¬ ∀ c, RP (some c) (some (Fin.last k)) → ∀ u ∈ ω c,
          ∃ w ∈ ω (Fin.last k), x (u, w) = true) := by
      refine (pr_mono hp hp1 (B := fun x => (¬ ∀ ur ∈ s187cM RP sc ω,
          ∃ i ∈ s062H (s187cRq sc) ω ur.1 ur.2, x i = true) ∨
        ¬ ∀ c, RP (some c) (some (Fin.last k)) → ∀ u ∈ ω c,
          ∃ w ∈ ω (Fin.last k), x (u, w) = true) fun x hx => ?_).trans
        (pr_or_le hp hp1 _ _)
      unfold s187cInner at hx
      tauto
    linarith
  -- combine
  rw [hsplit]
  have h1' : q ^ (s184A RP ω).card * (1 - ε) ^ (s184R sc * T) *
      s062e0 q s (s187cRq sc) ^ (n - T) ≤ pr p (s187cGood1 RP sc ω) := h1
  have hnn : 0 ≤ q ^ (s184A RP ω).card * (1 - ε) ^ (s184R sc * T) *
      s062e0 q s (s187cRq sc) ^ (n - T) := by
    have := s062e0_nonneg hq0 hq1 s (s187cRq sc)
    have : 0 ≤ 1 - ε := by linarith
    positivity
  have hi0 : 0 ≤ pr p (s187cInner RP sc ω) := pr_nonneg hp hp1 _
  calc q ^ (s184A RP ω).card * ((1 - ε) ^ (s184R sc * T) *
        (1 - (s184R sc * T : ℕ) * ε - (T : ℕ) * q ^ s (Fin.last k))) *
        s062e0 q s (s187cRq sc) ^ (n - T)
      = (q ^ (s184A RP ω).card * (1 - ε) ^ (s184R sc * T) *
        s062e0 q s (s187cRq sc) ^ (n - T)) *
          (1 - (s184R sc * T : ℕ) * ε - (T : ℝ) * q ^ s (Fin.last k)) := by
        ring
    _ ≤ pr p (s187cGood1 RP sc ω) * pr p (s187cInner RP sc ω) := by
        by_cases h0 : 0 ≤ 1 - ((s184R sc * T : ℕ) : ℝ) * ε - (T : ℝ) * q ^ s (Fin.last k)
        · exact mul_le_mul h1' hinner h0 (pr_nonneg hp hp1 _)
        · push Not at h0
          exact (mul_nonpos_of_nonneg_of_nonpos hnn h0.le).trans
            (mul_nonneg (pr_nonneg hp hp1 _) hi0)

/-! ## The number of configurations and `e₀` -/

/-- **`|Cfg⁺| ≥ |Cfg| C(n - t, j)`.** -/
theorem s187c_card_cfg_ge (j : ℕ) (kk : Fin k → ℕ) :
    ((s062Cfg n kk).card : ℝ) * ((n - ∑ c, kk c).choose j : ℕ) ≤
      ((s062Cfg n (s187cS j kk)).card : ℝ) := by
  classical
  set S := (s062Cfg n kk).sigma fun ω => powersetCard j (univ \ s062U ω) with hS
  have hSc : S.card = (s062Cfg n kk).card * (n - ∑ c, kk c).choose j := by
    rw [hS, card_sigma]
    rw [Finset.sum_congr rfl (g := fun _ => (n - ∑ c, kk c).choose j)]
    · rw [sum_const, smul_eq_mul]
    · intro ω hω
      rw [card_powersetCard, card_sdiff, inter_univ, card_univ, Fintype.card_fin,
        s062_card_U hω]
  set f : (Σ _ω : Fin k → Finset (Fin n), Finset (Fin n)) → (Fin (k + 1) → Finset (Fin n)) :=
    fun p => Fin.lastCases p.2 p.1 with hf
  have hmaps : ∀ p ∈ S, f p ∈ s062Cfg n (s187cS j kk) := by
    rintro ⟨ω, P⟩ hp
    rw [hS, mem_sigma] at hp
    obtain ⟨hω, hP⟩ := hp
    obtain ⟨hc, hd⟩ := s062_mem_cfg.1 hω
    obtain ⟨hPs, hPc⟩ := mem_powersetCard.1 hP
    have hPU : ∀ c, Disjoint P (ω c) := fun c => Finset.disjoint_left.2 fun v hv hv' =>
      (mem_sdiff.1 (hPs hv)).2 (s062_sub_U ω c hv')
    refine s062_mem_cfg.2 ⟨fun a => ?_, fun a b hab => ?_⟩
    · induction a using Fin.lastCases with
      | last => simp [hf, hPc]
      | cast a => simp [hf, hc]
    · induction a using Fin.lastCases with
      | last =>
        induction b using Fin.lastCases with
        | last => exact absurd rfl hab
        | cast b => simpa [hf] using hPU b
      | cast a =>
        induction b using Fin.lastCases with
        | last => simpa [hf] using (hPU a).symm
        | cast b =>
          simp only [hf, Fin.lastCases_castSucc]
          exact hd a b fun h => hab (by rw [h])
  have hinj : Set.InjOn f S := by
    rintro ⟨ω, P⟩ - ⟨ω', P'⟩ - h
    have h1 : P = P' := by simpa [hf] using congrFun h (Fin.last k)
    have h2 : ω = ω' := funext fun c => by simpa [hf] using congrFun h c.castSucc
    subst h1 h2; rfl
  have := card_le_card_of_injOn f hmaps hinj
  rw [hSc] at this
  exact_mod_cast this

/-- `e₀` does not change. -/
lemma s187c_e0 (q : ℝ) (j : ℕ) (kk : Fin k → ℕ) :
    s062e0 q (s187cS j kk) (s187cRq sc) = s062e0 q kk (s184rq sc) := by
  unfold s062e0
  refine Finset.prod_congr rfl fun r _ => ?_
  simp [s187cRq]

end Modal.Random
