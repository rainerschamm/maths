import Maths.Random.S143Defs

/-!
# S143, part 3: the probability of one configuration with the cap

The cap (`s143Cap`) concerns the arrows from the clusters of points without a D-child to the
outside points; `G⁺_ω` (`s187cGood`) concerns the arrows with head in `U`, and the arrows from
the clusters of points with a D-child to the outside points (the requirements (R3)). So the two
are independent (`s143_pr_good_split`), and by Markov's inequality the cap fails with probability
at most `∑_c n q^{k_c}/(capN + 1)` (`s143_pr_cap_ge`). With `s187c_pr_good_ge` this gives the
lower bound `s143_pr_good_ge`.
-/

namespace Modal.Random

open Finset Modal.S045

variable {n k : ℕ} {p : ℝ}
variable {RP : Option (Fin (k + 1)) → Option (Fin (k + 1)) → Prop} [DecidableRel RP]
variable {sc : S184Scheme k}

/-- The arrows `G⁺_ω` depends on. -/
def s143KG (sc : S184Scheme k) (ω : Fin (k + 1) → Finset (Fin n)) : Set (Fin n × Fin n) :=
  {i | i.2 ∈ s062U ω} ∪ {i | i.2 ∉ s062U ω ∧ ∃ c, sc.HasD c ∧ i.1 ∈ ω c.castSucc}

/-- The arrows the cap depends on. -/
def s143KC (sc : S184Scheme k) (ω : Fin (k + 1) → Finset (Fin n)) : Set (Fin n × Fin n) :=
  {i | i.2 ∉ s062U ω ∧ ∃ c, ¬ sc.HasD c ∧ i.1 ∈ ω c.castSucc}

lemma s143_H_KG {s : Fin (k + 1) → ℕ} {ω : Fin (k + 1) → Finset (Fin n)}
    (_hω : ω ∈ s062Cfg n s) (u : Fin n) (r : Fin (s184R sc)) {i : Fin n × Fin n}
    (hi : i ∈ s062H (s187cRq sc) ω u r) : i ∈ s143KG sc ω := by
  unfold s062H at hi
  split_ifs at hi with h
  · obtain ⟨-, h2⟩ := mem_product.1 hi
    exact Or.inl (s062_sub_U ω _ h2)
  · obtain ⟨h1, h2⟩ := mem_product.1 hi
    rw [mem_singleton] at h2
    by_cases hu : u ∈ s062U ω
    · left; change i.2 ∈ s062U ω; rw [h2]; exact hu
    · refine Or.inr ⟨by rw [h2]; exact hu, (s184rq sc r).1, ?_, h1⟩
      have := s184_rq_mem sc r
      simp only [s187cRq] at h
      rcases this with h' | h'
      · exact absurd h' h
      · exact h'

lemma s143_good_transfer {s : Fin (k + 1) → ℕ} {ω : Fin (k + 1) → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n s) (x y : Fin n × Fin n → Bool) (hxy : ∀ i ∈ s143KG sc ω, x i = y i)
    (hG : s187cGood RP sc ω x) : s187cGood RP sc ω y := by
  obtain ⟨hA, hR, hT⟩ := hG
  refine ⟨fun i hi => ?_, fun u r happ => ?_, fun c hc u hu => ?_⟩
  · have hi2 : i.2 ∈ s062U ω := by
      obtain ⟨a, b, -, -, hb⟩ := s184_mem_A.1 (show (i.1, i.2) ∈ s184A RP ω from hi)
      exact s062_sub_U ω _ hb
    rw [← hxy i (Or.inl hi2)]; exact hA i hi
  · obtain ⟨i, hi, hx⟩ := hR u r happ
    exact ⟨i, hi, (hxy i (s143_H_KG hω u r hi)) ▸ hx⟩
  · obtain ⟨w, hw, hx⟩ := hT c hc u hu
    exact ⟨w, hw, (hxy (u, w) (Or.inl (s062_sub_U ω _ hw))) ▸ hx⟩

lemma s143_dep_good {s : Fin (k + 1) → ℕ} {ω : Fin (k + 1) → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n s) : DependsOn (s187cGood RP sc ω) (s143KG sc ω) := fun x y hxy =>
  ⟨s143_good_transfer hω x y hxy, s143_good_transfer hω y x fun i hi => (hxy i hi).symm⟩

lemma s143_dep_cap (capN : ℕ) (ω : Fin (k + 1) → Finset (Fin n)) :
    DependsOn (s143Cap sc capN ω) (s143KC sc ω) := by
  classical
  intro x y hxy
  have e : ∀ c, ¬ sc.HasD c → s143Dout ω c x = s143Dout ω c y := by
    intro c hc
    unfold s143Dout
    refine Finset.filter_congr fun v hv => forall₂_congr fun w hw => ?_
    rw [hxy (w, v) ⟨(mem_sdiff.1 hv).2, c, hc, hw⟩]
  unfold s143Cap
  exact forall₂_congr fun c hc => by rw [e c hc]

lemma s143_disj {s : Fin (k + 1) → ℕ} {ω : Fin (k + 1) → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n s) : Disjoint (s143KG sc ω) (s143KC sc ω) := by
  rw [Set.disjoint_left]
  rintro i (h | ⟨-, c, hc, h1⟩) ⟨h2, c', hc', h1'⟩
  · exact h2 h
  · have : c.castSucc = c'.castSucc := s184_eq_of_mem hω h1 h1'
    rw [Fin.castSucc_inj] at this
    subst this
    exact hc' hc

/-- **Independence of the cap.** -/
theorem s143_pr_good_split {s : Fin (k + 1) → ℕ} {ω : Fin (k + 1) → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n s) (capN : ℕ) :
    pr p (s143Good RP sc capN ω) = pr p (s187cGood RP sc ω) * pr p (s143Cap sc capN ω) :=
  pr_and (s143_dep_good hω) (s143_dep_cap capN ω) (s143_disj hω)

/-- **The cap fails rarely** (Markov's inequality). -/
theorem s143_pr_cap_ge (hp : 0 ≤ p) (hp1 : p ≤ 1) {s : Fin (k + 1) → ℕ}
    {ω : Fin (k + 1) → Finset (Fin n)} (hω : ω ∈ s062Cfg n s) (capN : ℕ) :
    1 - ∑ c : Fin k, (n : ℝ) * (1 - p) ^ s c.castSucc / (capN + 1) ≤
      pr p (s143Cap sc capN ω) := by
  classical
  have hsub : ∀ x : Fin n × Fin n → Bool, ¬ s143Cap sc capN ω x →
      ∃ c ∈ (univ : Finset (Fin k)), (capN + 1 : ℝ) ≤ (s143Dout ω c x).card := by
    intro x hx
    simp only [s143Cap, not_forall, not_le] at hx
    obtain ⟨c, -, h⟩ := hx
    refine ⟨c, mem_univ _, ?_⟩
    exact_mod_cast h
  have hterm : ∀ c : Fin k, pr p (fun x : Fin n × Fin n → Bool =>
      (capN + 1 : ℝ) ≤ (s143Dout ω c x).card) ≤ (n : ℝ) * (1 - p) ^ s c.castSucc / (capN + 1) := by
    intro c
    have hm := Modal.S041.s041_markov (p := p) hp hp1 (univ \ s062U ω)
      (fun v (x : Fin n × Fin n → Bool) => ∀ w ∈ ω c.castSucc, x (w, v) = false)
      (fun _ => True) (c := (capN + 1 : ℝ)) (by positivity)
    refine le_trans (le_of_eq (pr_congr fun x => ?_))
      (hm.trans (div_le_div_of_nonneg_right ?_ (by positivity)))
    · simp only [s143Dout, true_and]
      constructor <;> intro h <;> convert h using 3 <;> (ext v; simp only [mem_filter])
    have hv : ∀ v : Fin n, pr p (fun x : Fin n × Fin n → Bool =>
        True ∧ ∀ w ∈ ω c.castSucc, x (w, v) = false) = (1 - p) ^ s c.castSucc := by
      intro v
      rw [show (fun x : Fin n × Fin n → Bool => True ∧ ∀ w ∈ ω c.castSucc, x (w, v) = false) =
          fun x => ∀ i ∈ ω c.castSucc ×ˢ {v}, x i = false from funext fun x => propext (by
            simp only [true_and, mem_product, mem_singleton, and_imp, Prod.forall]
            constructor
            · intro h a b ha hb; subst hb; exact h a ha
            · intro h w hw; exact h w v hw rfl), pr_allFalse, card_product, card_singleton,
        mul_one, (s062_mem_cfg.1 hω).1]
    rw [Finset.sum_congr rfl fun v _ => hv v, sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by linarith) _)
    have : (univ \ s062U ω).card ≤ n := (card_le_univ _).trans (by simp)
    exact_mod_cast this
  have h := (pr_mono hp hp1 hsub).trans ((pr_exists_le hp hp1 _ _).trans
    (Finset.sum_le_sum fun c _ => hterm c))
  have h2 := pr_add_not (p := p) (s143Cap sc capN ω)
  linarith

/-- **The probability of one configuration, from below.** -/
theorem s143_pr_good_ge (hp : 0 ≤ p) (hp1 : p ≤ 1) {s : Fin (k + 1) → ℕ}
    {ω : Fin (k + 1) → Finset (Fin n)} (hω : ω ∈ s062Cfg n s) {ε : ℝ}
    (hε : ∀ r, (1 - p) ^ s (s187cRq sc r).1 ≤ ε) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (capN : ℕ)
    (hcap : ∑ c : Fin k, (n : ℝ) * (1 - p) ^ s c.castSucc / (capN + 1) ≤ 1) :
    (1 - p) ^ (s184A RP ω).card * (((1 - ε) ^ (s184R sc * ∑ a, s a) *
        (1 - (s184R sc * ∑ a, s a : ℕ) * ε - (∑ a, s a : ℕ) * (1 - p) ^ s (Fin.last k))) *
        (1 - ∑ c : Fin k, (n : ℝ) * (1 - p) ^ s c.castSucc / (capN + 1))) *
      s062e0 (1 - p) s (s187cRq sc) ^ (n - ∑ a, s a) ≤ pr p (s143Good RP sc capN ω) := by
  rw [s143_pr_good_split hω capN]
  have h1 := s187c_pr_good_ge (RP := RP) hp hp1 hω hε hε0 hε1
  have h2 := s143_pr_cap_ge (sc := sc) hp hp1 hω capN
  have h0 : 0 ≤ 1 - ∑ c : Fin k, (n : ℝ) * (1 - p) ^ s c.castSucc / (capN + 1) := by linarith
  have hg0 : 0 ≤ pr p (s187cGood RP sc ω) := pr_nonneg hp hp1 _
  calc (1 - p) ^ (s184A RP ω).card * (((1 - ε) ^ (s184R sc * ∑ a, s a) *
        (1 - (s184R sc * ∑ a, s a : ℕ) * ε - (∑ a, s a : ℕ) * (1 - p) ^ s (Fin.last k))) *
        (1 - ∑ c : Fin k, (n : ℝ) * (1 - p) ^ s c.castSucc / (capN + 1))) *
        s062e0 (1 - p) s (s187cRq sc) ^ (n - ∑ a, s a)
      = ((1 - p) ^ (s184A RP ω).card * ((1 - ε) ^ (s184R sc * ∑ a, s a) *
        (1 - (s184R sc * ∑ a, s a : ℕ) * ε - (∑ a, s a : ℕ) * (1 - p) ^ s (Fin.last k))) *
        s062e0 (1 - p) s (s187cRq sc) ^ (n - ∑ a, s a)) *
        (1 - ∑ c : Fin k, (n : ℝ) * (1 - p) ^ s c.castSucc / (capN + 1)) := by ring
    _ ≤ pr p (s187cGood RP sc ω) * pr p (s143Cap sc capN ω) := by
        by_cases hX : 0 ≤ (1 - p) ^ (s184A RP ω).card * ((1 - ε) ^ (s184R sc * ∑ a, s a) *
          (1 - (s184R sc * ∑ a, s a : ℕ) * ε - (∑ a, s a : ℕ) * (1 - p) ^ s (Fin.last k))) *
          s062e0 (1 - p) s (s187cRq sc) ^ (n - ∑ a, s a)
        · exact mul_le_mul h1 h2 h0 hg0
        · push Not at hX
          exact (mul_nonpos_of_nonpos_of_nonneg hX.le h0).trans
            (mul_nonneg hg0 (pr_nonneg hp hp1 _))

end Modal.Random
