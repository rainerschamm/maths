import Maths.Random.S212Tile

/-!
# S212: the failure events given `D_σ`, part 1

The conditions of `H_σ` that concern the arrows with an end in `S ∪ {x₀}` (the book's (p),
(s), the sizes of `S₁` and of the small sets, the counts behind (h1) and (h2), and (h0)), each
bounded by a multiple of `P(D_σ)`. Chebyshev replaces the book's Hoeffding and Chernoff
bounds (as in S207); constants are not needed.
-/

namespace Modal.S212

open Finset Modal.Random

variable {n : ℕ} {S : Finset (Fin n)} {x0 r : Fin n}

local notation "β" => Modal.S207.beta

section defs

variable (S : Finset (Fin n)) (x0 r : Fin n)

open Classical in
/-- `S₁`. -/
noncomputable def S1set (x : St n) : Finset (Fin n) := S.filter fun s => x (s, x0) = true

open Classical in
/-- The small set `j`. -/
noncomputable def smallSet (j : Sm) (x : St n) : Finset (Fin n) :=
  (OutF S x0 r).filter fun v => smallIdx S x0 r x v = some j

open Classical in
/-- The points outside that are in no small set and miss `S₁` or `S₀`. -/
noncomputable def B10set (x : St n) : Finset (Fin n) :=
  (OutF S x0 r).filter fun v => smallIdx S x0 r x v = none ∧ ¬ (H1 S x0 x v ∧ H0 S x0 x v)

open Classical in
/-- The candidates for the big sets with index `(a, b, h₁, h₀)`, seen from all of `W`. -/
noncomputable def CS (x : St n) (a b h1 h0 : Bool) (W : Finset (Fin n)) : Finset (Fin n) :=
  (OutF S x0 r).filter fun v => x (x0, v) = true ∧ x (v, x0) = a ∧ x (v, r) = b ∧
    (H1 S x0 x v ↔ h1 = true) ∧ (H0 S x0 x v ↔ h0 = true) ∧ ∀ s ∈ W, x (s, v) = true

/-- The size conditions on `S₁`. -/
def S1ok (κ : ℕ) (x : St n) : Prop :=
  κ ≤ (S1set S x0 x).card ∧ κ ≤ (S \ S1set S x0 x).card

/-- The size conditions on the small sets. -/
def SZok (L Lm : ℕ) (x : St n) : Prop :=
  ∀ j, L ≤ (smallSet S x0 r j x).card ∧ (smallSet S x0 r j x).card ≤ Lm

/-- The count condition behind (h1). -/
def Bok (Mb : ℕ) (x : St n) : Prop := (B10set S x0 r x).card ≤ Mb

/-- The count conditions behind (h2). -/
def Cok (T : Bool → Bool → ℕ) (x : St n) : Prop :=
  ∀ a b h1 h0, (h1 = true ∨ h0 = true) →
    T h1 h0 + 1 ≤ (CS S x0 r x a b h1 h0 ∅).card ∧
      ∀ s ∈ S, T h1 h0 ≤ (CS S x0 r x a b h1 h0 {s}).card

end defs

variable (hS0 : x0 ∉ S) (hSr : r ∉ S) (hxr : x0 ≠ r)

/-! ## Translations -/

lemma S1eq_S1set (x : St n) : S1eq S x0 (S1set S x0 x) x := by
  intro s hs
  by_cases h : x (s, x0) = true <;> simp [S1set, hs, h]

lemma S1set_eq {A : Finset (Fin n)} (hA : A ⊆ S) {x : St n} (h : S1eq S x0 A x) :
    S1set S x0 x = A := by
  ext s
  simp only [S1set, mem_filter]
  constructor
  · rintro ⟨hs, hx⟩; rw [h s hs] at hx; simpa using hx
  · intro hs; refine ⟨hA hs, ?_⟩; rw [h s (hA hs)]; simpa using hs

lemma H1_iff {A : Finset (Fin n)} (hA : A ⊆ S) {x : St n} (h : S1eq S x0 A x) (v : Fin n) :
    H1 S x0 x v ↔ ∃ s ∈ A, x (v, s) = true := by
  constructor
  · rintro ⟨s, hs, hsx, hvs⟩; rw [h s hs] at hsx; exact ⟨s, by simpa using hsx, hvs⟩
  · rintro ⟨s, hs, hvs⟩; exact ⟨s, hA hs, by rw [h s (hA hs)]; simpa using hs, hvs⟩

lemma H0_iff {A : Finset (Fin n)} {x : St n} (h : S1eq S x0 A x) (v : Fin n) :
    H0 S x0 x v ↔ ∃ s ∈ S \ A, x (v, s) = true := by
  constructor
  · rintro ⟨s, hs, hsx, hvs⟩; rw [h s hs] at hsx
    exact ⟨s, mem_sdiff.2 ⟨hs, by simpa using hsx⟩, hvs⟩
  · rintro ⟨s, hs, hvs⟩
    obtain ⟨hs1, hs2⟩ := mem_sdiff.1 hs
    exact ⟨s, hs1, by rw [h s hs1]; simpa using hs2, hvs⟩

lemma noH_iff (x : St n) (v : Fin n) :
    (¬ H1 S x0 x v ∧ ¬ H0 S x0 x v) ↔ ∀ s ∈ S, x (v, s) = false := by
  constructor
  · rintro ⟨h1, h0⟩ s hs
    by_contra h; simp only [Bool.not_eq_false] at h
    rcases arrow_S (x0 := x0) hs h with h' | h'
    · exact h1 h'
    · exact h0 h'
  · intro h
    exact ⟨fun ⟨s, hs, _, hvs⟩ => by simp [h s hs] at hvs,
      fun ⟨s, hs, _, hvs⟩ => by simp [h s hs] at hvs⟩

lemma smallIdx_q {x : St n} {v : Fin n} (hv : v ∈ OutF S x0 r) (a b : Bool) :
    smallIdx S x0 r x v = some (false, a, b) ↔ Qm S x0 r a b v x := by
  have hO : Out S x0 r v := mem_OutF.1 hv
  unfold smallIdx Qm P3
  rw [← noH_iff (x0 := x0) x v]
  by_cases hc : x (x0, v) = false
  · rw [if_pos ⟨hO, hc⟩]
    split_ifs with h1 h2 <;> simp_all
  · rw [if_neg (fun h => hc h.2)]; simp [hc]

lemma smallIdx_u {x : St n} {v : Fin n} (hv : v ∈ OutF S x0 r) (a b : Bool) :
    smallIdx S x0 r x v = some (true, a, b) ↔ Um S x0 r a b v x := by
  have hO : Out S x0 r v := mem_OutF.1 hv
  unfold smallIdx Um P3
  have e : (∃ s ∈ S, x (v, s) = true) ↔ ¬ (¬ H1 S x0 x v ∧ ¬ H0 S x0 x v) := by
    rw [noH_iff (x0 := x0) x v]; push Not; simp
  rw [e]
  by_cases hc : x (x0, v) = false
  · rw [if_pos ⟨hO, hc⟩]
    split_ifs with h1 h2 <;> simp_all [Ein]
  · rw [if_neg (fun h => hc h.2)]; simp [hc]

/-! ## Markov restricted to an event -/

section markov

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open Classical in
/-- **Markov on an event `H`**: `P(H ∧ M < #{u ∈ R : A u}) ≤ (∑_u P(H ∧ A u)) / M`. -/
theorem markov_on {κ : Type*} (R : Finset κ) (H : (ι → Bool) → Prop)
    (A : κ → (ι → Bool) → Prop) {M : ℝ} (hM : 0 < M) :
    pr (1 / 2) (fun x => H x ∧ M < ((R.filter fun u => A u x).card : ℝ)) ≤
      (∑ u ∈ R, pr (1 / 2) (fun x => H x ∧ A u x)) / M := by
  rw [le_div_iff₀ hM]
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have e : ∀ u ∈ R, pr (1 / 2) (fun x => H x ∧ A u x) =
      ∑ x, wt (1 / 2) x * (if H x ∧ A u x then (1 : ℝ) else 0) := fun u _ => pr_eq_sum_ind _
  rw [Finset.sum_congr rfl e, Finset.sum_comm, pr_eq_sum_ind, Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  have hw := wt_nonneg hp hp1 x
  rw [← Finset.mul_sum]
  split_ifs with hx
  · have hc : ((R.filter fun u => A u x).card : ℝ) =
        ∑ u ∈ R, (if H x ∧ A u x then (1 : ℝ) else 0) := by
      rw [Finset.card_filter]; push_cast
      exact Finset.sum_congr rfl fun u _ => by simp [hx.1]
    rw [mul_one, ← hc]
    nlinarith [hx.2]
  · simp only [mul_zero, zero_mul]
    exact mul_nonneg hw (Finset.sum_nonneg fun u _ => by split_ifs <;> norm_num)

end markov

/-! ## Events on the arrows `S → x₀` -/

include hS0 hSr hxr in
lemma pr_D_J (Jc : Finset (Fin n × Fin n)) (hJc : Jc ⊆ S ×ˢ {x0}) (J : St n → Prop)
    (hJ : Random.DependsOn J ↑Jc) :
    pr (1 / 2) (fun x => Dev S x0 r x ∧ J x) = pr (1 / 2) (Dev S x0 r) * pr (1 / 2) J := by
  have := pr_D_tiles hS0 hSr hxr Jc (Finset.disjoint_of_subset_left hJc (disj_S1_Core hS0 hSr hxr))
    (fun v hv => Finset.disjoint_of_subset_left hJc (disj_S1_Tile hS0 hv))
    (Finset.disjoint_of_subset_right hJc (disj_Tx_S1 hS0)) J hJ ∅ (empty_subset _)
    (fun _ _ => True) (fun _ _ _ _ _ => Iff.rfl)
  rw [Finset.prod_empty, mul_one] at this
  rw [← this]; exact pr_congr fun x => by simp

include hS0 hSr hxr in
/-- `P(D ∧ S₁ = A) = P(D) 2^{-k}`. -/
lemma pr_D_S1eq (A : Finset (Fin n)) :
    pr (1 / 2) (fun x => Dev S x0 r x ∧ S1eq S x0 A x) =
      pr (1 / 2) (Dev S x0 r) * (1 / 2) ^ S.card := by
  rw [pr_D_J hS0 hSr hxr (S ×ˢ {x0}) subset_rfl _ (dep_S1eq A), pr_S1eq]

include hS0 hSr hxr in
/-- **Summing over the values of `S₁`.** -/
theorem sum_S1 (κ : ℕ) (X : St n → Prop) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ A ⊆ S, κ ≤ A.card → κ ≤ (S \ A).card →
      pr (1 / 2) (fun x => Dev S x0 r x ∧ S1eq S x0 A x ∧ X x) ≤
        ε * pr (1 / 2) (fun x => Dev S x0 r x ∧ S1eq S x0 A x)) :
    pr (1 / 2) (fun x => Dev S x0 r x ∧ S1ok S x0 κ x ∧ X x) ≤ ε * pr (1 / 2) (Dev S x0 r) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set 𝒜 := S.powerset.filter fun A => κ ≤ A.card ∧ κ ≤ (S \ A).card
  calc pr (1 / 2) (fun x => Dev S x0 r x ∧ S1ok S x0 κ x ∧ X x)
      ≤ pr (1 / 2) (fun x => ∃ A ∈ 𝒜, Dev S x0 r x ∧ S1eq S x0 A x ∧ X x) := by
        refine pr_mono hp hp1 fun x ⟨hD, hok, hX⟩ => ⟨S1set S x0 x, ?_, hD, S1eq_S1set x, hX⟩
        simp only [𝒜, mem_filter, mem_powerset]
        exact ⟨filter_subset _ _, hok⟩
    _ ≤ ∑ A ∈ 𝒜, pr (1 / 2) (fun x => Dev S x0 r x ∧ S1eq S x0 A x ∧ X x) :=
        pr_exists_le hp hp1 _ _
    _ ≤ ∑ A ∈ 𝒜, ε * (pr (1 / 2) (Dev S x0 r) * (1 / 2) ^ S.card) := by
        refine Finset.sum_le_sum fun A hA => ?_
        simp only [𝒜, mem_filter, mem_powerset] at hA
        rw [← pr_D_S1eq hS0 hSr hxr A]
        exact h A hA.1 hA.2.1 hA.2.2
    _ ≤ ∑ A ∈ S.powerset, ε * (pr (1 / 2) (Dev S x0 r) * (1 / 2) ^ S.card) :=
        Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
          mul_nonneg hε (mul_nonneg (pr_nonneg hp hp1 _) (by positivity))
    _ = ε * pr (1 / 2) (Dev S x0 r) := by
        rw [Finset.sum_const, card_powerset, nsmul_eq_mul]
        push_cast
        have : (2 : ℝ) ^ S.card * (1 / 2) ^ S.card = 1 := by
          rw [← mul_pow]; norm_num
        calc (2 : ℝ) ^ S.card * (ε * (pr (1 / 2) (Dev S x0 r) * (1 / 2) ^ S.card))
            = ε * pr (1 / 2) (Dev S x0 r) * ((2 : ℝ) ^ S.card * (1 / 2) ^ S.card) := by ring
          _ = _ := by rw [this, mul_one]

end Modal.S212
