import Maths.Statements.S178
import Maths.Random.GenSM
import Maths.Random.S062A30639
import Maths.Random.S079Main

/-!
# S178B, part 1: the good events of Theorem 178 as `GenSM` specifications

Monograph chapter 6, Theorem S178 (`thm:hosted-leaf`); statement file
`178-two-leaves-with-a-hosted-leaf.md`.

**The configurations.** As in the book, a configuration is that of frame 30639 (for (a): `ω = (S, C,
B, P)`, `S062F30639`) or of frame 40699 (for (b): `ω = (Q, R, T, V)`, type B of Theorem 79,
`S079Defs`), with the leaf class `P` (resp. `V`) enlarged. The leaf class is split into a part
`L₁ = s178L1 j₁ P` of `j₁` points, a *fixed function of the set `P`* (the book takes the first
`j₁` points in a fixed order; any choice that depends only on `P` does, since what matters is
that `S` (resp. `R`) still determines the whole configuration), and `L₂ = P \ L₁`.

**The good events** (`s178σA`, `s178σC`, specifications in the sense of `Maths/Random/GenSMSpec`):
support `U = S ∪ C ∪ B ∪ P`, no prescribed present arrows, the forbidden arrows of 30639 (resp.
40699) prescribed absent, and six requirements: the five of the old event, with the requirement
into `P` replaced by the one into `L₂` (the book's change), and the fitness condition (e1)
"every point of `U` outside `B` (resp. `T`) sends an arrow into `L₁`" as a requirement of the
points of the support. So, unlike the book, fitness is part of the good event (its cost is a
union bound over the `O(L)` points of the support, `q^{j₁} ≤ L^{-3}` each), and no Markov step is
needed.

Here, at a fixed `n`:
* `s178σA_holds_G`, `s178σC_holds_G`: the good event implies the old one (`s059G30639`,
  `s079Good false`), so all upper bounds and the determination of the configuration by its first
  set (resp. by `R`) carry over;
* `s178σA_good`, `s178σC_good`: it implies the event `Good178A`, `Good178C` of `S178.lean` for
  `(S, C, B, L₁, L₂)` (resp. `(R, Q, T, V₁, V₂)`), so with the uniform facts it gives a partition;
* `s178_pr_spec_ge` (generic) and `s178σA_pr_ge`, `s178σC_pr_ge`: the probability of one
  configuration from below, `q^{|A|} (1 - q^{j₁}) (1 - s) e₀^{n - t} ≤ Pr(G'_ω)` with `e₀` the
  outside factor of the *old* requirements with the enlarged `P`, when `n q^{|L₂| - j₁} ≤ 1`
  and every requirement set has `q^{|X|} ≤ ε`, `s = 6 t ε`.
-/

namespace Modal.S178B

open Finset Modal Modal.Random Modal.GenSM Modal.S178 Modal.S045

variable {n : ℕ}

/-! ## The split of the leaf class -/

/-- `L₁`: a fixed `j₁`-subset of `P` (empty if `P` is too small). -/
noncomputable def s178L1 (j₁ : ℕ) (P : Finset (Fin n)) : Finset (Fin n) :=
  if h : j₁ ≤ P.card then Classical.choose (Finset.exists_subset_card_eq h) else ∅

lemma s178L1_sub (j₁ : ℕ) (P : Finset (Fin n)) : s178L1 j₁ P ⊆ P := by
  unfold s178L1
  split_ifs with h
  · exact (Classical.choose_spec (Finset.exists_subset_card_eq h)).1
  · exact empty_subset _

lemma s178L1_card {j₁ : ℕ} {P : Finset (Fin n)} (h : j₁ ≤ P.card) : (s178L1 j₁ P).card = j₁ := by
  unfold s178L1
  split_ifs
  exact (Classical.choose_spec (Finset.exists_subset_card_eq h)).2

lemma s178L2_card {j₁ : ℕ} {P : Finset (Fin n)} (h : j₁ ≤ P.card) :
    (P \ s178L1 j₁ P).card = P.card - j₁ := by
  rw [card_sdiff_of_subset (s178L1_sub j₁ P), s178L1_card h]

/-! ## Requirements of one point -/

lemma s178_E_out {σ : Spec n} {v : Fin n} {x : Fin n × Fin n → Bool} (h : σ.E v x) (r : Fin σ.R)
    (hr : v ∉ (σ.req r).O) (ho : (σ.req r).out = true) : ∃ w ∈ (σ.req r).X, x (v, w) = true := by
  obtain ⟨i, hi, hx⟩ := h r (by simp [Spec.act, hr])
  unfold Req.H at hi
  simp only [ho, ↓reduceIte, mem_product, mem_singleton] at hi
  obtain ⟨i1, i2⟩ := i
  obtain ⟨rfl, hi⟩ := hi
  exact ⟨i2, hi, hx⟩

lemma s178_E_in {σ : Spec n} {v : Fin n} {x : Fin n × Fin n → Bool} (h : σ.E v x) (r : Fin σ.R)
    (hr : v ∉ (σ.req r).O) (ho : (σ.req r).out = false) : ∃ w ∈ (σ.req r).X, x (w, v) = true := by
  obtain ⟨i, hi, hx⟩ := h r (by simp [Spec.act, hr])
  unfold Req.H at hi
  simp only [ho, Bool.false_eq_true, ↓reduceIte, mem_product, mem_singleton] at hi
  obtain ⟨i1, i2⟩ := i
  obtain ⟨hi, rfl⟩ := hi
  exact ⟨i1, hi, hx⟩

/-! ## The probability of one specification, from below (generic) -/

/-- **One specification without prescribed present arrows, from below**: if every outside point
has `Pr(E_v) ≥ e (1 - η)` and the support sum is at most `s ≤ 1`, then
`q^{|Neg|} (1 - (n - |U|) η) (1 - s) e^{n - |U|} ≤ Pr(Holds)`. -/
theorem s178_pr_spec_ge (σ : Spec n) (hv : σ.Valid) (hPos : σ.Pos = ∅) {e η s : ℝ}
    (he : 0 ≤ e) (hη : η ≤ 1)
    (hE : ∀ v ∉ σ.U, e * (1 - η) ≤ pr (1 / 2) (σ.E v))
    (hS : ∑ v ∈ σ.U, ∑ r ∈ σ.act v,
      (1 - 1 / 2 : ℝ) ^ ((σ.req r).H v \ (σ.Pos ∪ σ.Neg)).card ≤ s) (hs1 : s ≤ 1) :
    (1 - 1 / 2 : ℝ) ^ σ.Neg.card * ((1 - ((n - σ.U.card : ℕ) : ℝ) * η) * (1 - s)) *
      e ^ (n - σ.U.card) ≤ pr (1 / 2) σ.Holds := by
  have h1 := gsm_pr_holds_ge (p := 1 / 2) (by norm_num) (by norm_num) σ hv
  have hc := gsm_pr_core (p := 1 / 2) σ hv
  rw [hPos, card_empty, pow_zero, one_mul] at hc
  have hη0 : 0 ≤ 1 - η := by linarith
  have hcard : (univ \ σ.U).card = n - σ.U.card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  have hprod : (e * (1 - η)) ^ (n - σ.U.card) ≤ ∏ v ∈ univ \ σ.U, pr (1 / 2) (σ.E v) := by
    rw [← hcard, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity)
      fun v hv' => hE v (mem_sdiff.1 hv').2
  have hB := one_sub_pow_ge hη (n - σ.U.card)
  have hcore : (1 - 1 / 2 : ℝ) ^ σ.Neg.card * (1 - ((n - σ.U.card : ℕ) : ℝ) * η) *
      e ^ (n - σ.U.card) ≤ pr (1 / 2) σ.Core := by
    rw [hc]
    have hq : (0 : ℝ) ≤ (1 - 1 / 2 : ℝ) ^ σ.Neg.card := by positivity
    have he' : 0 ≤ e ^ (n - σ.U.card) := pow_nonneg he _
    calc (1 - 1 / 2 : ℝ) ^ σ.Neg.card * (1 - ((n - σ.U.card : ℕ) : ℝ) * η) * e ^ (n - σ.U.card)
        ≤ (1 - 1 / 2 : ℝ) ^ σ.Neg.card * (1 - η) ^ (n - σ.U.card) * e ^ (n - σ.U.card) := by
          gcongr
      _ = (1 - 1 / 2 : ℝ) ^ σ.Neg.card * (e * (1 - η)) ^ (n - σ.U.card) := by
          rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hprod hq
  have hcore0 : 0 ≤ pr (1 / 2) σ.Core := pr_nonneg (by norm_num) (by norm_num) _
  have hs0 : 0 ≤ 1 - s := by linarith
  calc (1 - 1 / 2 : ℝ) ^ σ.Neg.card * ((1 - ((n - σ.U.card : ℕ) : ℝ) * η) * (1 - s)) *
        e ^ (n - σ.U.card)
      = (1 - 1 / 2 : ℝ) ^ σ.Neg.card * (1 - ((n - σ.U.card : ℕ) : ℝ) * η) *
        e ^ (n - σ.U.card) * (1 - s) := by ring
    _ ≤ pr (1 / 2) σ.Core * (1 - s) := mul_le_mul_of_nonneg_right hcore hs0
    _ ≤ pr (1 / 2) σ.Core * (1 - ∑ v ∈ σ.U, ∑ r ∈ σ.act v,
        (1 - 1 / 2 : ℝ) ^ ((σ.req r).H v \ (σ.Pos ∪ σ.Neg)).card) :=
          mul_le_mul_of_nonneg_left (by linarith) hcore0
    _ ≤ _ := h1

/-- The support sum when every active requirement at a support point avoids the prescribed
arrows: at most `|U| R ε` if every requirement set has `q^{|X|} ≤ ε`. -/
lemma s178_support_le (σ : Spec n) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ r, (1 - 1 / 2 : ℝ) ^ (σ.req r).X.card ≤ ε)
    (hd : ∀ v ∈ σ.U, ∀ r ∈ σ.act v, Disjoint ((σ.req r).H v) (σ.Pos ∪ σ.Neg)) :
    ∑ v ∈ σ.U, ∑ r ∈ σ.act v, (1 - 1 / 2 : ℝ) ^ ((σ.req r).H v \ (σ.Pos ∪ σ.Neg)).card ≤
      σ.U.card * (σ.R * ε) := by
  have h1 : ∀ v ∈ σ.U, ∑ r ∈ σ.act v,
      (1 - 1 / 2 : ℝ) ^ ((σ.req r).H v \ (σ.Pos ∪ σ.Neg)).card ≤ σ.R * ε := by
    intro v hv
    calc ∑ r ∈ σ.act v, (1 - 1 / 2 : ℝ) ^ ((σ.req r).H v \ (σ.Pos ∪ σ.Neg)).card
        = ∑ r ∈ σ.act v, (1 - 1 / 2 : ℝ) ^ (σ.req r).X.card :=
          Finset.sum_congr rfl fun r hr => by
            rw [sdiff_eq_self_of_disjoint (hd v hv r hr), Req.card_H]
      _ ≤ ∑ _r ∈ σ.act v, ε := Finset.sum_le_sum fun r _ => hε r
      _ ≤ ∑ _r : Fin σ.R, ε := Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
          fun _ _ _ => hε0
      _ = σ.R * ε := by simp
  calc _ ≤ ∑ _v ∈ σ.U, (σ.R * ε : ℝ) := Finset.sum_le_sum h1
    _ = σ.U.card * (σ.R * ε) := by simp

/-! ## (a): the specification on top of frame 30639 -/

/-- The good event of (a) for `ω = (S, C, B, P)`: `A₃₀₆₃₉` absent; a point outside `S ∪ C`
hits `S`, outside `B` hits `C`, every point hits `B`, outside `B` hits `L₂`; a point outside `U`
receives an arrow from `B`; a point of `U \ B` hits `L₁` (fitness). -/
noncomputable def s178σA (j₁ : ℕ) (ω : Fin 4 → Finset (Fin n)) : Spec n where
  U := s062U ω
  Pos := ∅
  Neg := s062A30639 ω
  R := 6
  req := ![⟨true, ω 0, ω 0 ∪ ω 1⟩, ⟨true, ω 1, ω 2⟩, ⟨true, ω 2, ∅⟩,
    ⟨true, ω 3 \ s178L1 j₁ (ω 3), ω 2⟩, ⟨false, ω 2, s062U ω⟩,
    ⟨true, s178L1 j₁ (ω 3), (univ \ s062U ω) ∪ ω 2⟩]

section A

variable {j₁ : ℕ} {ω : Fin 4 → Finset (Fin n)}

lemma s178σA_valid : (s178σA j₁ ω).Valid where
  pos_sub := empty_subset _
  neg_sub := by
    intro i hi
    simp only [s178σA, s062A30639, mem_union, mem_product] at hi
    simp only [s178σA, mem_product, s062_mem_U4]
    tauto
  X_sub r := by
    have h3 : ω 3 ⊆ s062U ω := s062_sub_U ω 3
    fin_cases r
    · exact s062_sub_U ω 0
    · exact s062_sub_U ω 1
    · exact s062_sub_U ω 2
    · exact sdiff_subset.trans h3
    · exact s062_sub_U ω 2
    · exact (s178L1_sub _ _).trans h3
  disj := disjoint_empty_left _

/-- **The good event of (a) implies the event of frame 30639** (with the enlarged `P`). -/
theorem s178σA_holds_G {x : Fin n × Fin n → Bool} (h : (s178σA j₁ ω).Holds x) :
    s059G30639 (ω 0) (ω 1) (ω 2) (ω 3) x := by
  obtain ⟨⟨-, hneg⟩, hE⟩ := h
  have hN : ∀ u v, (u, v) ∈ s062A30639 ω → x (u, v) = false := fun u v h => hneg _ h
  refine ⟨fun u hu v hv => hN u v (by simp [s062A30639, hu, hv]),
    fun u hu v hv => hN u v (by simp [s062A30639, hu, hv]),
    fun u hu v hv => hN u v (by simp [s062A30639, hu, hv]),
    fun u hu v hv => hN u v (by simp [s062A30639, hu, hv]), fun u hu => ?_, fun u hu => ?_,
    fun u => ?_, fun u hu => ?_, fun v hv => ?_⟩
  · exact s178_E_out (hE u) (σ := s178σA j₁ ω) (0 : Fin 6) hu rfl
  · exact s178_E_out (hE u) (σ := s178σA j₁ ω) (1 : Fin 6) hu rfl
  · exact s178_E_out (hE u) (σ := s178σA j₁ ω) (2 : Fin 6) (notMem_empty _) rfl
  · obtain ⟨w, hw, hx⟩ := s178_E_out (hE u) (σ := s178σA j₁ ω) (3 : Fin 6) hu rfl
    exact ⟨w, (mem_sdiff.1 hw).1, hx⟩
  · refine s178_E_in (hE v) (σ := s178σA j₁ ω) (4 : Fin 6) ?_ rfl
    change v ∉ s062U ω
    rw [s062_mem_U4]
    simpa [or_assoc] using hv


/-- The requirement sets of (a) at an outside point use disjoint arrows. -/
lemma s178σA_H_disj {s : Fin 4 → ℕ} (hω : ω ∈ s062Cfg n s) {v : Fin n} (hv : v ∉ s062U ω)
    (r r' : Fin 6) (h : r ≠ r') :
    Disjoint (((s178σA j₁ ω).req r).H v) (((s178σA j₁ ω).req r').H v) := by
  obtain ⟨-, -, -, -, d01, d02, d03, d12, d13, d23⟩ := s062_cfg4 hω
  have hL1 := s178L1_sub j₁ (ω 3)
  have hX : ∀ r : Fin 6, v ∉ ((s178σA j₁ ω).req r).X := fun r hr =>
    hv ((s178σA_valid (j₁ := j₁) (ω := ω)).X_sub r hr)
  refine gsm_H_disj _ _ (hX r) fun ho => ?_
  rw [Finset.disjoint_left]
  intro w h1 h2
  fin_cases r <;> fin_cases r' <;>
    simp only [s178σA, Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, mem_sdiff,
      Bool.false_eq_true, Bool.true_eq_false] at h1 h2 ho h ⊢ <;>
    first
    | exact absurd rfl h
    | exact d01 w h1 h2 | exact d01 w h2 h1 | exact d02 w h1 h2 | exact d02 w h2 h1
    | exact d03 w h1 h2.1 | exact d03 w h2 h1.1 | exact d12 w h1 h2 | exact d12 w h2 h1
    | exact d13 w h1 h2.1 | exact d13 w h2 h1.1 | exact d23 w h1 h2.1 | exact d23 w h2 h1.1
    | exact d03 w h1 (hL1 h2) | exact d03 w h2 (hL1 h1) | exact d13 w h1 (hL1 h2)
    | exact d13 w h2 (hL1 h1) | exact d23 w h1 (hL1 h2) | exact d23 w h2 (hL1 h1)
    | exact h1.2 h2 | exact h2.2 h1


set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- At a point of the support, the active requirements of (a) avoid the forbidden arrows. -/
lemma s178σA_supp_disj {s : Fin 4 → ℕ} (hω : ω ∈ s062Cfg n s) :
    ∀ v ∈ (s178σA j₁ ω).U, ∀ r ∈ (s178σA j₁ ω).act v,
      Disjoint (((s178σA j₁ ω).req r).H v) ((s178σA j₁ ω).Pos ∪ (s178σA j₁ ω).Neg) := by
  obtain ⟨-, -, -, -, d01, d02, d03, d12, d13, d23⟩ := s062_cfg4 hω
  have hL1 := s178L1_sub j₁ (ω 3)
  intro v hvU r hr
  simp only [Spec.act, mem_filter, mem_univ, true_and] at hr
  change v ∈ s062U ω at hvU
  rw [Finset.disjoint_left]
  rintro ⟨a, b⟩ h1 h2
  simp only [s178σA, empty_union, s062A30639, mem_union, mem_product] at h2
  fin_cases r <;>
    simp only [s178σA, Req.H, Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, mem_sdiff, mem_union,
      ↓reduceIte, Bool.false_eq_true, mem_product, mem_singleton, notMem_empty, not_false_eq_true,
      mem_univ, true_and, not_not, not_or] at h1 hr <;>
    first
    | exact absurd hvU hr
    | (obtain ⟨rfl, h1⟩ := h1
       rcases h2 with (⟨h3, h4⟩ | ⟨h3, h4⟩) | ⟨h3, h4 | h4⟩ <;>
       first
      | exact hr h3
      | exact hr.1 h3
      | exact hr.2 h3
      | exact hr.2 h3
      | exact d01 b h4 h1
      | exact d01 b h1 h4
      | exact d01 b h4 h1.1
      | exact d01 b h1.1 h4
      | exact d01 b h4 (hL1 h1)
      | exact d01 b (hL1 h1) h4
      | exact d02 b h4 h1
      | exact d02 b h1 h4
      | exact d02 b h4 h1.1
      | exact d02 b h1.1 h4
      | exact d02 b h4 (hL1 h1)
      | exact d02 b (hL1 h1) h4
      | exact d03 b h4 h1
      | exact d03 b h1 h4
      | exact d03 b h4 h1.1
      | exact d03 b h1.1 h4
      | exact d03 b h4 (hL1 h1)
      | exact d03 b (hL1 h1) h4
      | exact d12 b h4 h1
      | exact d12 b h1 h4
      | exact d12 b h4 h1.1
      | exact d12 b h1.1 h4
      | exact d12 b h4 (hL1 h1)
      | exact d12 b (hL1 h1) h4
      | exact d13 b h4 h1
      | exact d13 b h1 h4
      | exact d13 b h4 h1.1
      | exact d13 b h1.1 h4
      | exact d13 b h4 (hL1 h1)
      | exact d13 b (hL1 h1) h4
      | exact d23 b h4 h1
      | exact d23 b h1 h4
      | exact d23 b h4 h1.1
      | exact d23 b h1.1 h4
      | exact d23 b h4 (hL1 h1)
      | exact d23 b (hL1 h1) h4)

/-- **One configuration of (a), from below.** -/
theorem s178σA_pr_ge {k c b J : ℕ} (hω : ω ∈ s062Cfg n ![k, c, b, J]) (hj : j₁ ≤ J) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hk : (1 - 1 / 2 : ℝ) ^ k ≤ ε) (hc : (1 - 1 / 2 : ℝ) ^ c ≤ ε)
    (hb : (1 - 1 / 2 : ℝ) ^ b ≤ ε) (hJ : (1 - 1 / 2 : ℝ) ^ (J - j₁) ≤ ε)
    (h1 : (1 - 1 / 2 : ℝ) ^ j₁ ≤ ε) (hs : ((k + c + b + J : ℕ) : ℝ) * (6 * ε) ≤ 1) :
    (1 - 1 / 2 : ℝ) ^ (k ^ 2 + c * k + b * (c + J)) *
      ((1 - ((n - (k + c + b + J) : ℕ) : ℝ) * (1 - 1 / 2 : ℝ) ^ (J - j₁)) *
        (1 - ((k + c + b + J : ℕ) : ℝ) * (6 * ε))) *
      s062e0 (1 - 1 / 2) ![k, c, b, J] (s062D30639 n k c b J).rq ^ (n - (k + c + b + J)) ≤
      pr (1 / 2) (s178σA j₁ ω).Holds := by
  obtain ⟨c0, c1, c2, c3, -⟩ := s062_cfg4 hω
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at c0 c1 c2 c3
  have hU : (s178σA j₁ ω).U.card = k + c + b + J := by
    change (s062U ω).card = _
    rw [s062_card_U hω]; simp [Fin.sum_univ_four]
  have hA : (s178σA j₁ ω).Neg.card = k ^ 2 + c * k + b * (c + J) :=
    s062_card_A30639 (j := J) hω
  have hL1 : (s178L1 j₁ (ω 3)).card = j₁ := s178L1_card (by omega)
  have hL2 : (ω 3 \ s178L1 j₁ (ω 3)).card = J - j₁ := by rw [s178L2_card (by omega), c3]
  have hq0 : (0 : ℝ) ≤ 1 - 1 / 2 := by norm_num
  have hq1 : (1 - 1 / 2 : ℝ) ≤ 1 := by norm_num
  have h := s178_pr_spec_ge (s178σA j₁ ω) s178σA_valid rfl
    (e := s062e0 (1 - 1 / 2) ![k, c, b, J] (s062D30639 n k c b J).rq)
    (η := (1 - 1 / 2 : ℝ) ^ (J - j₁)) (s := ((k + c + b + J : ℕ) : ℝ) * (6 * ε))
    (s062e0_nonneg hq0 hq1 _ _) (pow_le_one₀ hq0 hq1) ?_ ?_ hs
  · rw [hA, hU] at h; exact h
  · intro v hv
    change v ∉ s062U ω at hv
    have hv' : ∀ i, v ∉ ω i := fun i h => hv (s062_sub_U ω i h)
    rw [gsm_pr_E_eq _ _ (fun r _ r' _ h => s178σA_H_disj hω hv r r' h)]
    unfold Spec.act
    rw [Finset.prod_filter]
    erw [Fin.prod_univ_six]
    simp only [s178σA, Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
      mem_union, mem_sdiff,
      mem_univ, true_and, hv, hv' 0, hv' 1, hv' 2, not_false_eq_true, or_self, or_false,
      notMem_empty, ↓reduceIte, not_true_eq_false, mul_one, c0, c1, c2, hL2]
    rw [s062e0]
    simp only [s062D30639, Fin.prod_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
      Matrix.tail_cons]
    have a1 : 0 ≤ 1 - (1 - 1 / 2 : ℝ) ^ k := by have := pow_le_one₀ hq0 hq1 (n := k); linarith
    have a2 : 0 ≤ 1 - (1 - 1 / 2 : ℝ) ^ c := by have := pow_le_one₀ hq0 hq1 (n := c); linarith
    have a3 : 0 ≤ 1 - (1 - 1 / 2 : ℝ) ^ b := by have := pow_le_one₀ hq0 hq1 (n := b); linarith
    have a4 : 0 ≤ 1 - (1 - 1 / 2 : ℝ) ^ (J - j₁) := by
      have := pow_le_one₀ hq0 hq1 (n := J - j₁); linarith
    have a5 : 1 - (1 - 1 / 2 : ℝ) ^ J ≤ 1 := by have : (0 : ℝ) ≤ (1 - 1 / 2) ^ J := by positivity
                                                linarith
    have := mul_le_mul_of_nonneg_left a5 (mul_nonneg (mul_nonneg a1 a2) a3)
    have := mul_le_mul_of_nonneg_right this (mul_nonneg a3 a4)
    nlinarith
  · refine (s178_support_le (s178σA j₁ ω) hε0 ?_ (s178σA_supp_disj hω)).trans (le_of_eq ?_)
    · intro r
      fin_cases r <;> simp only [s178σA, Fin.zero_eta, Fin.isValue, Fin.mk_one,
        Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, c0, c1, c2,
        hL1, hL2] <;> assumption
    · rw [hU]; push_cast; rfl

/-- **A good configuration of (a) gives the event `Good178A`** for `(S, C, B, L₁, L₂)`. -/
theorem s178σA_good {x : Fin n × Fin n → Bool}
    (h : (s178σA j₁ ω).Holds x) :
    Good178A ![ω 0, ω 1, ω 2, s178L1 j₁ (ω 3), ω 3 \ s178L1 j₁ (ω 3)] x := by
  have hG := s178σA_holds_G h
  obtain ⟨hSS, hCS, hBC, hBP, hS1, hC1, hB1, -, -⟩ := hG
  obtain ⟨⟨-, -⟩, hE⟩ := h
  have hL1 := s178L1_sub j₁ (ω 3)
  have hU : ∀ u, u ∈ s178U ![ω 0, ω 1, ω 2, s178L1 j₁ (ω 3), ω 3 \ s178L1 j₁ (ω 3)] ↔
      u ∈ s062U ω := by
    intro u
    rw [s178_mem_U, s062_mem_U4]
    constructor
    · rintro ⟨a, ha⟩
      fin_cases a <;> simp at ha
      · exact Or.inl ha
      · exact Or.inr (Or.inl ha)
      · exact Or.inr (Or.inr (Or.inl ha))
      · exact Or.inr (Or.inr (Or.inr (hL1 ha)))
      · exact Or.inr (Or.inr (Or.inr ha.1))
    · rintro (h | h | h | h)
      · exact ⟨0, by simpa using h⟩
      · exact ⟨1, by simpa using h⟩
      · exact ⟨2, by simpa using h⟩
      · by_cases h' : u ∈ s178L1 j₁ (ω 3)
        · exact ⟨3, by simpa using h'⟩
        · exact ⟨4, by simpa using ⟨h, h'⟩⟩
  refine ⟨fun u hu v hv => hSS u hu v hv, fun u hu v hv => hCS u hu v hv,
    fun u hu1 hu2 => hS1 u (by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hu1 hu2; simp [hu1, hu2]),
    fun u hu v hv => hBC u hu v hv,
    fun u hu => hC1 u hu, fun u => hB1 u,
    fun u hu v hv => hBP u hu v (hL1 hv), fun u hu v hv => hBP u hu v (mem_sdiff.1 hv).1,
    fun u hu => ?_, fun v hv => ?_, fun u hu hu2 => ?_⟩
  · exact s178_E_out (hE u) (σ := s178σA j₁ ω) (3 : Fin 6) hu rfl
  · rw [hU] at hv
    exact s178_E_in (hE v) (σ := s178σA j₁ ω) (4 : Fin 6) hv rfl
  · rw [hU] at hu
    refine s178_E_out (hE u) (σ := s178σA j₁ ω) (5 : Fin 6) ?_ rfl
    change u ∉ (univ \ s062U ω) ∪ ω 2
    simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hu2
    simp [hu, hu2]

/-- **A good configuration of (a) and the uniform facts give an `ℱ_A`-partition.** -/
theorem s178σA_map {s : Fin 4 → ℕ} (hω : ω ∈ s062Cfg n s) (h0 : (ω 0).Nonempty)
    (hj : j₁ ≤ (ω 3).card) {x : Fin n × Fin n → Bool} (h : (s178σA j₁ ω).Holds x)
    (hE : s059E15831 j₁ (s062U ω).card x) :
    MapsOnto (fun u v : Fin n => x (u, v) = true) frameA := by
  obtain ⟨-, hd⟩ := s062_mem_cfg.1 hω
  have hL1 := s178L1_sub j₁ (ω 3)
  set ω5 : Fin 5 → Finset (Fin n) := ![ω 0, ω 1, ω 2, s178L1 j₁ (ω 3), ω 3 \ s178L1 j₁ (ω 3)]
  have hd5 : ∀ a b, a ≠ b → Disjoint (ω5 a) (ω5 b) := by
    have h3 : ∀ i : Fin 4, i ≠ 3 → Disjoint (ω i) (s178L1 j₁ (ω 3)) := fun i hi =>
      (hd i 3 hi).mono_right hL1
    have h4 : ∀ i : Fin 4, i ≠ 3 → Disjoint (ω i) (ω 3 \ s178L1 j₁ (ω 3)) := fun i hi =>
      (hd i 3 hi).mono_right sdiff_subset
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [ω5] at hab ⊢ <;>
      first
      | exact hd _ _ (by decide)
      | exact h3 _ (by decide) | exact (h3 _ (by decide)).symm
      | exact h4 _ (by decide) | exact (h4 _ (by decide)).symm
      | exact disjoint_sdiff_self_right | exact disjoint_sdiff_self_left
  have hU5 : s178U ω5 = s062U ω := by
    ext u
    rw [s178_mem_U, s062_mem_U4]
    constructor
    · rintro ⟨a, ha⟩
      fin_cases a <;> simp [ω5] at ha
      · exact Or.inl ha
      · exact Or.inr (Or.inl ha)
      · exact Or.inr (Or.inr (Or.inl ha))
      · exact Or.inr (Or.inr (Or.inr (hL1 ha)))
      · exact Or.inr (Or.inr (Or.inr ha.1))
    · rintro (h | h | h | h)
      · exact ⟨0, by simpa [ω5] using h⟩
      · exact ⟨1, by simpa [ω5] using h⟩
      · exact ⟨2, by simpa [ω5] using h⟩
      · by_cases h' : u ∈ s178L1 j₁ (ω 3)
        · exact ⟨3, by simpa [ω5] using h'⟩
        · exact ⟨4, by simpa [ω5] using ⟨h, h'⟩⟩
  have hc3 : (ω5 3).card = j₁ := s178L1_card hj
  refine s178a_mapsOnto hd5 (by simpa [ω5] using h0) (s178σA_good h) ?_
  rw [hc3, hU5]; exact hE

end A

/-! ## (b): the specification on top of frame 40699 (Theorem 79, type B) -/

/-- The good event of (b) for `ω = (Q, R, T, V)`: `R → Q`, `Q → R`, `T → Q`, `T → V` absent; a
point outside `R ∪ T` hits `Q`, outside `Q` hits `R`, every point hits `T`, outside `T` hits
`V₂`; a point outside `U` receives an arrow from `T`; a point of `U \ T` hits `V₁`. -/
noncomputable def s178σC (j₁ : ℕ) (ω : Fin 4 → Finset (Fin n)) : Spec n where
  U := s062U ω
  Pos := ∅
  Neg := s079A false ω
  R := 6
  req := ![⟨true, ω 0, ω 1 ∪ ω 2⟩, ⟨true, ω 1, ω 0⟩, ⟨true, ω 2, ∅⟩,
    ⟨true, ω 3 \ s178L1 j₁ (ω 3), ω 2⟩, ⟨false, ω 2, s062U ω⟩,
    ⟨true, s178L1 j₁ (ω 3), (univ \ s062U ω) ∪ ω 2⟩]

section C

variable {j₁ : ℕ} {ω : Fin 4 → Finset (Fin n)}

lemma s178_mem_A79 {u v : Fin n} : (u, v) ∈ s079A false ω ↔
    ((u ∈ ω 1 ∧ v ∈ ω 0 ∨ u ∈ ω 0 ∧ v ∈ ω 1) ∨ u ∈ ω 2 ∧ v ∈ ω 0) ∨ u ∈ ω 2 ∧ v ∈ ω 3 := by
  simp only [s079A, Bool.false_eq_true, ↓reduceIte, mem_union, mem_product]

lemma s178σC_valid : (s178σC j₁ ω).Valid where
  pos_sub := empty_subset _
  neg_sub := by
    rintro ⟨u, v⟩ hi
    change (u, v) ∈ s079A false ω at hi
    rw [s178_mem_A79] at hi
    simp only [s178σC, mem_product, s062_mem_U4]
    tauto
  X_sub r := by
    have h3 : ω 3 ⊆ s062U ω := s062_sub_U ω 3
    fin_cases r
    · exact s062_sub_U ω 0
    · exact s062_sub_U ω 1
    · exact s062_sub_U ω 2
    · exact sdiff_subset.trans h3
    · exact s062_sub_U ω 2
    · exact (s178L1_sub _ _).trans h3
  disj := disjoint_empty_left _

/-- **The good event of (b) implies the event of Theorem 79, type B** (enlarged `V`). -/
theorem s178σC_holds_G {x : Fin n × Fin n → Bool} (h : (s178σC j₁ ω).Holds x) :
    s079Good false ω x := by
  obtain ⟨⟨-, hneg⟩, hE⟩ := h
  refine ⟨fun i hi => hneg i hi, ?_⟩
  rintro ⟨u, r⟩ hur
  rw [s079_mem_J] at hur
  simp only [s079Req] at hur
  fin_cases r
  · obtain ⟨w, hw, hx⟩ := s178_E_out (hE u) (σ := s178σC j₁ ω) (0 : Fin 6)
      (by have := hur.1 rfl; simp [s178σC, this.1, this.2]) rfl
    change w ∈ ω 0 at hw
    exact ⟨(u, w), by simp [s062H, s079rq, hw], hx⟩
  · obtain ⟨w, hw, hx⟩ := s178_E_out (hE u) (σ := s178σC j₁ ω) (1 : Fin 6) (hur.2.1 rfl) rfl
    change w ∈ ω 1 at hw
    exact ⟨(u, w), by simp [s062H, s079rq, hw], hx⟩
  · obtain ⟨w, hw, hx⟩ := s178_E_out (hE u) (σ := s178σC j₁ ω) (2 : Fin 6) (notMem_empty _) rfl
    change w ∈ ω 2 at hw
    exact ⟨(u, w), by simp [s062H, s079rq, hw], hx⟩
  · obtain ⟨w, hw, hx⟩ := s178_E_out (hE u) (σ := s178σC j₁ ω) (3 : Fin 6)
      (hur.2.2.2.1 rfl trivial) rfl
    change w ∈ ω 3 \ s178L1 j₁ (ω 3) at hw
    exact ⟨(u, w), by simp [s062H, s079rq, (mem_sdiff.1 hw).1], hx⟩
  · obtain ⟨w, hw, hx⟩ := s178_E_in (hE u) (σ := s178σC j₁ ω) (4 : Fin 6)
      (hur.2.2.2.2 rfl) rfl
    change w ∈ ω 2 at hw
    exact ⟨(w, u), by simp [s062H, s079rq, hw], hx⟩

/-- The requirement sets of (b) at an outside point use disjoint arrows. -/
lemma s178σC_H_disj {s : Fin 4 → ℕ} (hω : ω ∈ s062Cfg n s) {v : Fin n} (hv : v ∉ s062U ω)
    (r r' : Fin 6) (h : r ≠ r') :
    Disjoint (((s178σC j₁ ω).req r).H v) (((s178σC j₁ ω).req r').H v) := by
  obtain ⟨-, -, -, -, d01, d02, d03, d12, d13, d23⟩ := s062_cfg4 hω
  have hL1 := s178L1_sub j₁ (ω 3)
  have hX : ∀ r : Fin 6, v ∉ ((s178σC j₁ ω).req r).X := fun r hr =>
    hv ((s178σC_valid (j₁ := j₁) (ω := ω)).X_sub r hr)
  refine gsm_H_disj _ _ (hX r) fun ho => ?_
  rw [Finset.disjoint_left]
  intro w h1 h2
  fin_cases r <;> fin_cases r' <;>
    simp only [s178σC, Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, mem_sdiff,
      Bool.false_eq_true, Bool.true_eq_false] at h1 h2 ho h ⊢ <;>
    first
    | exact absurd rfl h
    | exact d01 w h1 h2 | exact d01 w h2 h1 | exact d02 w h1 h2 | exact d02 w h2 h1
    | exact d03 w h1 h2.1 | exact d03 w h2 h1.1 | exact d12 w h1 h2 | exact d12 w h2 h1
    | exact d13 w h1 h2.1 | exact d13 w h2 h1.1 | exact d23 w h1 h2.1 | exact d23 w h2 h1.1
    | exact d03 w h1 (hL1 h2) | exact d03 w h2 (hL1 h1) | exact d13 w h1 (hL1 h2)
    | exact d13 w h2 (hL1 h1) | exact d23 w h1 (hL1 h2) | exact d23 w h2 (hL1 h1)
    | exact h1.2 h2 | exact h2.2 h1

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- At a point of the support, the active requirements of (b) avoid the forbidden arrows. -/
lemma s178σC_supp_disj {s : Fin 4 → ℕ} (hω : ω ∈ s062Cfg n s) :
    ∀ v ∈ (s178σC j₁ ω).U, ∀ r ∈ (s178σC j₁ ω).act v,
      Disjoint (((s178σC j₁ ω).req r).H v) ((s178σC j₁ ω).Pos ∪ (s178σC j₁ ω).Neg) := by
  obtain ⟨-, -, -, -, d01, d02, d03, d12, d13, d23⟩ := s062_cfg4 hω
  have hL1 := s178L1_sub j₁ (ω 3)
  intro v hvU r hr
  simp only [Spec.act, mem_filter, mem_univ, true_and] at hr
  change v ∈ s062U ω at hvU
  rw [Finset.disjoint_left]
  rintro ⟨a, b⟩ h1 h2
  change (a, b) ∈ ∅ ∪ s079A false ω at h2
  rw [empty_union, s178_mem_A79] at h2
  fin_cases r <;>
    simp only [s178σC, Req.H, Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, mem_sdiff, mem_union,
      ↓reduceIte, Bool.false_eq_true, mem_product, mem_singleton, notMem_empty, not_false_eq_true,
      mem_univ, true_and, not_not, not_or] at h1 hr <;>
    first
    | exact absurd hvU hr
    | (obtain ⟨rfl, h1⟩ := h1
       rcases h2 with ((⟨h3, h4⟩ | ⟨h3, h4⟩) | ⟨h3, h4⟩) | ⟨h3, h4⟩ <;>
       first
      | exact hr h3
      | exact hr.1 h3
      | exact hr.2 h3
      | exact d01 b h4 h1
      | exact d01 b h1 h4
      | exact d01 b h4 h1.1
      | exact d01 b h1.1 h4
      | exact d01 b h4 (hL1 h1)
      | exact d01 b (hL1 h1) h4
      | exact d02 b h4 h1
      | exact d02 b h1 h4
      | exact d02 b h4 h1.1
      | exact d02 b h1.1 h4
      | exact d02 b h4 (hL1 h1)
      | exact d02 b (hL1 h1) h4
      | exact d03 b h4 h1
      | exact d03 b h1 h4
      | exact d03 b h4 h1.1
      | exact d03 b h1.1 h4
      | exact d03 b h4 (hL1 h1)
      | exact d03 b (hL1 h1) h4
      | exact d12 b h4 h1
      | exact d12 b h1 h4
      | exact d12 b h4 h1.1
      | exact d12 b h1.1 h4
      | exact d12 b h4 (hL1 h1)
      | exact d12 b (hL1 h1) h4
      | exact d13 b h4 h1
      | exact d13 b h1 h4
      | exact d13 b h4 h1.1
      | exact d13 b h1.1 h4
      | exact d13 b h4 (hL1 h1)
      | exact d13 b (hL1 h1) h4
      | exact d23 b h4 h1
      | exact d23 b h1 h4
      | exact d23 b h4 h1.1
      | exact d23 b h1.1 h4
      | exact d23 b h4 (hL1 h1)
      | exact d23 b (hL1 h1) h4)

/-- **One configuration of (b), from below.** -/
theorem s178σC_pr_ge {k c b J : ℕ} (hω : ω ∈ s062Cfg n ![k, c, b, J]) (hj : j₁ ≤ J) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hk : (1 - 1 / 2 : ℝ) ^ k ≤ ε) (hc : (1 - 1 / 2 : ℝ) ^ c ≤ ε)
    (hb : (1 - 1 / 2 : ℝ) ^ b ≤ ε) (hJ : (1 - 1 / 2 : ℝ) ^ (J - j₁) ≤ ε)
    (h1 : (1 - 1 / 2 : ℝ) ^ j₁ ≤ ε) (hs : ((k + c + b + J : ℕ) : ℝ) * (6 * ε) ≤ 1) :
    (1 - 1 / 2 : ℝ) ^ (2 * c * k + b * k + b * J) *
      ((1 - ((n - (k + c + b + J) : ℕ) : ℝ) * (1 - 1 / 2 : ℝ) ^ (J - j₁)) *
        (1 - ((k + c + b + J : ℕ) : ℝ) * (6 * ε))) *
      s062e0 (1 - 1 / 2) ![k, c, b, J] s079rq ^ (n - (k + c + b + J)) ≤
      pr (1 / 2) (s178σC j₁ ω).Holds := by
  obtain ⟨c0, c1, c2, c3, -⟩ := s062_cfg4 hω
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at c0 c1 c2 c3
  have hU : (s178σC j₁ ω).U.card = k + c + b + J := by
    change (s062U ω).card = _
    rw [s062_card_U hω]; simp [Fin.sum_univ_four]
  have hA : (s178σC j₁ ω).Neg.card = 2 * c * k + b * k + b * J := s079_card_A false hω
  have hL1 : (s178L1 j₁ (ω 3)).card = j₁ := s178L1_card (by omega)
  have hL2 : (ω 3 \ s178L1 j₁ (ω 3)).card = J - j₁ := by rw [s178L2_card (by omega), c3]
  have hq0 : (0 : ℝ) ≤ 1 - 1 / 2 := by norm_num
  have hq1 : (1 - 1 / 2 : ℝ) ≤ 1 := by norm_num
  have h := s178_pr_spec_ge (s178σC j₁ ω) s178σC_valid rfl
    (e := s062e0 (1 - 1 / 2) ![k, c, b, J] s079rq)
    (η := (1 - 1 / 2 : ℝ) ^ (J - j₁)) (s := ((k + c + b + J : ℕ) : ℝ) * (6 * ε))
    (s062e0_nonneg hq0 hq1 _ _) (pow_le_one₀ hq0 hq1) ?_ ?_ hs
  · rw [hA, hU] at h; exact h
  · intro v hv
    change v ∉ s062U ω at hv
    have hv' : ∀ i, v ∉ ω i := fun i h => hv (s062_sub_U ω i h)
    rw [gsm_pr_E_eq _ _ (fun r _ r' _ h => s178σC_H_disj hω hv r r' h)]
    unfold Spec.act
    rw [Finset.prod_filter]
    erw [Fin.prod_univ_six]
    simp only [s178σC, Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
      mem_union, mem_sdiff, mem_univ, true_and, hv, hv' 0, hv' 1, hv' 2, not_false_eq_true,
      or_self, or_false, notMem_empty, ↓reduceIte, not_true_eq_false, mul_one, c0, c1, c2, hL2]
    rw [s062e0]
    simp only [s079rq, Fin.prod_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
      Matrix.tail_cons]
    have a1 : 0 ≤ 1 - (1 - 1 / 2 : ℝ) ^ k := by have := pow_le_one₀ hq0 hq1 (n := k); linarith
    have a2 : 0 ≤ 1 - (1 - 1 / 2 : ℝ) ^ c := by have := pow_le_one₀ hq0 hq1 (n := c); linarith
    have a3 : 0 ≤ 1 - (1 - 1 / 2 : ℝ) ^ b := by have := pow_le_one₀ hq0 hq1 (n := b); linarith
    have a4 : 0 ≤ 1 - (1 - 1 / 2 : ℝ) ^ (J - j₁) := by
      have := pow_le_one₀ hq0 hq1 (n := J - j₁); linarith
    have a5 : 1 - (1 - 1 / 2 : ℝ) ^ J ≤ 1 := by have : (0 : ℝ) ≤ (1 - 1 / 2) ^ J := by positivity
                                                linarith
    have := mul_le_mul_of_nonneg_left a5 (mul_nonneg (mul_nonneg a1 a2) a3)
    have := mul_le_mul_of_nonneg_right this (mul_nonneg a3 a4)
    nlinarith
  · refine (s178_support_le (s178σC j₁ ω) hε0 ?_ (s178σC_supp_disj hω)).trans (le_of_eq ?_)
    · intro r
      fin_cases r <;> simp only [s178σC, Fin.zero_eta, Fin.isValue, Fin.mk_one,
        Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, c0, c1, c2,
        hL1, hL2] <;> assumption
    · rw [hU]; push_cast; rfl

/-- **A good configuration of (b) gives the event `Good178C`** for `(R, Q, T, V₁, V₂)`. -/
theorem s178σC_good {x : Fin n × Fin n → Bool} (h : (s178σC j₁ ω).Holds x) :
    Good178C ![ω 1, ω 0, ω 2, s178L1 j₁ (ω 3), ω 3 \ s178L1 j₁ (ω 3)] x := by
  obtain ⟨⟨-, hneg⟩, hE⟩ := h
  have hN : ∀ u v, (u, v) ∈ s079A false ω → x (u, v) = false := fun u v h => hneg _ h
  have hL1 := s178L1_sub j₁ (ω 3)
  have hU : ∀ u, u ∈ s178U ![ω 1, ω 0, ω 2, s178L1 j₁ (ω 3), ω 3 \ s178L1 j₁ (ω 3)] ↔
      u ∈ s062U ω := by
    intro u
    rw [s178_mem_U, s062_mem_U4]
    constructor
    · rintro ⟨a, ha⟩
      fin_cases a <;> simp at ha
      · exact Or.inr (Or.inl ha)
      · exact Or.inl ha
      · exact Or.inr (Or.inr (Or.inl ha))
      · exact Or.inr (Or.inr (Or.inr (hL1 ha)))
      · exact Or.inr (Or.inr (Or.inr ha.1))
    · rintro (h | h | h | h)
      · exact ⟨1, by simpa using h⟩
      · exact ⟨0, by simpa using h⟩
      · exact ⟨2, by simpa using h⟩
      · by_cases h' : u ∈ s178L1 j₁ (ω 3)
        · exact ⟨3, by simpa using h'⟩
        · exact ⟨4, by simpa using ⟨h, h'⟩⟩
  simp only [Good178C, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  refine ⟨fun u hu v hv => hN u v (by simp [s178_mem_A79, hu, hv]),
    fun u hu v hv => hN u v (by simp [s178_mem_A79, hu, hv]),
    fun u hu v hv => hN u v (by simp [s178_mem_A79, hu, hv]),
    fun u hu v hv => hN u v (by simp [s178_mem_A79, hu, hL1 hv]),
    fun u hu v hv => hN u v (by simp [s178_mem_A79, hu, (mem_sdiff.1 hv).1]),
    fun u hu => ?_, fun u hu1 hu2 => ?_, fun u => ?_, fun u hu => ?_, fun v hv => ?_,
    fun u hu hu2 => ?_⟩
  · exact s178_E_out (hE u) (σ := s178σC j₁ ω) (1 : Fin 6) hu rfl
  · exact s178_E_out (hE u) (σ := s178σC j₁ ω) (0 : Fin 6) (by simp [s178σC, hu1, hu2]) rfl
  · exact s178_E_out (hE u) (σ := s178σC j₁ ω) (2 : Fin 6) (notMem_empty _) rfl
  · exact s178_E_out (hE u) (σ := s178σC j₁ ω) (3 : Fin 6) hu rfl
  · have hv' : v ∉ s062U ω := by rw [← hU]; exact hv
    exact s178_E_in (hE v) (σ := s178σC j₁ ω) (4 : Fin 6) hv' rfl
  · have hu' : u ∈ s062U ω := by rw [← hU]; exact hu
    refine s178_E_out (hE u) (σ := s178σC j₁ ω) (5 : Fin 6) ?_ rfl
    change u ∉ (univ \ s062U ω) ∪ ω 2
    simp [hu', hu2]

/-- **A good configuration of (b) and the uniform facts give an `ℱ_C`-partition.** -/
theorem s178σC_map {s : Fin 4 → ℕ} (hω : ω ∈ s062Cfg n s) (h1 : (ω 1).Nonempty)
    (hj : j₁ ≤ (ω 3).card) {x : Fin n × Fin n → Bool} (h : (s178σC j₁ ω).Holds x)
    (hE : s059E15831 j₁ (s062U ω).card x) :
    MapsOnto (fun u v : Fin n => x (u, v) = true) frameC := by
  obtain ⟨-, hd⟩ := s062_mem_cfg.1 hω
  have hL1 := s178L1_sub j₁ (ω 3)
  set ω5 : Fin 5 → Finset (Fin n) := ![ω 1, ω 0, ω 2, s178L1 j₁ (ω 3), ω 3 \ s178L1 j₁ (ω 3)]
  have hd5 : ∀ a b, a ≠ b → Disjoint (ω5 a) (ω5 b) := by
    have h3 : ∀ i : Fin 4, i ≠ 3 → Disjoint (ω i) (s178L1 j₁ (ω 3)) := fun i hi =>
      (hd i 3 hi).mono_right hL1
    have h4 : ∀ i : Fin 4, i ≠ 3 → Disjoint (ω i) (ω 3 \ s178L1 j₁ (ω 3)) := fun i hi =>
      (hd i 3 hi).mono_right sdiff_subset
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [ω5] at hab ⊢ <;>
      first
      | exact hd _ _ (by decide)
      | exact h3 _ (by decide) | exact (h3 _ (by decide)).symm
      | exact h4 _ (by decide) | exact (h4 _ (by decide)).symm
      | exact disjoint_sdiff_self_right | exact disjoint_sdiff_self_left
  have hU5 : s178U ω5 = s062U ω := by
    ext u
    rw [s178_mem_U, s062_mem_U4]
    constructor
    · rintro ⟨a, ha⟩
      fin_cases a <;> simp [ω5] at ha
      · exact Or.inr (Or.inl ha)
      · exact Or.inl ha
      · exact Or.inr (Or.inr (Or.inl ha))
      · exact Or.inr (Or.inr (Or.inr (hL1 ha)))
      · exact Or.inr (Or.inr (Or.inr ha.1))
    · rintro (h | h | h | h)
      · exact ⟨1, by simpa [ω5] using h⟩
      · exact ⟨0, by simpa [ω5] using h⟩
      · exact ⟨2, by simpa [ω5] using h⟩
      · by_cases h' : u ∈ s178L1 j₁ (ω 3)
        · exact ⟨3, by simpa [ω5] using h'⟩
        · exact ⟨4, by simpa [ω5] using ⟨h, h'⟩⟩
  have hc3 : (ω5 3).card = j₁ := s178L1_card hj
  refine s178c_mapsOnto hd5 (by simpa [ω5] using h1) (s178σC_good h) ?_
  rw [hc3, hU5]; exact hE

end C

end Modal.S178B
