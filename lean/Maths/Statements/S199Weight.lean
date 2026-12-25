import Mathlib

/-!
# S199(b), the weight lemma (monograph Theorem 10.41, proof of (b))

**The weight lemma.** For `j < m` let `q j ∈ {0,1}^{j+1}`. For `s ∈ {0,1}^m` let `c(s)` be the
number of `j < m` such that `q j` is the initial segment of `s` of length `j + 1`. Then
`2^{-m} ∑_s 2^{-c(s)} ≤ 1 - ∑_{i=1}^m 4^{-i} = (2 + 4^{-m})/3`.

* `s199_weight_gen`, the book's general claim, for any set of marked nodes `M` of the binary tree
  of depth `d` (nodes are lists of booleans, a leaf `s : Fin d → Bool` has the prefixes
  `(List.ofFn s).take i`, `i ≤ d`): with `c(s)` the number of marked prefixes of `s`, `J` the set
  of depths `≤ d` of marked nodes and `ρ(j)` the rank of `j` in `J`,
  `∑_{j ∈ J} 2^{-j-ρ(j)} ≤ 2^{-d} ∑_s (1 - 2^{-c(s)})` (the book's `Λ ≥ ℓ_d(J)` divided by
  `2^d`).
* `s199Match`, `s199c`: the initial-segment test and the count `c(s)`; `s199_weight`: the lemma;
  `s199_weight_closed`: `1 - ∑_{i=1}^m 4^{-i} = (2 + 4^{-m})/3`.

**Proof.** The book proves the general claim by induction on the number of depths, splitting
the cube into the slabs of the shallowest marked depth. Here the induction is on the depth `d`
(split by the first coordinate), which needs neither at most one marked node per depth nor the
slabs: the root contributes `1 - 2^{-ε}` (`ε = 1` if the root is marked), each child subtree
`b` contributes its own claim scaled by `2^{-ε-1}`, and the rank of `j + 1` in `J` is at least
`ε` plus the rank of `j` in the depths of the child. The equality case is not formalised (not
needed).

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset

open Classical in
/-- The number of marked prefixes of a leaf `s` of the tree of depth `d`. -/
noncomputable def s199cnt (M : List Bool → Prop) (d : ℕ) (s : Fin d → Bool) : ℕ :=
  ∑ i ∈ range (d + 1), if M ((List.ofFn s).take i) then 1 else 0

open Classical in
/-- The depths `≤ d` of the marked nodes. -/
noncomputable def s199dep (M : List Bool → Prop) (d : ℕ) : Finset ℕ :=
  (range (d + 1)).filter fun i => ∃ l : List Bool, l.length = i ∧ M l

/-- The rank of `j` in `J`. -/
def s199rk (J : Finset ℕ) (j : ℕ) : ℕ := (J.filter (· ≤ j)).card

open Classical in
lemma s199cnt_cons (M : List Bool → Prop) (d : ℕ) (b : Bool) (s : Fin d → Bool) :
    s199cnt M (d + 1) (Fin.cons b s) =
      s199cnt (fun l => M (b :: l)) d s + (if M [] then 1 else 0) := by
  classical
  unfold s199cnt
  rw [sum_range_succ']
  have h : List.ofFn (Fin.cons b s : Fin (d + 1) → Bool) = b :: List.ofFn s := by
    rw [List.ofFn_succ]; simp
  simp only [h, List.take_succ_cons, List.take_zero]

lemma s199_sum_cons {d : ℕ} (F : (Fin (d + 1) → Bool) → ℝ) :
    ∑ s, F s = ∑ b : Bool, ∑ s : Fin d → Bool, F (Fin.cons b s) := by
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type]
  rfl

/-- **The general weight lemma** (the book's `Λ ≥ ℓ_d(J)`, divided by `2^d`). -/
theorem s199_weight_gen (d : ℕ) (M : List Bool → Prop) :
    ∑ j ∈ s199dep M d, (1 / 2 : ℝ) ^ (j + s199rk (s199dep M d) j) ≤
      (1 / 2 : ℝ) ^ d * ∑ s : Fin d → Bool, (1 - (1 / 2 : ℝ) ^ s199cnt M d s) := by
  classical
  induction d generalizing M with
  | zero =>
    have hc : ∀ s : Fin 0 → Bool, s199cnt M 0 s = if M [] then 1 else 0 := fun s => by
      simp [s199cnt]
    by_cases h0 : M []
    · have hD : s199dep M 0 = {0} := by
        ext i; simp only [s199dep, mem_filter, mem_range, mem_singleton]
        constructor
        · rintro ⟨hi, -⟩; omega
        · rintro rfl; exact ⟨by omega, [], rfl, h0⟩
      simp [hD, s199rk, hc, h0, filter_singleton]
      norm_num
    · have hD : s199dep M 0 = ∅ := by
        ext i; simp only [s199dep, mem_filter, mem_range, notMem_empty, iff_false, not_and]
        intro hi ⟨l, hl, hM⟩
        have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
        exact h0 (this ▸ hM)
      simp [hD, hc, h0]
  | succ d ih =>
    set ε : ℕ := if M [] then 1 else 0 with hε
    set D := s199dep M (d + 1) with hD
    let Mb : Bool → List Bool → Prop := fun b l => M (b :: l)
    let Db : Bool → Finset ℕ := fun b => s199dep (Mb b) d
    let Lb : Bool → ℝ := fun b => ∑ j ∈ Db b, (1 / 2 : ℝ) ^ (j + s199rk (Db b) j)
    let Rb : Bool → ℝ := fun b =>
      (1 / 2 : ℝ) ^ d * ∑ s : Fin d → Bool, (1 - (1 / 2 : ℝ) ^ s199cnt (Mb b) d s)
    have hLR : ∀ b, Lb b ≤ Rb b := fun b => ih (Mb b)
    have hε01 : ε = 0 ∨ ε = 1 := by rw [hε]; split_ifs <;> simp
    have hP0 : (∃ l : List Bool, l.length = 0 ∧ M l) ↔ M [] := by
      constructor
      · rintro ⟨l, hl, hM⟩; rwa [List.eq_nil_of_length_eq_zero hl] at hM
      · intro h; exact ⟨[], rfl, h⟩
    -- the right side
    let A : Bool → ℝ := fun b => ∑ s : Fin d → Bool, (1 / 2 : ℝ) ^ s199cnt (Mb b) d s
    have hcard : ∀ n : ℕ, ∑ _s : Fin n → Bool, (1 : ℝ) = 2 ^ n := fun n => by
      simp
    have h2d : ∀ n : ℕ, (1 / 2 : ℝ) ^ n * 2 ^ n = 1 := fun n => by rw [← mul_pow]; norm_num
    have hRb : ∀ b, Rb b = 1 - (1 / 2 : ℝ) ^ d * A b := fun b => by
      simp only [Rb, A, sum_sub_distrib, hcard, mul_sub, h2d]
    have hR : (1 / 2 : ℝ) ^ (d + 1) *
        ∑ s : Fin (d + 1) → Bool, (1 - (1 / 2 : ℝ) ^ s199cnt M (d + 1) s) =
        (1 - (1 / 2 : ℝ) ^ ε) + (1 / 2 : ℝ) ^ (ε + 1) * ∑ b : Bool, Rb b := by
      rw [s199_sum_cons, Fintype.sum_bool, Fintype.sum_bool, hRb, hRb]
      simp only [s199cnt_cons, ← hε, pow_add, sum_sub_distrib, hcard, ← sum_mul]
      have e1 := h2d d
      change (1 / 2 : ℝ) ^ d * (1 / 2) ^ 1 * (2 ^ d - A true * (1 / 2) ^ ε +
          (2 ^ d - A false * (1 / 2) ^ ε)) = _
      linear_combination e1
    -- the left side
    have hrk : ∀ b i, i ∈ Db b → ε + s199rk (Db b) i ≤ s199rk D (i + 1) := by
      intro b i hi
      let S := ((Db b).filter (· ≤ i)).image (· + 1)
      have hS : S ⊆ D.filter (· ≤ i + 1) := by
        intro j hj
        simp only [S, mem_image, mem_filter] at hj
        obtain ⟨j', ⟨hj', hji⟩, rfl⟩ := hj
        simp only [Db, s199dep, mem_filter, mem_range] at hj'
        obtain ⟨hj'd, l, hl, hM⟩ := hj'
        simp only [hD, s199dep, mem_filter, mem_range]
        exact ⟨⟨by omega, b :: l, by simp [hl], hM⟩, by omega⟩
      have hScard : S.card = s199rk (Db b) i :=
        card_image_of_injective _ (add_left_injective 1)
      by_cases h0 : M []
      · have h0S : 0 ∉ S := by simp [S]
        have hins : insert 0 S ⊆ D.filter (· ≤ i + 1) := by
          refine insert_subset ?_ hS
          simp only [hD, s199dep, mem_filter, mem_range]
          exact ⟨⟨by omega, hP0.2 h0⟩, by omega⟩
        have := card_le_card hins
        rw [card_insert_of_notMem h0S, hScard] at this
        simp only [hε, h0, ite_true]
        unfold s199rk at this ⊢
        omega
      · have := card_le_card hS
        rw [hScard] at this
        simp only [hε, h0, ite_false]
        unfold s199rk at this ⊢
        omega
    have hterm : ∀ i ∈ range (d + 1),
        (if (∃ l : List Bool, l.length = i + 1 ∧ M l) then
          (1 / 2 : ℝ) ^ (i + 1 + s199rk D (i + 1)) else 0) ≤
        ∑ b : Bool, (if i ∈ Db b then (1 / 2 : ℝ) ^ (ε + 1) *
          (1 / 2 : ℝ) ^ (i + s199rk (Db b) i) else 0) := by
      intro i hi
      split_ifs with hP
      · obtain ⟨l, hl, hM⟩ := hP
        cases l with
        | nil => simp at hl
        | cons b l =>
          have hib : i ∈ Db b := by
            simp only [Db, s199dep, mem_filter, mem_range]
            exact ⟨mem_range.1 hi, l, by simpa using hl, hM⟩
          have hle : (1 / 2 : ℝ) ^ (i + 1 + s199rk D (i + 1)) ≤
              (1 / 2 : ℝ) ^ (ε + 1) * (1 / 2 : ℝ) ^ (i + s199rk (Db b) i) := by
            rw [← pow_add]
            exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by have := hrk b i hib; omega)
          refine hle.trans ?_
          have hnn : ∀ c : Bool, 0 ≤ (if i ∈ Db c then (1 / 2 : ℝ) ^ (ε + 1) *
              (1 / 2 : ℝ) ^ (i + s199rk (Db c) i) else 0) := fun c => by
            split_ifs <;> positivity
          calc _ = (if i ∈ Db b then (1 / 2 : ℝ) ^ (ε + 1) *
                (1 / 2 : ℝ) ^ (i + s199rk (Db b) i) else 0) := by simp [hib]
            _ ≤ _ := single_le_sum (fun c _ => hnn c) (mem_univ b)
      · exact sum_nonneg fun c _ => by split_ifs <;> positivity
    have hL : ∑ j ∈ D, (1 / 2 : ℝ) ^ (j + s199rk D j) ≤
        (1 - (1 / 2 : ℝ) ^ ε) + (1 / 2 : ℝ) ^ (ε + 1) * ∑ b : Bool, Lb b := by
      have hsplit : ∑ j ∈ D, (1 / 2 : ℝ) ^ (j + s199rk D j) =
          ∑ i ∈ range (d + 1), (if (∃ l : List Bool, l.length = i + 1 ∧ M l) then
            (1 / 2 : ℝ) ^ (i + 1 + s199rk D (i + 1)) else 0) +
          (if (∃ l : List Bool, l.length = 0 ∧ M l) then
            (1 / 2 : ℝ) ^ (0 + s199rk D 0) else 0) := by
        have hsumD : ∀ f : ℕ → ℝ, ∑ j ∈ D, f j = ∑ j ∈ range (d + 1 + 1),
            if (∃ l : List Bool, l.length = j ∧ M l) then f j else 0 := fun f => by
          rw [hD, s199dep, sum_filter]
        exact (hsumD _).trans (by rw [sum_range_succ'])
      have h0 : (if (∃ l : List Bool, l.length = 0 ∧ M l) then
          (1 / 2 : ℝ) ^ (0 + s199rk D 0) else 0) = 1 - (1 / 2 : ℝ) ^ ε := by
        rw [if_congr hP0 rfl rfl]
        by_cases h0 : M []
        · have hD0 : D.filter (· ≤ 0) = {0} := by
            ext j
            simp only [hD, s199dep, mem_filter, mem_range, mem_singleton]
            constructor
            · rintro ⟨-, hj⟩; omega
            · rintro rfl; exact ⟨⟨by omega, hP0.2 h0⟩, le_rfl⟩
          simp only [h0, ite_true, s199rk, hD0, card_singleton, hε]
          norm_num
        · simp [h0, hε]
      have hsum : ∑ i ∈ range (d + 1), ∑ b : Bool, (if i ∈ Db b then (1 / 2 : ℝ) ^ (ε + 1) *
          (1 / 2 : ℝ) ^ (i + s199rk (Db b) i) else 0) =
          (1 / 2 : ℝ) ^ (ε + 1) * ∑ b : Bool, Lb b := by
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun b _ => ?_
        have hsub : ∀ f : ℕ → ℝ, ∑ j ∈ Db b, f j =
            ∑ j ∈ range (d + 1), if j ∈ Db b then f j else 0 := fun f => by
          rw [← sum_filter]
          congr 1
          ext j
          simp only [mem_filter, mem_range]
          refine ⟨fun hj => ⟨?_, hj⟩, fun h => h.2⟩
          simp only [Db, s199dep, mem_filter, mem_range] at hj
          exact hj.1
        simp only [Lb, mul_sum]
        rw [hsub]
      rw [hsplit, h0, ← hsum]
      linarith [sum_le_sum hterm]
    have hLb : ∑ b : Bool, Lb b ≤ ∑ b : Bool, Rb b := sum_le_sum fun b _ => hLR b
    rw [hR]
    have : (0 : ℝ) ≤ (1 / 2) ^ (ε + 1) := by positivity
    nlinarith


/-- `q j` is the initial segment of `s` of length `j + 1`. -/
def s199Match {m : ℕ} (q : (j : Fin m) → Fin (j + 1) → Bool) (s : Fin m → Bool) (j : Fin m) :
    Prop :=
  Fin.take (j + 1) j.isLt s = q j

open Classical in
/-- `c(s)`: the number of `j < m` with `q j` an initial segment of `s`. -/
noncomputable def s199c {m : ℕ} (q : (j : Fin m) → Fin (j + 1) → Bool) (s : Fin m → Bool) : ℕ :=
  (univ.filter (s199Match q s)).card

/-- `1 - ∑_{i=1}^m 4^{-i} = (2 + 4^{-m})/3`. -/
lemma s199_weight_closed (m : ℕ) :
    1 - ∑ i ∈ range m, (1 / 4 : ℝ) ^ (i + 1) = (2 + (1 / 4 : ℝ) ^ m) / 3 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [sum_range_succ]
    have : 1 - (∑ i ∈ range m, (1 / 4 : ℝ) ^ (i + 1) + (1 / 4) ^ (m + 1)) =
      (1 - ∑ i ∈ range m, (1 / 4 : ℝ) ^ (i + 1)) - (1 / 4) ^ (m + 1) := by ring
    rw [this, ih, pow_succ]
    ring

/-- **The weight lemma** of Theorem 199(b): `2^{-m} ∑_s 2^{-c(s)} ≤ 1 - ∑_{i=1}^m 4^{-i}`. -/
theorem s199_weight (m : ℕ) (q : (j : Fin m) → Fin (j + 1) → Bool) :
    (1 / 2 : ℝ) ^ m * ∑ s : Fin m → Bool, (1 / 2 : ℝ) ^ s199c q s ≤
      1 - ∑ i ∈ range m, (1 / 4 : ℝ) ^ (i + 1) := by
  classical
  let M : List Bool → Prop := fun l => ∃ j : Fin m, l = List.ofFn (q j)
  have hM0 : ¬ M [] := by
    rintro ⟨j, hj⟩
    have := congrArg List.length hj
    simp at this
  have hiff : ∀ s (j : Fin m), M ((List.ofFn s).take (j + 1)) ↔ s199Match q s j := by
    intro s j
    simp only [M, s199Match]
    rw [← Fin.ofFn_take_eq_take_ofFn j.isLt]
    constructor
    · rintro ⟨j', hj'⟩
      have hlen := congrArg List.length hj'
      simp only [List.length_ofFn] at hlen
      have hjj : j' = j := Fin.ext (by omega)
      subst hjj
      exact List.ofFn_injective hj'
    · intro h
      exact ⟨j, by rw [h]⟩
  have hcnt : ∀ s, s199cnt M m s = s199c q s := by
    intro s
    unfold s199cnt s199c
    rw [sum_range_succ', card_filter]
    simp only [List.take_zero, hM0, ite_false, add_zero]
    rw [← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : s199Match q s j
    · simp [h, (hiff s j).2 h]
    · have h' : ¬ M ((List.ofFn s).take (j + 1)) := fun h' => h ((hiff s j).1 h')
      simp [h, h']
  have hdep : s199dep M m = Icc 1 m := by
    ext i
    simp only [s199dep, mem_filter, mem_range, mem_Icc, M]
    constructor
    · rintro ⟨hi, l, rfl, j, rfl⟩
      simp only [List.length_ofFn]
      omega
    · rintro ⟨h1, h2⟩
      refine ⟨by omega, List.ofFn (q ⟨i - 1, by omega⟩), ?_, ⟨i - 1, by omega⟩, rfl⟩
      simp only [List.length_ofFn]
      omega
  have hrk : ∀ j ∈ Icc 1 m, s199rk (Icc 1 m) j = j := by
    intro j hj
    rw [mem_Icc] at hj
    unfold s199rk
    have : (Icc 1 m).filter (· ≤ j) = Icc 1 j := by
      ext i; simp only [mem_filter, mem_Icc]; omega
    rw [this, Nat.card_Icc]
    omega
  have hgen := s199_weight_gen m M
  rw [hdep, sum_congr rfl fun j hj => by rw [hrk j hj]] at hgen
  simp only [hcnt] at hgen
  have hL : ∑ j ∈ Icc 1 m, (1 / 2 : ℝ) ^ (j + j) = ∑ i ∈ range m, (1 / 4 : ℝ) ^ (i + 1) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
    refine sum_congr (by simp) fun i _ => ?_
    rw [← two_mul, pow_mul]
    norm_num
    ring
  rw [hL, sum_sub_distrib, mul_sub] at hgen
  have hcard : ∑ _s : Fin m → Bool, (1 : ℝ) = 2 ^ m := by simp
  have h2 : (1 / 2 : ℝ) ^ m * 2 ^ m = 1 := by rw [← mul_pow]; norm_num
  rw [hcard, h2] at hgen
  linarith

end Modal
