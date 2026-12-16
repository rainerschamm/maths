import Maths.Random.S064Part

/-!
# S83, part 1: frames with further points; cells and blocks

The hypotheses of Theorem 83 (`S083Hyp`): the non-central points are `y, h, s, c` and
`b₀, …, b_{r-1}` (`b : Fin r → X`); `h` is a host for `y`; among the points other than `y` the
only absent arrows are `c → s` and the loop at `s`; `y → s` and `y → c` (part (a)). The arrows
between `y` and the `bᵢ`, the loop at `y` and the arrows `s → y`, `c → y` are free.

The points are split, before looking at any arrow, into the residue classes modulo `r + 1`
(`W₀, …, W_r`, the book's blocks). For an anchor `v`, the **cell** of `bᵢ` is the set of points `z`
with `z → v` iff `bᵢ → y` and `v → z` iff `y → bᵢ`; the cluster of `bᵢ` is its cell inside
`W_{i+1}`, less the seed and its class. The event `s083Ev` (the book's `E_*⁺`): for all `v`, `w`,
every block and every cell, `w ≠ v` has at least `M` successors there, and `v` has at least `M`
successors `z` in every block with `z → v` prescribed. It fails with probability at most
`8 (r+1) n² n^M (7/8)^{⌊n/(r+1)⌋ - 2 - M}` (`s083_pr_not_Ev`), which tends to `0` for
`M ≤ 4 log₂ n` (`s083_notEv_tendsto`).
-/

namespace Modal.Random

open Finset Filter Topology

/-- The hypotheses of Theorem 83 (a), for a frame whose points are a central point `x`, the
non-central points `y, h, s, c` and further points `b i`. -/
structure S083Hyp {X : Type*} {r : ℕ} (RF : X → X → Prop) (x y h s c : X) (b : Fin r → X) :
    Prop where
  points : ∀ t, t = x ∨ t = y ∨ t = h ∨ t = s ∨ t = c ∨ ∃ i, t = b i
  central : IsCentral RF x
  distinct : y ≠ h ∧ y ≠ s ∧ y ≠ c ∧ h ≠ s ∧ h ≠ c ∧ s ≠ c ∧ x ≠ y ∧ x ≠ h ∧ x ≠ s ∧ x ≠ c
  b_inj : Function.Injective b
  b_ne : ∀ i, b i ≠ x ∧ b i ≠ y ∧ b i ≠ h ∧ b i ≠ s ∧ b i ≠ c
  /-- `h` is a host for `y`. -/
  host : s017IsHost RF x h y
  /-- Among the points other than `y`, the only absent arrows are `c → s` and the loop at `s`. -/
  compl : ∀ u v, u ≠ y → v ≠ y → (¬ RF u v ↔ (u = c ∧ v = s) ∨ (u = s ∧ v = s))
  /-- (a): `y → s` and `y → c`. -/
  ya : RF y s ∧ RF y c

section Frame

variable {X : Type*} {r : ℕ} {RF : X → X → Prop} {x y h s c : X} {b : Fin r → X}

lemma s083_noArrow (H : S083Hyp RF x y h s c b) {a d : X} (had : ¬ RF a d) :
    (a = c ∧ d = s) ∨ (a = s ∧ d = s) ∨ a = y ∨ d = y := by
  by_cases ha : a = y
  · exact Or.inr (Or.inr (Or.inl ha))
  by_cases hd : d = y
  · exact Or.inr (Or.inr (Or.inr hd))
  rcases (H.compl a d ha hd).1 had with h1 | h1
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)

end Frame

/-! ## Blocks -/

section Blocks

variable {n : ℕ}

/-- The block index: `none` for `W₀`, `some i` for `W_{i+1}`. -/
def s083g (r : ℕ) (u : Fin n) : Option (Fin r) :=
  if h : u.val % (r + 1) = 0 then none
  else some ⟨u.val % (r + 1) - 1, by
    have := Nat.mod_lt u.val (by omega : 0 < r + 1); omega⟩

lemma s083_g_some {r : ℕ} {u : Fin n} {i : Fin r} :
    s083g r u = some i ↔ u.val % (r + 1) = i.val + 1 := by
  unfold s083g
  split_ifs with h0
  · simp only [false_iff]; omega
  · simp only [Option.some.injEq]
    constructor
    · intro e; rw [← e]; simp only; omega
    · intro e; ext; simp only; omega

lemma s083_g_none {r : ℕ} {u : Fin n} : s083g r u = none ↔ u.val % (r + 1) = 0 := by
  unfold s083g
  split_ifs with h0 <;> simp [h0]

/-- Each residue class has at least `⌊n/m⌋` points. -/
lemma s083_card_class {m j : ℕ} (hj : j < m) :
    n / m ≤ (univ.filter fun z : Fin n => z.val % m = j).card := by
  have hm : 0 < m := by omega
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  have hmap : ∀ k ∈ range (n / m), k * m + j < n := by
    intro k hk
    have hk' : k + 1 ≤ n / m := mem_range.1 hk
    have h1 : (k + 1) * m ≤ n / m * m := Nat.mul_le_mul_right m hk'
    have h2 : n / m * m ≤ n := Nat.div_mul_le_self n m
    have : k * m + j < (k + 1) * m := by rw [add_mul, one_mul]; omega
    omega
  calc n / m = (range (n / m)).card := (card_range _).symm
    _ ≤ _ := by
      refine card_le_card_of_injOn (fun k => if hk : k * m + j < n then ⟨k * m + j, hk⟩
        else ⟨0, hn⟩) ?_ ?_
      · intro k hk
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
        rw [dite_eq_left_of_eq_true (eq_true (hmap k hk))]
        simp only
        rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hj]
      · intro k hk k' hk' e
        simp only [dite_eq_left_of_eq_true (eq_true (hmap k hk)),
          dite_eq_left_of_eq_true (eq_true (hmap k' hk')), Fin.mk.injEq] at e
        have := Nat.add_right_cancel e
        exact Nat.eq_of_mul_eq_mul_right hm this

end Blocks

/-! ## The event `Ev⁺` -/

section Ev

variable {n : ℕ}

/-- The book's `E_*⁺` (for blocks given by residues modulo `r + 1`). -/
def s083Ev (r M : ℕ) (x : Fin n × Fin n → Bool) : Prop :=
  ∀ v w : Fin n, ∀ j : ℕ, j < r + 1 → ∀ β γ : Bool,
    (w ≠ v → M ≤ (univ.filter fun z => z ≠ v ∧ z ≠ w ∧ z.val % (r + 1) = j ∧
      x (w, z) = true ∧ x (z, v) = β ∧ x (v, z) = γ).card) ∧
    M ≤ (univ.filter fun z => z ≠ v ∧ z.val % (r + 1) = j ∧ x (v, z) = true ∧
      x (z, v) = β).card

/-- At most `M` of independent events of probability at least `1/8`. -/
lemma s083_pr_few (hn : 1 ≤ n) (V : Finset (Fin n)) {N : ℕ} (hN : N ≤ V.card)
    (B : Fin n → (Fin n × Fin n → Bool) → Prop) [∀ x, DecidablePred fun z => B z x]
    (K : Fin n → Set (Fin n × Fin n))
    (hdep : ∀ z ∈ V, DependsOn (B z) (K z))
    (hdisj : ∀ z ∈ V, ∀ z' ∈ V, z ≠ z' → Disjoint (K z) (K z'))
    (hρ : ∀ z ∈ V, pr (1 / 2 : ℝ) (fun x => ¬ B z x) ≤ 7 / 8) (M : ℕ) :
    pr (1 / 2 : ℝ) (fun x => (V.filter fun z => B z x).card < M) ≤
      (n : ℝ) ^ M * (7 / 8 : ℝ) ^ (N - M) := by
  classical
  have hfew := s062_pr_few_le (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num) V B K hdep hdisj
    (by norm_num) hρ M
  have hVn : V.card ≤ n := by
    calc V.card ≤ (univ : Finset (Fin n)).card := card_le_card (subset_univ _)
      _ = n := by simp
  calc pr (1 / 2 : ℝ) (fun x => (V.filter fun z => B z x).card < M)
      ≤ pr (1 / 2 : ℝ) (fun x => (V.filter fun z => B z x).card ≤ M) :=
        pr_mono (by norm_num) (by norm_num) fun x hx => hx.le
    _ ≤ (V.card.choose (V.card - M) : ℝ) * (7 / 8 : ℝ) ^ (V.card - M) := by convert hfew
    _ ≤ (n : ℝ) ^ M * (7 / 8 : ℝ) ^ (N - M) := by
        by_cases hM : M ≤ V.card
        · rw [Nat.choose_symm hM]
          have h1 : (V.card.choose M : ℝ) ≤ (n : ℝ) ^ M := by
            calc (V.card.choose M : ℝ) ≤ (V.card : ℝ) ^ M := by
                  exact_mod_cast Nat.choose_le_pow _ _
              _ ≤ (n : ℝ) ^ M := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hVn) M
          have h2 : (7 / 8 : ℝ) ^ (V.card - M) ≤ (7 / 8 : ℝ) ^ (N - M) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          exact mul_le_mul h1 h2 (by positivity) (by positivity)
        · simp only [show V.card - M = 0 by omega, Nat.choose_zero_right, pow_zero,
            Nat.cast_one]
          have : (1 : ℝ) ≤ (n : ℝ) ^ M := one_le_pow₀ (by exact_mod_cast hn)
          have : (1 : ℝ) ≤ (7 / 8 : ℝ) ^ (N - M) := by
            rw [show N - M = 0 by omega]; simp
          nlinarith

lemma s083_af (b : Bool) : af (1 / 2 : ℝ) b = 1 / 2 := by cases b <;> norm_num [af]

/-- The probability of prescribing two or three distinct arrows. -/
lemma s083_pr_two {i j : Fin n × Fin n} (hij : i ≠ j) (β γ : Bool) :
    pr (1 / 2 : ℝ) (fun x : Fin n × Fin n → Bool => x i = β ∧ x j = γ) = 1 / 4 := by
  classical
  have h := pr_allEq (p := (1 / 2 : ℝ)) {i, j} (fun k => if k = i then β else γ)
  rw [Finset.prod_pair hij, s083_af, s083_af] at h
  rw [show (1 / 4 : ℝ) = 1 / 2 * (1 / 2) by norm_num, ← h]
  refine pr_congr fun x => ?_
  simp [hij.symm]

lemma s083_pr_three {i j k : Fin n × Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (β γ δ : Bool) :
    pr (1 / 2 : ℝ) (fun x : Fin n × Fin n → Bool => x i = β ∧ x j = γ ∧ x k = δ) = 1 / 8 := by
  classical
  have h := pr_allEq (p := (1 / 2 : ℝ)) {i, j, k}
    (fun l => if l = i then β else if l = j then γ else δ)
  rw [Finset.prod_insert (by simp [hij, hik]), Finset.prod_pair hjk, s083_af, s083_af,
    s083_af] at h
  rw [show (1 / 8 : ℝ) = 1 / 2 * (1 / 2 * (1 / 2)) by norm_num, ← h]
  refine pr_congr fun x => ?_
  simp [hij.symm, hik.symm, hjk.symm]

set_option maxHeartbeats 1000000 in
/-- `Pr(¬ Ev⁺) ≤ 8 (r+1) n² n^M (7/8)^{⌊n/(r+1)⌋ - 2 - M}`. -/
theorem s083_pr_not_Ev (hn : 1 ≤ n) (r M : ℕ) :
    pr (1 / 2 : ℝ) (fun x : Fin n × Fin n → Bool => ¬ s083Ev r M x) ≤
      8 * (r + 1) * (n : ℝ) ^ 2 * ((n : ℝ) ^ M * (7 / 8 : ℝ) ^ (n / (r + 1) - 2 - M)) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set N := n / (r + 1) - 2 with hN
  set q := (n : ℝ) ^ M * (7 / 8 : ℝ) ^ (N - M) with hq
  have hq0 : 0 ≤ q := by positivity
  -- the count with `w ≠ v`
  have h3 : ∀ v w : Fin n, w ≠ v → ∀ j < r + 1, ∀ β γ : Bool,
      pr (1 / 2 : ℝ) (fun x => (univ.filter fun z => z ≠ v ∧ z ≠ w ∧ z.val % (r + 1) = j ∧
        x (w, z) = true ∧ x (z, v) = β ∧ x (v, z) = γ).card < M) ≤ q := by
    intro v w hwv j hj β γ
    set V := univ.filter fun z : Fin n => z ≠ v ∧ z ≠ w ∧ z.val % (r + 1) = j with hV
    have hVc : N ≤ V.card := by
      have h1 := s083_card_class (n := n) hj
      have : (univ.filter fun z : Fin n => z.val % (r + 1) = j) ⊆ V ∪ {v, w} := by
        intro z hz
        simp only [hV, mem_filter, mem_univ, true_and, mem_union, mem_insert,
          mem_singleton] at hz ⊢
        by_cases h1 : z = v
        · exact Or.inr (Or.inl h1)
        by_cases h2 : z = w
        · exact Or.inr (Or.inr h2)
        exact Or.inl ⟨h1, h2, hz⟩
      have h2 := (card_le_card this).trans (card_union_le _ _)
      have h3 := card_le_two (a := v) (b := w)
      omega
    have e : (fun x : Fin n × Fin n → Bool => (univ.filter fun z => z ≠ v ∧ z ≠ w ∧
        z.val % (r + 1) = j ∧ x (w, z) = true ∧ x (z, v) = β ∧ x (v, z) = γ).card < M) =
        fun x => (V.filter fun z => x (w, z) = true ∧ x (z, v) = β ∧ x (v, z) = γ).card < M := by
      funext x
      rw [hV, Finset.filter_filter]
      congr! 3
      simp only [and_assoc]
    rw [e]
    refine s083_pr_few hn V hVc
      (fun z x => x (w, z) = true ∧ x (z, v) = β ∧ x (v, z) = γ)
      (fun z => {(w, z), (z, v), (v, z)}) ?_ ?_ ?_ M
    · intro z _ x y hxy
      beta_reduce
      rw [hxy (w, z) (by simp), hxy (z, v) (by simp), hxy (v, z) (by simp)]
    · intro z hz z' hz' hne
      simp only [hV, mem_filter, mem_univ, true_and] at hz hz'
      rw [Set.disjoint_left]
      intro i hi hi'
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hi'
      rcases hi with rfl | rfl | rfl <;> rcases hi' with h' | h' | h' <;>
        simp only [Prod.mk.injEq] at h' <;> tauto
    · intro z hz
      simp only [hV, mem_filter, mem_univ, true_and] at hz
      have hne1 : (w, z) ≠ (z, v) := fun e => hz.1 (Prod.ext_iff.1 e).2
      have hne2 : (w, z) ≠ (v, z) := fun e => hwv (Prod.ext_iff.1 e).1
      have hne3 : (z, v) ≠ (v, z) := fun e => hz.1 (Prod.ext_iff.1 e).1
      have := pr_add_not (p := (1 / 2 : ℝ))
        (fun x : Fin n × Fin n → Bool => x (w, z) = true ∧ x (z, v) = β ∧ x (v, z) = γ)
      rw [s083_pr_three hne1 hne2 hne3] at this
      linarith
  -- the count for `v` itself
  have h2 : ∀ v : Fin n, ∀ j < r + 1, ∀ β : Bool,
      pr (1 / 2 : ℝ) (fun x => (univ.filter fun z => z ≠ v ∧ z.val % (r + 1) = j ∧
        x (v, z) = true ∧ x (z, v) = β).card < M) ≤ q := by
    intro v j hj β
    set V := univ.filter fun z : Fin n => z ≠ v ∧ z.val % (r + 1) = j with hV
    have hVc : N ≤ V.card := by
      have h1 := s083_card_class (n := n) hj
      have : (univ.filter fun z : Fin n => z.val % (r + 1) = j) ⊆ V ∪ {v} := by
        intro z hz
        simp only [hV, mem_filter, mem_univ, true_and, mem_union, mem_singleton] at hz ⊢
        by_cases h1 : z = v
        · exact Or.inr h1
        exact Or.inl ⟨h1, hz⟩
      have h2 := (card_le_card this).trans (card_union_le _ _)
      rw [card_singleton] at h2
      omega
    have e : (fun x : Fin n × Fin n → Bool => (univ.filter fun z => z ≠ v ∧
        z.val % (r + 1) = j ∧ x (v, z) = true ∧ x (z, v) = β).card < M) =
        fun x => (V.filter fun z => x (v, z) = true ∧ x (z, v) = β).card < M := by
      funext x
      rw [hV, Finset.filter_filter]
      congr! 3
      simp only [and_assoc]
    rw [e]
    refine s083_pr_few hn V hVc (fun z x => x (v, z) = true ∧ x (z, v) = β)
      (fun z => {(v, z), (z, v)}) ?_ ?_ ?_ M
    · intro z _ x y hxy
      beta_reduce
      rw [hxy (v, z) (by simp), hxy (z, v) (by simp)]
    · intro z hz z' hz' hne
      simp only [hV, mem_filter, mem_univ, true_and] at hz hz'
      rw [Set.disjoint_left]
      intro i hi hi'
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hi'
      rcases hi with rfl | rfl <;> rcases hi' with h' | h' <;>
        simp only [Prod.mk.injEq] at h' <;> tauto
    · intro z hz
      simp only [hV, mem_filter, mem_univ, true_and] at hz
      have hne : (v, z) ≠ (z, v) := fun e => hz.1 (Prod.ext_iff.1 e).1.symm
      have := pr_add_not (p := (1 / 2 : ℝ))
        (fun x : Fin n × Fin n → Bool => x (v, z) = true ∧ x (z, v) = β)
      rw [s083_pr_two hne] at this
      linarith
  -- the union bound
  set J := range (r + 1)
  calc pr (1 / 2 : ℝ) (fun x : Fin n × Fin n → Bool => ¬ s083Ev r M x)
      ≤ pr (1 / 2 : ℝ) (fun x => ∃ v ∈ (univ : Finset (Fin n)), ∃ w ∈ (univ : Finset (Fin n)),
          ∃ j ∈ J, ∃ β ∈ (univ : Finset Bool), ∃ γ ∈ (univ : Finset Bool),
          (w ≠ v ∧ (univ.filter fun z => z ≠ v ∧ z ≠ w ∧ z.val % (r + 1) = j ∧
            x (w, z) = true ∧ x (z, v) = β ∧ x (v, z) = γ).card < M) ∨
          (univ.filter fun z => z ≠ v ∧ z.val % (r + 1) = j ∧ x (v, z) = true ∧
            x (z, v) = β).card < M) := by
        refine pr_mono hp hp1 fun x hx => ?_
        simp only [s083Ev, not_forall, not_and_or, not_le] at hx
        obtain ⟨v, w, j, hj, β, γ, hx⟩ := hx
        refine ⟨v, mem_univ _, w, mem_univ _, j, mem_range.2 hj, β, mem_univ _, γ, mem_univ _, ?_⟩
        rcases hx with hx | hx
        · left; obtain ⟨h1, h2⟩ := hx; exact ⟨h1, h2⟩
        · right; exact hx
    _ ≤ ∑ _v : Fin n, ∑ _w : Fin n, ∑ _j ∈ J, ∑ _β : Bool, ∑ _γ : Bool, (q + q) := by
        refine (pr_exists_le hp hp1 _ _).trans (Finset.sum_le_sum fun v _ => ?_)
        refine (pr_exists_le hp hp1 _ _).trans (Finset.sum_le_sum fun w _ => ?_)
        refine (pr_exists_le hp hp1 _ _).trans (Finset.sum_le_sum fun j hj => ?_)
        refine (pr_exists_le hp hp1 _ _).trans (Finset.sum_le_sum fun β _ => ?_)
        refine (pr_exists_le hp hp1 _ _).trans (Finset.sum_le_sum fun γ _ => ?_)
        refine (pr_or_le hp hp1 _ _).trans (add_le_add ?_ (h2 v j (mem_range.1 hj) β))
        by_cases hwv : w ≠ v
        · exact (pr_mono hp hp1 fun x hx => hx.2).trans (h3 v w hwv j (mem_range.1 hj) β γ)
        · refine le_trans (pr_mono hp hp1 (B := fun _ => False) fun x hx => hwv hx.1) ?_
          rw [pr_false]; exact hq0
    _ = 8 * (r + 1) * (n : ℝ) ^ 2 * q := by
        simp only [Finset.sum_const, card_univ, Fintype.card_fin, Fintype.card_bool, J,
          card_range, nsmul_eq_mul]
        push_cast; ring

/-- `8 (r+1) n² n^M (7/8)^{⌊n/(r+1)⌋ - 2 - M} → 0` when `M ≤ 4 log₂ n`. -/
theorem s083_notEv_tendsto (r : ℕ) (M : ℕ → ℕ)
    (hM : ∀ᶠ n : ℕ in atTop, (M n : ℝ) ≤ 4 * s059L n) :
    Tendsto (fun n : ℕ => 8 * (r + 1) * (n : ℝ) ^ 2 *
      ((n : ℝ) ^ M n * (7 / 8 : ℝ) ^ (n / (r + 1) - 2 - M n))) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => 8 * (r + 1) * Real.exp (-((n : ℝ) / (16 * (r + 1)))))
      atTop (𝓝 0) := by
    have : Tendsto (fun n : ℕ => -((n : ℝ) / (16 * (r + 1)))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp
        ((tendsto_natCast_atTop_atTop).atTop_div_const (by positivity))
    simpa using (Real.tendsto_exp_atBot.comp this).const_mul (8 * (r + 1 : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => by positivity) ?_
  have e1 := s062_ev_small 2 (b := 1) one_pos (1000 * (r + 1)) (c := 1) one_pos
  filter_upwards [hM, e1, s059_tendsto_L.eventually_ge_atTop 8, eventually_ge_atTop 1]
    with n hMn h1 hL hn
  set L := s059L n with hL'
  have hnL : (n : ℝ) = (2 : ℝ) ^ L := (s059_two_pow_L hn).symm
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hr0 : (0 : ℝ) < r + 1 := by positivity
  -- `1000 (r+1) L² ≤ n`
  have hbig : 1000 * (r + 1) * L ^ 2 ≤ (n : ℝ) := by
    have hinv : (2 : ℝ) ^ (-L) = (n : ℝ)⁻¹ := by rw [hL']; exact (s062_inv_n hn).symm
    simp only [one_mul] at h1
    rw [hinv, show 1000 * ((r : ℝ) + 1) * (L ^ 2 * (n : ℝ)⁻¹) = 1000 * (r + 1) * L ^ 2 / n by
      ring, div_le_one hn0] at h1
    exact h1
  have hpow : (n : ℝ) ^ 2 * (n : ℝ) ^ M n ≤ Real.exp ((M n + 2) * L) := by
    rw [← pow_add, hnL, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      Real.rpow_def_of_pos (by norm_num)]
    refine Real.exp_le_exp.2 ?_
    have hl2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have : (0 : ℝ) ≤ L * ((2 + M n : ℕ) : ℝ) := by positivity
    have h' := mul_le_mul_of_nonneg_right hl2 this
    push_cast at h' ⊢
    linarith
  have h78 : (7 / 8 : ℝ) ^ (n / (r + 1) - 2 - M n) ≤
      Real.exp (-(((n / (r + 1) - 2 - M n : ℕ) : ℝ) / 8)) := by
    have : (7 / 8 : ℝ) ≤ Real.exp (-(1 / 8)) := by
      have := Real.add_one_le_exp (-(1 / 8 : ℝ)); linarith
    calc (7 / 8 : ℝ) ^ (n / (r + 1) - 2 - M n) ≤ Real.exp (-(1 / 8)) ^ (n / (r + 1) - 2 - M n) :=
          pow_le_pow_left₀ (by norm_num) this _
      _ = _ := by rw [← Real.exp_natCast_mul]; ring_nf
  -- `⌊n/(r+1)⌋ - 2 - M ≥ n/(r+1) - 3 - M`
  have hdiv : (n : ℝ) / (r + 1) - 1 ≤ ((n / (r + 1) : ℕ) : ℝ) := by
    have h := Nat.lt_div_mul_add (a := n) (Nat.succ_pos r)
    have : (n : ℝ) < (n / (r + 1) : ℕ) * (r + 1) + (r + 1) := by exact_mod_cast h
    rw [div_sub_one hr0.ne', div_le_iff₀ hr0]; linarith
  have hj : (n : ℝ) / (r + 1) - 3 - M n ≤ ((n / (r + 1) - 2 - M n : ℕ) : ℝ) := by
    rcases le_or_gt (2 + M n) (n / (r + 1)) with h | h
    · rw [show n / (r + 1) - 2 - M n = n / (r + 1) - (2 + M n) by omega, Nat.cast_sub h]
      push_cast; linarith
    · have : ((n / (r + 1) : ℕ) : ℝ) < ((2 + M n : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at this
      have : (0 : ℝ) ≤ ((n / (r + 1) - 2 - M n : ℕ) : ℝ) := by positivity
      linarith
  have hfrac : (n : ℝ) / (r + 1) = n * (r + 1 : ℝ)⁻¹ := by ring
  have hL0 : 0 ≤ L := by linarith
  calc 8 * (r + 1) * (n : ℝ) ^ 2 * ((n : ℝ) ^ M n * (7 / 8 : ℝ) ^ (n / (r + 1) - 2 - M n))
      = 8 * (r + 1) * ((n : ℝ) ^ 2 * (n : ℝ) ^ M n) * (7 / 8 : ℝ) ^ (n / (r + 1) - 2 - M n) := by
        ring
    _ ≤ 8 * (r + 1) * Real.exp ((M n + 2) * L) *
          Real.exp (-(((n / (r + 1) - 2 - M n : ℕ) : ℝ) / 8)) := by gcongr
    _ = 8 * (r + 1) * Real.exp ((M n + 2) * L - ((n / (r + 1) - 2 - M n : ℕ) : ℝ) / 8) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ 8 * (r + 1) * Real.exp (-((n : ℝ) / (16 * (r + 1)))) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        have e16 : (n : ℝ) / (16 * (r + 1)) = (n : ℝ) / (r + 1) / 16 := by
          rw [div_div, mul_comm]
        rw [e16]
        have h5 : 1000 * L ^ 2 ≤ (n : ℝ) / (r + 1) := by
          rw [le_div_iff₀ hr0]; nlinarith
        nlinarith

end Ev

/-! ## The partition -/

section Partition

variable {X : Type*} {r : ℕ} {RF : X → X → Prop} {x y h s c : X} {b : Fin r → X} {n : ℕ}

open Classical in
/-- The map of the partition: `v ↦ y`, `S ↦ s`, `C ↦ c`; a point of `W_{i+1}` in the cell of
`bᵢ` goes to `bᵢ`; the others to `x` or `h` according to the arrow to `v`. -/
noncomputable def s083map (x y h s c : X) (b : Fin r → X) (β γ : Fin r → Bool)
    (S C : Finset (Fin n)) (v : Fin n) (xs : Fin n × Fin n → Bool) (u : Fin n) : X :=
  if u = v then y else if u ∈ S then s else if u ∈ C then c else
  match s083g r u with
  | some i => if xs (u, v) = β i ∧ xs (v, u) = γ i then b i
      else if xs (u, v) = true then x else h
  | none => if xs (u, v) = true then x else h

/-- `u` lies in the cell of `bᵢ` inside `W_{i+1}`. -/
def s083In (β γ : Fin r → Bool) (v : Fin n) (xs : Fin n × Fin n → Bool) (u : Fin n) : Prop :=
  ∃ i, s083g r u = some i ∧ xs (u, v) = β i ∧ xs (v, u) = γ i

lemma s083_key (β γ : Fin r → Bool) (S C : Finset (Fin n)) (v : Fin n)
    (xs : Fin n × Fin n → Bool) (u : Fin n) :
    (u = v ∧ s083map x y h s c b β γ S C v xs u = y) ∨
    (u ≠ v ∧ u ∈ S ∧ s083map x y h s c b β γ S C v xs u = s) ∨
    (u ≠ v ∧ u ∉ S ∧ u ∈ C ∧ s083map x y h s c b β γ S C v xs u = c) ∨
    (u ≠ v ∧ u ∉ S ∪ C ∧ ∃ i, s083g r u = some i ∧ xs (u, v) = β i ∧ xs (v, u) = γ i ∧
      s083map x y h s c b β γ S C v xs u = b i) ∨
    (u ≠ v ∧ u ∉ S ∪ C ∧ ¬ s083In β γ v xs u ∧ xs (u, v) = true ∧
      s083map x y h s c b β γ S C v xs u = x) ∨
    (u ≠ v ∧ u ∉ S ∪ C ∧ ¬ s083In β γ v xs u ∧ xs (u, v) = false ∧
      s083map x y h s c b β γ S C v xs u = h) := by
  classical
  unfold s083map
  by_cases h1 : u = v
  · simp [h1]
  by_cases h2 : u ∈ S
  · simp [h1, h2]
  by_cases h3 : u ∈ C
  · simp [h1, h2, h3]
  have hT : u ∉ S ∪ C := by simp [h2, h3]
  simp only [h1, h2, h3, ↓reduceIte]
  rcases hg : s083g r u with _ | i
  · have hn : ¬ s083In β γ v xs u := fun ⟨i, hi, _⟩ => by rw [hg] at hi; cases hi
    cases hx : xs (u, v)
    · simp [h1, hT, hn]
    · simp [h1, hT, hn]
  · by_cases hc : xs (u, v) = β i ∧ xs (v, u) = γ i
    · simp [hc, h1, hT]
    · have hn : ¬ s083In β γ v xs u := fun ⟨j, hj, hj1, hj2⟩ => by
        rw [hg] at hj; cases hj; exact hc ⟨hj1, hj2⟩
      simp only [hc, ↓reduceIte]
      cases hx : xs (u, v)
      · simp [h1, hT, hn]
      · simp [h1, hT, hn]

-- one long case analysis
set_option maxHeartbeats 1000000 in
/-- **A configuration gives a partition** (Theorem 83 (a)). -/
theorem s083_partition (H : S083Hyp RF x y h s c b) {b₁ b₂ ℓ : Bool} (hb₁ : RF s y ↔ b₁ = true)
    (hb₂ : RF c y ↔ b₂ = true) (hℓ : RF y y ↔ ℓ = true) {β γ : Fin r → Bool}
    (hβ : ∀ i, RF (b i) y ↔ β i = true) (hγ : ∀ i, RF y (b i) ↔ γ i = true)
    {k c' : ℕ} (hk : 1 ≤ k) (hc : 1 ≤ c')
    {ω : Fin 3 → Finset (Fin n)} (hω : ω ∈ s062Cfg n (s064s k c')) {xs : Fin n × Fin n → Bool}
    (hG : s064Good b₁ b₂ ℓ ω xs) (hE : s083Ev r (k + c' + 1) xs) :
    MapsOnto (fun u w : Fin n => xs (u, w) = true) RF := by
  classical
  obtain ⟨hyh, hys, hyc, hhs, hhc, hsc, hxy, hxh, hxs, hxc⟩ := H.distinct
  obtain ⟨h0, h1, h2, d01, d02, d12⟩ := s064_cfg hω
  obtain ⟨v, hv⟩ := card_eq_one.1 h2
  set S := ω 0
  set C := ω 1
  have hvV : v ∈ ω 2 := by rw [hv]; exact mem_singleton_self _
  have hvS : v ∉ S := fun e => Finset.disjoint_left.1 d02 e hvV
  have hvC : v ∉ C := fun e => Finset.disjoint_left.1 d12 e hvV
  have hTc : (S ∪ C).card < k + c' + 1 := by rw [card_union_of_disjoint d01, h0, h1]; omega
  have key := s083_key (x := x) (y := y) (h := h) (s := s) (c := c) (b := b) β γ S C v xs
  set f := s083map x y h s c b β γ S C v xs with hfdef
  -- the characterisations
  have fy : ∀ u, f u = y ↔ u = v := fun u => by
    rcases key u with ⟨e1, e2⟩ | ⟨e1, -, e2⟩ | ⟨e1, -, -, e2⟩ | ⟨e1, -, i, -, -, -, e2⟩ |
      ⟨e1, -, -, -, e2⟩ | ⟨e1, -, -, -, e2⟩ <;> rw [e2]
    · exact ⟨fun _ => e1, fun _ => rfl⟩
    · exact ⟨fun e => absurd e.symm hys, fun e => absurd e e1⟩
    · exact ⟨fun e => absurd e.symm hyc, fun e => absurd e e1⟩
    · exact ⟨fun e => absurd e (H.b_ne i).2.1, fun e => absurd e e1⟩
    · exact ⟨fun e => absurd e hxy, fun e => absurd e e1⟩
    · exact ⟨fun e => absurd e.symm hyh, fun e => absurd e e1⟩
  have fs : ∀ u, f u = s ↔ u ∈ S := fun u => by
    rcases key u with ⟨e1, e2⟩ | ⟨-, e1, e2⟩ | ⟨-, e1, -, e2⟩ | ⟨-, e1, i, -, -, -, e2⟩ |
      ⟨-, e1, -, -, e2⟩ | ⟨-, e1, -, -, e2⟩ <;> rw [e2]
    · subst e1; exact ⟨fun e => absurd e hys, fun e => absurd e hvS⟩
    · exact ⟨fun _ => e1, fun _ => rfl⟩
    · exact ⟨fun e => absurd e.symm hsc, fun e => absurd e e1⟩
    · exact ⟨fun e => absurd e (H.b_ne i).2.2.2.1,
        fun e => absurd (Finset.mem_union_left _ e) e1⟩
    · exact ⟨fun e => absurd e hxs, fun e => absurd (Finset.mem_union_left _ e) e1⟩
    · exact ⟨fun e => absurd e hhs, fun e => absurd (Finset.mem_union_left _ e) e1⟩
  have fc : ∀ u, f u = c ↔ u ∈ C := fun u => by
    rcases key u with ⟨e1, e2⟩ | ⟨-, e1, e2⟩ | ⟨-, -, e1, e2⟩ | ⟨-, e1, i, -, -, -, e2⟩ |
      ⟨-, e1, -, -, e2⟩ | ⟨-, e1, -, -, e2⟩ <;> rw [e2]
    · subst e1; exact ⟨fun e => absurd e hyc, fun e => absurd e hvC⟩
    · exact ⟨fun e => absurd e hsc, fun e => absurd e1 (fun h' =>
        Finset.disjoint_left.1 d01 h' e)⟩
    · exact ⟨fun _ => e1, fun _ => rfl⟩
    · exact ⟨fun e => absurd e (H.b_ne i).2.2.2.2,
        fun e => absurd (Finset.mem_union_right _ e) e1⟩
    · exact ⟨fun e => absurd e hxc, fun e => absurd (Finset.mem_union_right _ e) e1⟩
    · exact ⟨fun e => absurd e hhc, fun e => absurd (Finset.mem_union_right _ e) e1⟩
  have fb : ∀ u i, f u = b i ↔ u ≠ v ∧ u ∉ S ∪ C ∧ s083g r u = some i ∧ xs (u, v) = β i ∧
      xs (v, u) = γ i := fun u i => by
    rcases key u with ⟨e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, -, e1, e2⟩ | ⟨e0, e1, j, g1, g2, g3, e2⟩ |
      ⟨e0, e1, e3, -, e2⟩ | ⟨e0, e1, e3, -, e2⟩ <;> rw [e2]
    · exact ⟨fun e => absurd e.symm (H.b_ne i).2.1, fun e => absurd e1 e.1⟩
    · exact ⟨fun e => absurd e.symm (H.b_ne i).2.2.2.1,
        fun e => absurd (Finset.mem_union_left _ e1) e.2.1⟩
    · exact ⟨fun e => absurd e.symm (H.b_ne i).2.2.2.2,
        fun e => absurd (Finset.mem_union_right _ e1) e.2.1⟩
    · constructor
      · intro e; have := H.b_inj e; subst this; exact ⟨e0, e1, g1, g2, g3⟩
      · rintro ⟨-, -, g1', -, -⟩; rw [g1] at g1'; cases g1'; rfl
    · exact ⟨fun e => absurd e.symm (H.b_ne i).1, fun e => absurd ⟨i, e.2.2.1, e.2.2.2⟩ e3⟩
    · exact ⟨fun e => absurd e.symm (H.b_ne i).2.2.1, fun e => absurd ⟨i, e.2.2.1, e.2.2.2⟩ e3⟩
  have fx : ∀ u, f u = x ↔ u ≠ v ∧ u ∉ S ∪ C ∧ ¬ s083In β γ v xs u ∧ xs (u, v) = true :=
      fun u => by
    rcases key u with ⟨e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, -, e1, e2⟩ | ⟨e0, e1, j, g1, g2, g3, e2⟩ |
      ⟨e0, e1, e3, e4, e2⟩ | ⟨e0, e1, e3, e4, e2⟩ <;> rw [e2]
    · exact ⟨fun e => absurd e.symm hxy, fun e => absurd e1 e.1⟩
    · exact ⟨fun e => absurd e.symm hxs, fun e => absurd (Finset.mem_union_left _ e1) e.2.1⟩
    · exact ⟨fun e => absurd e.symm hxc, fun e => absurd (Finset.mem_union_right _ e1) e.2.1⟩
    · exact ⟨fun e => absurd e (H.b_ne j).1, fun e => absurd ⟨j, g1, g2, g3⟩ e.2.2.1⟩
    · exact ⟨fun _ => ⟨e0, e1, e3, e4⟩, fun _ => rfl⟩
    · exact ⟨fun e => absurd e.symm hxh, fun e => by rw [e4] at e; exact absurd e.2.2.2 (by simp)⟩
  have fh : ∀ u, f u = h ↔ u ≠ v ∧ u ∉ S ∪ C ∧ ¬ s083In β γ v xs u ∧ xs (u, v) = false :=
      fun u => by
    rcases key u with ⟨e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, -, e1, e2⟩ | ⟨e0, e1, j, g1, g2, g3, e2⟩ |
      ⟨e0, e1, e3, e4, e2⟩ | ⟨e0, e1, e3, e4, e2⟩ <;> rw [e2]
    · exact ⟨fun e => absurd e hyh, fun e => absurd e1 e.1⟩
    · exact ⟨fun e => absurd e.symm hhs, fun e => absurd (Finset.mem_union_left _ e1) e.2.1⟩
    · exact ⟨fun e => absurd e.symm hhc, fun e => absurd (Finset.mem_union_right _ e1) e.2.1⟩
    · exact ⟨fun e => absurd e (H.b_ne j).2.2.1, fun e => absurd ⟨j, g1, g2, g3⟩ e.2.2.1⟩
    · exact ⟨fun e => absurd e hxh, fun e => by rw [e4] at e; exact absurd e.2.2.2 (by simp)⟩
    · exact ⟨fun _ => ⟨e0, e1, e3, e4⟩, fun _ => rfl⟩
  -- the prescribed arrows
  have hpatS : ∀ u ∈ S ∪ C, ∀ w ∈ S, xs (u, w) = false := by
    intro u hu w hw
    have hA : (u, w) ∈ s064A ω := by
      simp only [s064A, mem_union, mem_product]; exact Or.inl ⟨mem_union.1 hu, Or.inl hw⟩
    rw [hG.1 _ hA]; simp [s064val, S, hw]
  have hpatv : ∀ u ∈ S ∪ C, xs (u, v) = if u ∈ S then b₁ else b₂ := by
    intro u hu
    have hA : (u, v) ∈ s064A ω := by
      simp only [s064A, mem_union, mem_product]; exact Or.inl ⟨mem_union.1 hu, Or.inr hvV⟩
    rw [hG.1 _ hA]
    by_cases huS : u ∈ S
    · simp [s064val, S, hvS, huS]
    · have huC : u ∈ C := (mem_union.1 hu).resolve_left huS
      simp [s064val, S, C, hvS, huS, huC]
  have hloop : xs (v, v) = ℓ := by
    have hA : (v, v) ∈ s064A ω := by
      simp only [s064A, mem_union, mem_product]; exact Or.inr ⟨hvV, hvV⟩
    rw [hG.1 _ hA]; simp [s064val, S, C, hvS, hvC]
  -- points of `W₀` are in no cell
  have hW0 : ∀ z : Fin n, z.val % (r + 1) = 0 → ¬ s083In β γ v xs z := by
    rintro z hz ⟨i, hi, -⟩
    rw [s083_g_some] at hi; omega
  -- successors in the clusters
  have hsuccxh : ∀ w (β' : Bool), ∃ z, z ≠ v ∧ z ∉ S ∪ C ∧ ¬ s083In β γ v xs z ∧
      xs (z, v) = β' ∧ xs (w, z) = true := by
    intro w β'
    by_cases hw : w = v
    · subst hw
      obtain ⟨z, hz, hzT⟩ := s064_exists_out ((hE w w 0 (by omega) β' true).2) hTc
      simp only [mem_filter, mem_univ, true_and] at hz
      exact ⟨z, hz.1, hzT, hW0 z hz.2.1, hz.2.2.2, hz.2.2.1⟩
    · obtain ⟨z, hz, hzT⟩ := s064_exists_out ((hE v w 0 (by omega) β' true).1 hw) hTc
      simp only [mem_filter, mem_univ, true_and] at hz
      exact ⟨z, hz.1, hzT, hW0 z hz.2.2.1, hz.2.2.2.2.1, hz.2.2.2.1⟩
  have hsuccx : ∀ w, ∃ z, f z = x ∧ xs (w, z) = true := fun w => by
    obtain ⟨z, h1', h2', h3, h4, h5⟩ := hsuccxh w true
    exact ⟨z, (fx z).2 ⟨h1', h2', h3, h4⟩, h5⟩
  have hsucch : ∀ w, ∃ z, f z = h ∧ xs (w, z) = true := fun w => by
    obtain ⟨z, h1', h2', h3, h4, h5⟩ := hsuccxh w false
    exact ⟨z, (fh z).2 ⟨h1', h2', h3, h4⟩, h5⟩
  have hsuccb : ∀ (i : Fin r) w, (w = v → γ i = true) → ∃ z, f z = b i ∧ xs (w, z) = true := by
    intro i w hwγ
    have hi : i.val + 1 < r + 1 := by omega
    by_cases hw : w = v
    · subst hw
      have hg := hwγ rfl
      obtain ⟨z, hz, hzT⟩ := s064_exists_out ((hE w w (i.val + 1) hi (β i) true).2) hTc
      simp only [mem_filter, mem_univ, true_and] at hz
      refine ⟨z, (fb z i).2 ⟨hz.1, hzT, s083_g_some.2 hz.2.1, hz.2.2.2, ?_⟩, hz.2.2.1⟩
      rw [hz.2.2.1, hg]
    · obtain ⟨z, hz, hzT⟩ := s064_exists_out ((hE v w (i.val + 1) hi (β i) (γ i)).1 hw) hTc
      simp only [mem_filter, mem_univ, true_and] at hz
      exact ⟨z, (fb z i).2 ⟨hz.1, hzT, s083_g_some.2 hz.2.2.1, hz.2.2.2.2.1, hz.2.2.2.2.2⟩,
        hz.2.2.2.1⟩
  obtain ⟨w₀, hw₀⟩ := card_pos.1 (by rw [h0]; omega : 0 < S.card)
  have hw₀v : w₀ ≠ v := fun e => hvS (e ▸ hw₀)
  refine s059_mapsOnto RF xs f (fun t => univ.filter fun u => f u = t)
    (fun u t => by simp) ?_ ?_ ?_
  · -- nonempty clusters
    intro t
    rcases H.points t with ht | ht | ht | ht | ht | ⟨i, ht⟩ <;> rw [ht]
    · obtain ⟨z, hz, -⟩ := hsuccx v
      exact ⟨z, by simp [hz]⟩
    · exact ⟨v, by simp [(fy v).2 rfl]⟩
    · obtain ⟨z, hz, -⟩ := hsucch v
      exact ⟨z, by simp [hz]⟩
    · exact ⟨w₀, by simp [(fs w₀).2 hw₀]⟩
    · obtain ⟨u, hu⟩ := card_pos.1 (by rw [h1]; omega : 0 < C.card)
      exact ⟨u, by simp [(fc u).2 hu]⟩
    · obtain ⟨z, hz, -⟩ := hsuccb i w₀ (fun e => absurd e hw₀v)
      exact ⟨z, by simp [hz]⟩
  · -- no arrows where the frame has none
    intro a d had u hu w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hw
    subst hu hw
    rcases s083_noArrow H had with ⟨e1, e2⟩ | ⟨e1, e2⟩ | e1 | e2
    · exact hpatS u (Finset.mem_union_right _ ((fc u).1 e1)) w ((fs w).1 e2)
    · exact hpatS u (Finset.mem_union_left _ ((fs u).1 e1)) w ((fs w).1 e2)
    · -- `f u = y`: `u = v`
      have hu := (fy u).1 e1
      subst hu
      rcases key w with ⟨g1, g2⟩ | ⟨-, -, g2⟩ | ⟨-, -, -, g2⟩ | ⟨-, -, i, -, -, g3, g2⟩ |
        ⟨-, -, -, -, g2⟩ | ⟨-, -, -, -, g2⟩
      · subst g1; rw [hloop]
        cases hl : ℓ
        · rfl
        · exact absurd (hℓ.2 hl) (by simp only [e1, g2] at had; exact had)
      · exact absurd H.ya.1 (by simp only [e1, g2] at had; exact had)
      · exact absurd H.ya.2 (by simp only [e1, g2] at had; exact had)
      · rw [g3]
        cases hg : γ i
        · rfl
        · exact absurd ((hγ i).2 hg) (by simp only [e1, g2] at had; exact had)
      · exact absurd ((H.central.2 y).2) (by simp only [e1, g2] at had; exact had)
      · exact absurd (H.host.2.2.2.2.2 y H.distinct.2.2.2.2.2.2.1.symm)
          (by simp only [e1, g2] at had; exact had)
    · -- `f w = y`: `w = v`
      have hw := (fy w).1 e2
      subst hw
      rcases key u with ⟨g1, g2⟩ | ⟨-, g1, g2⟩ | ⟨-, g0, g1, g2⟩ | ⟨-, -, i, -, g3, -, g2⟩ |
        ⟨-, -, -, -, g2⟩ | ⟨-, -, -, g3, g2⟩
      · subst g1; rw [hloop]
        cases hl : ℓ
        · rfl
        · exact absurd (hℓ.2 hl) (by simp only [e2, g2] at had; exact had)
      · rw [hpatv u (Finset.mem_union_left _ g1)]
        simp only [g1, ↓reduceIte]
        cases hb : b₁
        · rfl
        · exact absurd (hb₁.2 hb) (by simp only [e2, g2] at had; exact had)
      · rw [hpatv u (Finset.mem_union_right _ g1)]
        simp only [g0, ↓reduceIte]
        cases hb : b₂
        · rfl
        · exact absurd (hb₂.2 hb) (by simp only [e2, g2] at had; exact had)
      · rw [g3]
        cases hg : β i
        · rfl
        · exact absurd ((hβ i).2 hg) (by simp only [e2, g2] at had; exact had)
      · exact absurd ((H.central.2 y).1) (by simp only [e2, g2] at had; exact had)
      · exact g3
  · -- arrows where the frame has them
    intro a t hat u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    subst hu
    rcases H.points t with ht | ht | ht | ht | ht | ⟨i, ht⟩ <;> rw [ht] at hat ⊢
    · exact hsuccx u
    · -- `t = y`
      refine ⟨v, (fy v).2 rfl, ?_⟩
      rcases key u with ⟨g1, g2⟩ | ⟨-, g1, g2⟩ | ⟨-, g0, g1, g2⟩ | ⟨-, -, i, -, g3, -, g2⟩ |
        ⟨-, -, -, g3, -⟩ | ⟨-, -, -, -, g2⟩
      · rw [g2] at hat; rw [g1, hloop]; exact hℓ.1 hat
      · rw [g2] at hat; rw [hpatv u (Finset.mem_union_left _ g1)]; simp [g1, hb₁.1 hat]
      · rw [g2] at hat; rw [hpatv u (Finset.mem_union_right _ g1)]; simp [g0, hb₂.1 hat]
      · rw [g2] at hat; rw [g3]; exact (hβ i).1 hat
      · exact g3
      · rw [g2] at hat; exact absurd hat H.host.2.2.2.1
    · exact hsucch u
    · -- `t = s`: only points outside `S ∪ C` see `s`
      have huT : u ∉ S ∪ C := by
        intro huT
        rcases mem_union.1 huT with hS | hC
        · rw [(fs u).2 hS] at hat
          exact ((H.compl s s hys.symm hys.symm).2 (Or.inr ⟨rfl, rfl⟩)) hat
        · rw [(fc u).2 hC] at hat
          exact ((H.compl c s hyc.symm hys.symm).2 (Or.inl ⟨rfl, rfl⟩)) hat
      obtain ⟨w, hw, hx⟩ := hG.2.1 u huT
      exact ⟨w, (fs w).2 hw, hx⟩
    · obtain ⟨w, hw, hx⟩ := hG.2.2 u
      exact ⟨w, (fc w).2 hw, hx⟩
    · -- `t = bᵢ`
      refine hsuccb i u fun e => ?_
      rw [e, (fy v).2 rfl] at hat
      exact (hγ i).1 hat

end Partition

end Modal.Random
