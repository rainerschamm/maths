import Maths.Random.S081Tail

/-!
# S162 (Lemma 162): no set of points is missed by many more points than expected

Statement file `162-sizes-of-missed-sets.md`; monograph chapter 7.

For a set `X` of points, `Z(X)` (`s162Z`) is the set of points that send no arrow into `X`, and
`Z^←(X)` (`s162Zl`) the set of points that receive no arrow from `X`. `q = 1 - p`,
`L = log_{1/q} n` (`coverL p n`).

## Verified (no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`)

* `s162_tail_upper`: the upper tail of a pool of independent units,
  `Pr(|B| ≥ m) ≤ z^{-m} (1 - q + q z)^{|O|}` for `z ≥ 1`.
* `s162_pr_one_le`: for a fixed set `X` of `j` points, `Pr(|Z(X)| > 2nq^j + L³) ≤ e^{-L³}`, and
  the same for `Z^←(X)` (the book uses Bernstein's bound; here the exponential moment with
  `z = e`, which gives `e^{-L³ - (3-e)nq^j}`).
* `S162` (**Lemma 162**): for `0 < p < 1`, with probability tending to `1`, for every non-empty
  set `X`, with `j = min(|X|, ⌈L⌉)`, `|Z(X)| ≤ 2nq^j + L³` and `|Z^←(X)| ≤ 2nq^j + L³`.
  `s162_pr_not_Ev_le`: the failure probability is at most `2(⌈L⌉+1) n^{⌈L⌉} e^{-L³}`.

The statement is the book's, with `⌈L⌉` as the cut-off (the book: `j = min(|X|, ⌈L⌉)`).
-/

namespace Modal.Random

open Finset Filter Topology Real

variable {n : ℕ} {p : ℝ}

section Tail

open Classical in
/-- **The upper tail of a pool**, every `p`: `Pr(|B| ≥ m) ≤ z^{-m} (1 - q + q z)^{|O|}` for
`z ≥ 1`. -/
theorem s162_tail_upper (hp : 0 ≤ p) (hp1 : p ≤ 1) {O : Finset (Fin n)}
    {E : Fin n → (Fin n × Fin n → Bool) → Prop} {K : Fin n → Set (Fin n × Fin n)}
    (hE : ∀ a ∈ O, DependsOn (E a) (K a))
    (hK : ∀ a ∈ O, ∀ a' ∈ O, a ≠ a' → Disjoint (K a) (K a')) {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (hq : ∀ a ∈ O, pr p (E a) = q) {z : ℝ} (hz1 : 1 ≤ z) (m : ℕ) :
    pr p (fun x => m ≤ (s147pool O E x).card) ≤
      (z ^ m)⁻¹ * (1 - q + q * z) ^ O.card := by
  have hz0 : 0 < z := by linarith
  have hsub : ∀ x, m ≤ (s147pool O E x).card → ∃ B' ∈ O.powerset,
      (∀ a ∈ O, (E a x ↔ a ∈ B')) ∧ m ≤ B'.card := fun x h =>
    ⟨s147pool O E x, mem_powerset.2 (filter_subset _ _), fun a ha => by
      simp [s147pool, ha], h⟩
  refine (pr_mono hp hp1 hsub).trans ((pr_exists_le hp hp1 _ _).trans ?_)
  have hterm : ∀ B' ∈ O.powerset, pr p (fun x => (∀ a ∈ O, (E a x ↔ a ∈ B')) ∧
      m ≤ B'.card) ≤ (z ^ m)⁻¹ * ∏ a ∈ O, (if a ∈ B' then q * z else 1 - q) := by
    intro B' hB'
    have hB'O := mem_powerset.1 hB'
    have hzm : 0 < z ^ m := pow_pos hz0 m
    have hprod : ∏ a ∈ O, (if a ∈ B' then q * z else 1 - q) =
        z ^ B'.card * ∏ a ∈ O, (if a ∈ B' then q else 1 - q) := by
      rw [s147_prod_split O B' hB'O, s147_prod_split O B' hB'O, prod_mul_distrib]
      simp only [prod_const]
      ring
    by_cases hc : m ≤ B'.card
    · simp only [hc, and_true]
      rw [s081_pr_eqset hE hK (fun a ha => hq a ha), hprod]
      have hnn : 0 ≤ ∏ a ∈ O, (if a ∈ B' then q else 1 - q) :=
        prod_nonneg fun a _ => by split_ifs <;> linarith
      have hzz : z ^ m ≤ z ^ B'.card := pow_le_pow_right₀ hz1 hc
      rw [← mul_assoc]
      refine le_mul_of_one_le_left hnn ?_
      rw [inv_mul_eq_div, le_div_iff₀ hzm, one_mul]
      exact hzz
    · have : pr p (fun x => (∀ a ∈ O, (E a x ↔ a ∈ B')) ∧ m ≤ B'.card) = 0 :=
        (pr_congr fun x => iff_false_intro fun h => hc h.2).trans pr_false
      rw [this]
      have : 0 ≤ ∏ a ∈ O, (if a ∈ B' then q * z else 1 - q) :=
        prod_nonneg fun a _ => by split_ifs <;> nlinarith
      positivity
  refine (sum_le_sum hterm).trans (le_of_eq ?_)
  rw [← mul_sum, s147_sum_prod]
  congr 1
  rw [prod_const]
  ring_nf

end Tail

/-! ## The sets `Z(X)` and `Z^←(X)` -/

/-- `Z(X)`: the points that send no arrow into `X`. -/
def s162Z (x : Fin n × Fin n → Bool) (X : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun u => ∀ v ∈ X, x (u, v) = false

/-- `Z^←(X)`: the points that receive no arrow from `X`. -/
def s162Zl (x : Fin n × Fin n → Bool) (X : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun u => ∀ v ∈ X, x (v, u) = false

/-- The bound `2nq^j + L³`. -/
noncomputable def s162B (p : ℝ) (n j : ℕ) : ℝ := 2 * n * (1 - p) ^ j + coverL p n ^ 3

lemma s162_coverL_nonneg (hp : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) : 0 ≤ coverL p n := by
  unfold coverL Real.logb
  refine div_nonneg (Real.log_natCast_nonneg n) ?_
  rcases eq_or_lt_of_le hp1 with h | h
  · simp [h]
  · exact Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)

lemma s162B_nonneg (hp : 0 ≤ p) (hp1 : p ≤ 1) (n j : ℕ) : 0 ≤ s162B p n j := by
  unfold s162B
  have := s162_coverL_nonneg hp hp1 n
  have : 0 ≤ (1 - p) ^ j := pow_nonneg (by linarith) _
  positivity

/-- **The event of Lemma 162.** -/
def s162Ev (p : ℝ) (n : ℕ) (x : Fin n × Fin n → Bool) : Prop :=
  ∀ X : Finset (Fin n), X.Nonempty →
    ((s162Z x X).card : ℝ) ≤ s162B p n (min X.card ⌈coverL p n⌉₊) ∧
    ((s162Zl x X).card : ℝ) ≤ s162B p n (min X.card ⌈coverL p n⌉₊)

lemma s162_Z_anti (x : Fin n × Fin n → Bool) {X X' : Finset (Fin n)} (h : X' ⊆ X) :
    s162Z x X ⊆ s162Z x X' := fun u hu => by
  simp only [s162Z, mem_filter, mem_univ, true_and] at hu ⊢
  exact fun v hv => hu v (h hv)

lemma s162_Zl_anti (x : Fin n × Fin n → Bool) {X X' : Finset (Fin n)} (h : X' ⊆ X) :
    s162Zl x X ⊆ s162Zl x X' := fun u hu => by
  simp only [s162Zl, mem_filter, mem_univ, true_and] at hu ⊢
  exact fun v hv => hu v (h hv)

/-- The tail bound with `z = e`: `e^{-m} (1 - π + π e)^N ≤ exp(-m + (e - 1) π N)`. -/
lemma s162_e_bound {π₀ T : ℝ} (hπ : 0 ≤ π₀) (N m : ℕ) (hm : T < m) :
    (exp 1 ^ m)⁻¹ * (1 - π₀ + π₀ * exp 1) ^ N ≤ exp (-T + (exp 1 - 1) * π₀ * N) := by
  have h1 : (1 - π₀ + π₀ * exp 1) ≤ exp ((exp 1 - 1) * π₀) := by
    have := Real.add_one_le_exp ((exp 1 - 1) * π₀)
    linarith
  have h0 : 0 ≤ 1 - π₀ + π₀ * exp 1 := by
    have : 1 ≤ exp 1 := Real.one_le_exp (by norm_num)
    nlinarith
  calc (exp 1 ^ m)⁻¹ * (1 - π₀ + π₀ * exp 1) ^ N
      ≤ (exp 1 ^ m)⁻¹ * exp ((exp 1 - 1) * π₀) ^ N :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h1 N) (by positivity)
    _ = exp (-(m : ℝ) + (exp 1 - 1) * π₀ * N) := by
        rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_neg, ← Real.exp_add]
        congr 1; ring
    _ ≤ exp (-T + (exp 1 - 1) * π₀ * N) := Real.exp_le_exp.2 (by linarith)

lemma s162_exp_sub (μ L : ℝ) (hμ : 0 ≤ μ) :
    -(2 * μ + L ^ 3) + (exp 1 - 1) * μ ≤ -(L ^ 3) := by
  have := Real.exp_one_lt_d9
  nlinarith

/-- **One set**: `Pr(|Z(X)| > 2nq^j + L³) ≤ e^{-L³}` and the same for `Z^←(X)`, `j = |X|`. -/
theorem s162_pr_one_le (hp : 0 ≤ p) (hp1 : p ≤ 1) (X : Finset (Fin n)) :
    pr p (fun x => s162B p n X.card < (s162Z x X).card) ≤ exp (-(coverL p n ^ 3)) ∧
    pr p (fun x => s162B p n X.card < (s162Zl x X).card) ≤ exp (-(coverL p n ^ 3)) := by
  classical
  set T := s162B p n X.card with hT
  set m : ℕ := ⌊T⌋₊ + 1 with hm
  have hTm : T < m := by rw [hm]; push_cast; exact Nat.lt_floor_add_one T
  have hq0 : 0 ≤ (1 - p) ^ X.card := pow_nonneg (by linarith) _
  have hq1 : (1 - p) ^ X.card ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hμ : 0 ≤ (n : ℝ) * (1 - p) ^ X.card := by positivity
  have hfin : (exp 1 ^ m)⁻¹ * (1 - (1 - p) ^ X.card + (1 - p) ^ X.card * exp 1) ^
      (univ : Finset (Fin n)).card ≤ exp (-(coverL p n ^ 3)) := by
    refine (s162_e_bound hq0 _ m hTm).trans (Real.exp_le_exp.2 ?_)
    rw [card_univ, Fintype.card_fin, hT, s162B]
    have := s162_exp_sub ((n : ℝ) * (1 - p) ^ X.card) (coverL p n) hμ
    nlinarith
  have hlt : ∀ (C : Finset (Fin n)), T < C.card → m ≤ C.card := by
    intro C hC
    rw [hm]
    have : ⌊T⌋₊ < C.card := (Nat.floor_lt (s162B_nonneg hp hp1 n X.card)).2 hC
    omega
  constructor
  · -- `Z(X)`: the units are all points, the event of `u` is `x(u, v) = false` for `v ∈ X`
    have hdep : ∀ u ∈ (univ : Finset (Fin n)), DependsOn (fun x => ∀ v ∈ X, x (u, v) = false)
        ↑(({u} : Finset (Fin n)) ×ˢ X) := fun u _ x y hxy => by
      refine forall₂_congr fun v hv => ?_
      rw [hxy (u, v) (by simp [hv])]
    have hdisj : ∀ u ∈ (univ : Finset (Fin n)), ∀ u' ∈ (univ : Finset (Fin n)), u ≠ u' →
        Disjoint (↑(({u} : Finset (Fin n)) ×ˢ X) : Set (Fin n × Fin n))
          ↑(({u'} : Finset (Fin n)) ×ˢ X) := fun u _ u' _ huu => by
      rw [Finset.disjoint_coe, Finset.disjoint_left]
      intro e he he'
      simp only [mem_product, mem_singleton] at he he'
      exact huu (he.1.symm.trans he'.1)
    have hpr : ∀ u ∈ (univ : Finset (Fin n)), pr p (fun x => ∀ v ∈ X, x (u, v) = false) =
        (1 - p) ^ X.card := fun u _ => by
      have h := pr_allFalse (p := p) (({u} : Finset (Fin n)) ×ˢ X)
      rw [card_product, card_singleton, one_mul] at h
      rw [← h]
      refine pr_congr fun x => ⟨fun hx e he => ?_, fun hx v hv => hx (u, v) (by simp [hv])⟩
      simp only [mem_product, mem_singleton] at he
      obtain ⟨a, b⟩ := e
      simp only at he
      rw [he.1]; exact hx b he.2
    have ht := s162_tail_upper hp hp1 hdep hdisj hq0 hq1 hpr (z := exp 1)
      (Real.one_le_exp (by norm_num)) m
    refine (pr_mono hp hp1 fun x hx => ?_).trans (ht.trans hfin)
    have : s147pool univ (fun u x => ∀ v ∈ X, x (u, v) = false) x = s162Z x X := by
      ext u; simp [s147pool, s162Z]
    rw [this]; exact hlt _ hx
  · have hdep : ∀ u ∈ (univ : Finset (Fin n)), DependsOn (fun x => ∀ v ∈ X, x (v, u) = false)
        ↑(X ×ˢ ({u} : Finset (Fin n))) := fun u _ x y hxy => by
      refine forall₂_congr fun v hv => ?_
      rw [hxy (v, u) (by simp [hv])]
    have hdisj : ∀ u ∈ (univ : Finset (Fin n)), ∀ u' ∈ (univ : Finset (Fin n)), u ≠ u' →
        Disjoint (↑(X ×ˢ ({u} : Finset (Fin n))) : Set (Fin n × Fin n))
          ↑(X ×ˢ ({u'} : Finset (Fin n))) := fun u _ u' _ huu => by
      rw [Finset.disjoint_coe, Finset.disjoint_left]
      intro e he he'
      simp only [mem_product, mem_singleton] at he he'
      exact huu (he.2.symm.trans he'.2)
    have hpr : ∀ u ∈ (univ : Finset (Fin n)), pr p (fun x => ∀ v ∈ X, x (v, u) = false) =
        (1 - p) ^ X.card := fun u _ => by
      have h := pr_allFalse (p := p) (X ×ˢ ({u} : Finset (Fin n)))
      rw [card_product, card_singleton, mul_one] at h
      rw [← h]
      refine pr_congr fun x => ⟨fun hx e he => ?_, fun hx v hv => hx (v, u) (by simp [hv])⟩
      simp only [mem_product, mem_singleton] at he
      obtain ⟨a, b⟩ := e
      simp only at he
      rw [he.2]; exact hx a he.1
    have ht := s162_tail_upper hp hp1 hdep hdisj hq0 hq1 hpr (z := exp 1)
      (Real.one_le_exp (by norm_num)) m
    refine (pr_mono hp hp1 fun x hx => ?_).trans (ht.trans hfin)
    have : s147pool univ (fun u x => ∀ v ∈ X, x (v, u) = false) x = s162Zl x X := by
      ext u; simp [s147pool, s162Zl]
    rw [this]; exact hlt _ hx

/-- **The failure probability of Lemma 162**: with `c = ⌈L⌉`, at most
`2 (c + 1) n^c e^{-L³}`. -/
theorem s162_pr_not_Ev_le (hp : 0 ≤ p) (hp1 : p ≤ 1) (hn : 1 ≤ n) :
    pr p (fun x => ¬ s162Ev p n x) ≤
      2 * ((⌈coverL p n⌉₊ + 1) * ((n : ℝ) ^ ⌈coverL p n⌉₊ * exp (-(coverL p n ^ 3)))) := by
  classical
  set c := ⌈coverL p n⌉₊ with hc
  set ε := exp (-(coverL p n ^ 3)) with hε
  -- reduce to sets of at most `c` points
  have hsub : ∀ x, ¬ s162Ev p n x → (∃ j ∈ range (c + 1), ∃ X ∈ powersetCard j
      (univ : Finset (Fin n)), s162B p n X.card < (s162Z x X).card) ∨
      (∃ j ∈ range (c + 1), ∃ X ∈ powersetCard j (univ : Finset (Fin n)),
        s162B p n X.card < (s162Zl x X).card) := by
    intro x hx
    simp only [s162Ev, not_forall, not_and_or, not_le] at hx
    obtain ⟨X, -, hX⟩ := hx
    obtain ⟨X', hX'X, hX'c⟩ := exists_subset_card_eq (s := X) (n := min X.card c) (min_le_left _ _)
    have hj : X'.card ∈ range (c + 1) := mem_range.2 (by rw [hX'c]; omega)
    have hmem : X' ∈ powersetCard X'.card (univ : Finset (Fin n)) :=
      mem_powersetCard.2 ⟨subset_univ _, rfl⟩
    rcases hX with h | h
    · left
      refine ⟨_, hj, X', hmem, ?_⟩
      rw [hX'c]
      refine lt_of_lt_of_le h ?_
      exact_mod_cast card_le_card (s162_Z_anti x hX'X)
    · right
      refine ⟨_, hj, X', hmem, ?_⟩
      rw [hX'c]
      refine lt_of_lt_of_le h ?_
      exact_mod_cast card_le_card (s162_Zl_anti x hX'X)
  have hsum : ∀ (Zf : (Fin n × Fin n → Bool) → Finset (Fin n) → Finset (Fin n)),
      (∀ X : Finset (Fin n), pr p (fun x => s162B p n X.card < (Zf x X).card) ≤ ε) →
      pr p (fun x => ∃ j ∈ range (c + 1), ∃ X ∈ powersetCard j (univ : Finset (Fin n)),
        s162B p n X.card < (Zf x X).card) ≤ (c + 1) * ((n : ℝ) ^ c * ε) := by
    intro Zf hZ
    refine (pr_exists_le hp hp1 _ _).trans ?_
    have : ∀ j ∈ range (c + 1), pr p (fun x => ∃ X ∈ powersetCard j (univ : Finset (Fin n)),
        s162B p n X.card < (Zf x X).card) ≤ (n : ℝ) ^ c * ε := by
      intro j hj
      refine (pr_exists_le hp hp1 _ _).trans ?_
      refine (sum_le_sum fun X _ => hZ X).trans ?_
      rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have h1 : (n.choose j : ℝ) ≤ (n : ℝ) ^ j := by exact_mod_cast Nat.choose_le_pow n j
      have h2 : (n : ℝ) ^ j ≤ (n : ℝ) ^ c :=
        pow_le_pow_right₀ (by exact_mod_cast hn) (Nat.lt_succ_iff.1 (mem_range.1 hj))
      linarith
    refine (sum_le_sum this).trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  refine (pr_mono hp hp1 hsub).trans ((pr_or_le hp hp1 _ _).trans ?_)
  have h1 := hsum s162Z fun X => (s162_pr_one_le hp hp1 X).1
  have h2 := hsum s162Zl fun X => (s162_pr_one_le hp hp1 X).2
  linarith

/-- `log(2(c+1)) + c log n - L³ ≤ -L` for `c ≤ L + 1`, `log n = ℓ L` and `L ≥ ℓ + 4`. -/
lemma s162_exponent {L ℓ c : ℝ} (hℓ : 0 < ℓ) (hL : ℓ + 4 ≤ L) (hc0 : 0 ≤ c) (hc : c ≤ L + 1) :
    log (2 * (c + 1)) + c * (ℓ * L) - L ^ 3 ≤ -L := by
  have hlog : log (2 * (c + 1)) ≤ 2 * (c + 1) := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * (c + 1) by positivity); linarith
  have hL0 : 0 ≤ L := by linarith
  have h1 : c * (ℓ * L) ≤ (L + 1) * (ℓ * L) := mul_le_mul_of_nonneg_right hc (by positivity)
  have h2 : (ℓ + 4) * L ^ 2 ≤ L ^ 3 := by
    have := mul_le_mul_of_nonneg_right hL (sq_nonneg L); nlinarith
  nlinarith

/-- **Lemma 162**: for `0 < p < 1`, with probability tending to `1`, for every non-empty set `X`,
`|Z(X)| ≤ 2nq^j + L³` and `|Z^←(X)| ≤ 2nq^j + L³`, `j = min(|X|, ⌈L⌉)`. -/
theorem S162 (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (fun n => pr p (fun x : Fin n × Fin n → Bool => s162Ev p n x)) atTop (𝓝 1) := by
  have hq0 : 0 < 1 - p := by linarith
  set ℓ := log (1 / (1 - p)) with hℓ
  have hℓ0 : 0 < ℓ := Real.log_pos (by rw [lt_div_iff₀ hq0]; linarith)
  have hL := tendsto_coverL hp0 hp1
  -- the bound is at most `e^{-L}`
  have hbound : ∀ᶠ n : ℕ in atTop, pr p (fun x : Fin n × Fin n → Bool => ¬ s162Ev p n x) ≤
      exp (-(coverL p n)) := by
    filter_upwards [hL.eventually (eventually_ge_atTop (ℓ + 4)), eventually_ge_atTop 1]
      with n hLn hn
    refine (s162_pr_not_Ev_le hp0.le hp1.le hn).trans ?_
    set L := coverL p n with hLdef
    set c := ⌈L⌉₊ with hc
    have hL0 : 0 ≤ L := by linarith
    have hcL : (c : ℝ) ≤ L + 1 := (Nat.ceil_lt_add_one hL0).le
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hlogn : log n = ℓ * L := by
      rw [hLdef, coverL, Real.logb, ← hℓ, mul_div_cancel₀ _ hℓ0.ne']
    have hnc : (n : ℝ) ^ c = exp (c * (ℓ * L)) := by
      rw [← hlogn, ← Real.exp_log hn0, ← Real.exp_natCast_mul, Real.exp_log hn0]
    have h2c : (2 : ℝ) * (c + 1) = exp (log (2 * (c + 1))) :=
      (Real.exp_log (by positivity)).symm
    calc 2 * ((c + 1) * ((n : ℝ) ^ c * exp (-(L ^ 3))))
        = exp (log (2 * (c + 1)) + c * (ℓ * L) - L ^ 3) := by
          rw [hnc, sub_eq_add_neg, Real.exp_add, Real.exp_add, ← h2c]; ring
      _ ≤ exp (-L) := Real.exp_le_exp.2 (s162_exponent hℓ0 hLn (Nat.cast_nonneg c) hcL)
  have hlim : Tendsto (fun n : ℕ => exp (-(coverL p n))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hL
  have hnot : Tendsto (fun n => pr p (fun x : Fin n × Fin n → Bool => ¬ s162Ev p n x)) atTop
      (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
        (Eventually.of_forall fun n => pr_nonneg hp0.le hp1.le _) hbound
  have := (tendsto_const_nhds (x := (1 : ℝ))).sub hnot
  rw [sub_zero] at this
  refine this.congr fun n => ?_
  have := pr_add_not (p := p) (fun x : Fin n × Fin n → Bool => s162Ev p n x)
  linarith

end Modal.Random
