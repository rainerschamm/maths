import Maths.Random.Cover
import Maths.Random.Condition

/-!
# Tools for the staged proof that the frames `P_k` are present

The probabilistic steps of Theorem "paths" of the note `ml-as-not-finitely-axiomatisable.tex`
(section "Frames whose missing arrows form a path are present"), for a fixed set `a` of points
whose arrows into a set `W` decide the next candidate set `missed a W x` (the points of `W` that
receive no arrow from `a`).

* `pr_or_le`, `pr_exists_le`: union bounds for `pr`.
* `pr_comp`: the probability of an event read through an injective map of coordinates.
* `pr_card_missed_lt`: a second-moment (Chebyshev) lower tail for `|missed a W x|`, which is
  binomial with mean `μ = |W| q^{|a|}`: `Pr(|missed| < m) ≤ 2/m` when `2m ≤ μ` (the note uses a
  Chernoff bound instead).
* `pr_noCover_transfer`: the cover event for `a` and a set `T` on `Fin n × Fin n` has the
  probability of the event of Lemma `cover` on `Fin |aᶜ| × Fin |T|`.
* `stage_cover`: a stage of the note with `i < k`: with probability at least `1 - 2/L - ε` some
  `ρ`-subset of `missed a W x` is hit by every point outside `a`.
* `stage_last`: the last stage: with probability at least `1 - 2/L - 1/n` every point outside `a`
  has an arrow into `missed a W x`.
-/

namespace Modal.Random

open Finset Filter Real Topology

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ}

lemma pr_nonneg (hp : 0 ≤ p) (hp1 : p ≤ 1) (A : (ι → Bool) → Prop) : 0 ≤ pr p A := by
  classical
  unfold pr
  exact Finset.sum_nonneg fun x _ => by
    split_ifs
    · exact wt_nonneg hp hp1 x
    · exact le_refl 0

lemma pr_false : pr p (fun _ : ι → Bool => False) = 0 := by
  unfold pr; simp

lemma pr_or_le (hp : 0 ≤ p) (hp1 : p ≤ 1) (A B : (ι → Bool) → Prop) :
    pr p (fun x => A x ∨ B x) ≤ pr p A + pr p B := by
  have h := pr_and_add_or (p := p) A B
  have h0 := pr_nonneg hp hp1 (fun x => A x ∧ B x)
  linarith

/-- The union bound. -/
lemma pr_exists_le (hp : 0 ≤ p) (hp1 : p ≤ 1) {κ : Type*} (s : Finset κ)
    (A : κ → (ι → Bool) → Prop) :
    pr p (fun x => ∃ j ∈ s, A j x) ≤ ∑ j ∈ s, pr p (A j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pr_false]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    calc pr p (fun x => ∃ j' ∈ insert j s, A j' x)
        ≤ pr p (fun x => A j x ∨ ∃ j' ∈ s, A j' x) :=
          pr_mono hp hp1 fun x h => by
            obtain ⟨j', hj', hA⟩ := h
            rcases Finset.mem_insert.1 hj' with rfl | hj'
            · exact Or.inl hA
            · exact Or.inr ⟨j', hj', hA⟩
      _ ≤ pr p (A j) + pr p (fun x => ∃ j' ∈ s, A j' x) := pr_or_le hp hp1 _ _
      _ ≤ _ := by linarith

/-- An event read through an injective map of coordinates has its own probability. -/
lemma pr_comp {κ : Type*} [Fintype κ] [DecidableEq κ] {e : κ → ι} (he : Function.Injective e)
    (B : (κ → Bool) → Prop) : pr p (fun x : ι → Bool => B (fun j => x (e j))) = pr p B := by
  classical
  let g : (ι → Bool) → (κ → Bool) := fun x j => x (e j)
  have h1 := pr_eq_sum_value (p := p) g (fun a _ => B a)
  let ext : (κ → Bool) → ι → Bool := fun a i => if h : ∃ j, e j = i then a h.choose else false
  have hext : ∀ a j, ext a (e j) = a j := by
    intro a j
    have h : ∃ j', e j' = e j := ⟨j, rfl⟩
    simp only [ext, h, ↓reduceDIte]
    rw [he h.choose_spec]
  have himg : (univ : Finset (ι → Bool)).image g = univ := by
    refine Finset.eq_univ_of_forall fun a => Finset.mem_image.2 ⟨ext a, mem_univ _, ?_⟩
    funext j; exact hext a j
  have hterm : ∀ a, pr p (fun x => g x = a ∧ B a) = if B a then wt p a else 0 := by
    intro a
    by_cases hB : B a
    · have : pr p (fun x => g x = a ∧ B a) =
          pr p (fun x => ∀ i ∈ univ.map ⟨e, he⟩, x i = ext a i) := pr_congr fun x => by
        simp only [hB, and_true, Finset.mem_map, mem_univ, true_and,
          Function.Embedding.coeFn_mk, forall_exists_index, forall_apply_eq_imp_iff, hext]
        constructor
        · intro h j; exact congrFun h j
        · intro h; funext j; exact h j
      rw [this, pr_allEq, Finset.prod_map]
      simp only [Function.Embedding.coeFn_mk, hext, wt, hB, ↓reduceIte]
    · simp only [hB, ↓reduceIte]; unfold pr; simp
  calc pr p (fun x : ι → Bool => B (fun j => x (e j))) = pr p (fun x => B (g x)) := rfl
    _ = _ := h1
    _ = ∑ a, if B a then wt p a else 0 := by
        rw [himg]; exact Finset.sum_congr rfl fun a _ => hterm a
    _ = pr p B := rfl

end General

/-! ## The points of `W` missed by `a` -/

section Missed

variable {n : ℕ} {p : ℝ}

/-- The points of `W` that receive no arrow from `a`. -/
def missed (a W : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Finset (Fin n) :=
  W.filter fun v => ∀ u ∈ a, x (u, v) = false

lemma missed_subset (a W : Finset (Fin n)) (x : Fin n × Fin n → Bool) : missed a W x ⊆ W :=
  Finset.filter_subset _ _

lemma missed_congr (a W : Finset (Fin n)) {x y : Fin n × Fin n → Bool}
    (h : ∀ u ∈ a, ∀ v ∈ W, x (u, v) = y (u, v)) : missed a W x = missed a W y := by
  unfold missed
  refine Finset.filter_congr fun v hv => ?_
  exact forall₂_congr fun u hu => by rw [h u hu v hv]

lemma pr_missed_one (a : Finset (Fin n)) (v : Fin n) :
    pr p (fun x : Fin n × Fin n → Bool => ∀ u ∈ a, x (u, v) = false) = (1 - p) ^ a.card := by
  have hinj : Function.Injective (fun u : Fin n => (u, v)) := fun u u' h => by
    simpa using congrArg Prod.fst h
  rw [← Finset.card_image_of_injective a hinj, ← pr_allFalse]
  exact pr_congr fun x => by simp

lemma pr_missed_two (a : Finset (Fin n)) {v w : Fin n} (hvw : v ≠ w) :
    pr p (fun x : Fin n × Fin n → Bool => (∀ u ∈ a, x (u, v) = false) ∧
      ∀ u ∈ a, x (u, w) = false) = ((1 - p) ^ a.card) ^ 2 := by
  have hc : (a ×ˢ ({v, w} : Finset (Fin n))).card = a.card * 2 := by
    rw [Finset.card_product, Finset.card_pair hvw]
  rw [← pow_mul, ← hc, ← pr_allFalse]
  refine pr_congr fun x => ?_
  simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, and_imp,
    Prod.forall]
  constructor
  · rintro ⟨h1, h2⟩ u t hu ht
    rcases ht with rfl | rfl
    · exact h1 u hu
    · exact h2 u hu
  · intro h
    exact ⟨fun u hu => h u v hu (Or.inl rfl), fun u hu => h u w hu (Or.inr rfl)⟩

/-- `pr` as a weighted sum of an indicator. -/
lemma pr_eq_sum_ind {ι : Type*} [Fintype ι] [DecidableEq ι] (A : (ι → Bool) → Prop)
    [DecidablePred A] : pr p A = ∑ x, wt p x * (if A x then (1 : ℝ) else 0) := by
  unfold pr
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

/-- **Lower tail of `|missed a W x|`** (Chebyshev): if `2m ≤ μ = |W| q^{|a|}` and `m > 0`, then
`Pr(|missed a W x| < m) ≤ 2/m`. -/
theorem pr_card_missed_lt (hp : 0 ≤ p) (hp1 : p ≤ 1) (a W : Finset (Fin n)) {m : ℕ}
    (hm : 0 < m) (hμ : 2 * (m : ℝ) ≤ W.card * (1 - p) ^ a.card) :
    pr p (fun x => (missed a W x).card < m) ≤ 2 / m := by
  classical
  set t : ℝ := (1 - p) ^ a.card with ht
  set μ : ℝ := W.card * t with hμdef
  have ht0 : 0 ≤ t := pow_nonneg (by linarith) _
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hμ0 : 0 < μ := by linarith
  let A : Fin n → (Fin n × Fin n → Bool) → Prop := fun v x => ∀ u ∈ a, x (u, v) = false
  let X : (Fin n × Fin n → Bool) → ℝ := fun x => ((missed a W x).card : ℝ)
  have hX : ∀ x, X x = ∑ v ∈ W, (if A v x then (1 : ℝ) else 0) := by
    intro x
    simp only [X, missed, Finset.card_filter]
    push_cast
    rfl
  have hwt : ∀ x : Fin n × Fin n → Bool, 0 ≤ wt p x := wt_nonneg hp hp1
  -- first moment
  have hS1 : ∑ x, wt p x * X x = μ := by
    simp only [hX, Finset.mul_sum]
    rw [Finset.sum_comm (s := (univ : Finset (Fin n × Fin n → Bool)))]
    have : ∀ v ∈ W, ∑ x, wt p x * (if A v x then (1 : ℝ) else 0) = t := by
      intro v _
      rw [← pr_eq_sum_ind, pr_missed_one]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
  -- second moment
  have hS2 : ∑ x, wt p x * X x ^ 2 ≤ μ ^ 2 + μ := by
    have hsq : ∀ x, X x ^ 2 = ∑ v ∈ W, ∑ w ∈ W,
        (if (A v x ∧ A w x) then (1 : ℝ) else 0) := by
      intro x
      rw [hX, sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
      by_cases h1 : A v x <;> by_cases h2 : A w x <;> simp [h1, h2]
    simp only [hsq, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ v ∈ W, ∀ w ∈ W,
        ∑ x, wt p x * (if (A v x ∧ A w x) then (1 : ℝ) else 0) ≤
          t ^ 2 + (if v = w then t else 0) := by
      intro v _ w _
      rw [← pr_eq_sum_ind]
      by_cases hvw : v = w
      · subst hvw
        simp only [↓reduceIte]
        have : pr p (fun x => A v x ∧ A v x) = t := by
          rw [ht, ← pr_missed_one (p := p) a v]; exact pr_congr fun x => and_self_iff
        rw [this]; nlinarith
      · simp only [hvw, ↓reduceIte]
        rw [pr_missed_two a hvw, ht, add_zero]
    calc ∑ v ∈ W, ∑ x, ∑ w ∈ W, wt p x * (if (A v x ∧ A w x) then (1 : ℝ) else 0)
        = ∑ v ∈ W, ∑ w ∈ W, ∑ x, wt p x * (if (A v x ∧ A w x) then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun v _ => Finset.sum_comm
      _ ≤ ∑ v ∈ W, ∑ w ∈ W, (t ^ 2 + (if v = w then t else 0)) :=
          Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun w hw => hterm v hv w hw
      _ = μ ^ 2 + μ := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
            Finset.sum_ite_eq]
          simp only [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul]
          rw [hμdef]; ring
  have hW1 : ∑ x : Fin n × Fin n → Bool, wt p x = 1 := sum_wt
  -- the variance
  have hvar : ∑ x, wt p x * (X x - μ) ^ 2 ≤ μ := by
    have e : ∑ x, wt p x * (X x - μ) ^ 2 =
        ∑ x, wt p x * X x ^ 2 - 2 * μ * ∑ x, wt p x * X x +
          μ ^ 2 * ∑ x : Fin n × Fin n → Bool, wt p x := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [e, hS1, hW1]; nlinarith
  -- Chebyshev
  have hcheb : pr p (fun x => (missed a W x).card < m) * (μ - m) ^ 2 ≤ μ := by
    refine le_trans ?_ hvar
    rw [pr_eq_sum_ind, Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs with h
    · have hXm : X x < m := by
        show ((missed a W x).card : ℝ) < m; exact_mod_cast h
      have : (μ - m) ^ 2 ≤ (X x - μ) ^ 2 := by nlinarith
      nlinarith [hwt x]
    · simp only [mul_zero, zero_mul]; exact mul_nonneg (hwt x) (sq_nonneg _)
  have hpr0 := pr_nonneg hp hp1 (fun x => (missed a W x).card < m)
  have hlow : μ * m / 2 ≤ (μ - m) ^ 2 := by nlinarith
  rw [le_div_iff₀ hm0]
  nlinarith

/-- The cover event for `a` and `T` has the probability of the event of Lemma `cover` on
`Fin |aᶜ| × Fin |T|`. -/
lemma pr_noCover_transfer (a T : Finset (Fin n)) (ρ : ℕ) :
    pr p (fun x : Fin n × Fin n → Bool => ¬ ∃ Q, Q ⊆ T ∧ Q.card = ρ ∧
      ∀ s ∉ a, ∃ v ∈ Q, x (s, v) = true) =
    pr p (fun y : Fin (aᶜ).card × Fin T.card → Bool =>
      ¬ ∃ Q : Finset (Fin T.card), Q.card = ρ ∧ ∀ s, ∃ d ∈ Q, y (s, d) = true) := by
  classical
  let es : Fin (aᶜ).card → Fin n := fun s => ((aᶜ).equivFin.symm s).1
  let et : Fin T.card → Fin n := fun j => (T.equivFin.symm j).1
  have hes : Function.Injective es := fun s s' h =>
    (aᶜ).equivFin.symm.injective (Subtype.ext h)
  have het : Function.Injective et := fun j j' h => T.equivFin.symm.injective (Subtype.ext h)
  have hesm : ∀ s, es s ∉ a := fun s => Finset.mem_compl.1 ((aᶜ).equivFin.symm s).2
  have hetm : ∀ j, et j ∈ T := fun j => (T.equivFin.symm j).2
  have hes_surj : ∀ u ∉ a, ∃ s, es s = u := fun u hu =>
    ⟨(aᶜ).equivFin ⟨u, Finset.mem_compl.2 hu⟩, by simp [es]⟩
  have het_surj : ∀ v ∈ T, ∃ j, et j = v := fun v hv => ⟨T.equivFin ⟨v, hv⟩, by simp [et]⟩
  let e : Fin (aᶜ).card × Fin T.card → Fin n × Fin n := fun c => (es c.1, et c.2)
  have he : Function.Injective e := fun c c' h =>
    Prod.ext (hes (congrArg Prod.fst h)) (het (congrArg Prod.snd h))
  rw [← pr_comp (p := p) he]
  refine pr_congr fun x => not_congr ?_
  constructor
  · rintro ⟨Q, hQT, hQc, hQ⟩
    refine ⟨univ.filter (fun j => et j ∈ Q), ?_, fun s => ?_⟩
    · have hmap : (univ.filter (fun j => et j ∈ Q)).map ⟨et, het⟩ = Q := by
        ext v
        simp only [Finset.mem_map, mem_filter, mem_univ, true_and,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact hj
        · intro hv; obtain ⟨j, rfl⟩ := het_surj v (hQT hv); exact ⟨j, hv, rfl⟩
      have := congrArg Finset.card hmap
      rw [card_map] at this
      rw [this, hQc]
    · obtain ⟨v, hv, hx⟩ := hQ (es s) (hesm s)
      obtain ⟨j, rfl⟩ := het_surj v (hQT hv)
      exact ⟨j, by simpa using hv, hx⟩
  · rintro ⟨Q', hQc, hQ⟩
    refine ⟨Q'.map ⟨et, het⟩, ?_, by rw [card_map, hQc], fun u hu => ?_⟩
    · intro v hv
      obtain ⟨j, _, rfl⟩ := mem_map.1 hv
      exact hetm j
    · obtain ⟨s, rfl⟩ := hes_surj u hu
      obtain ⟨j, hj, hx⟩ := hQ s
      exact ⟨et j, mem_map_of_mem _ hj, hx⟩

lemma card_compl_le (a : Finset (Fin n)) : (aᶜ).card ≤ n := by
  simpa using Finset.card_le_univ (aᶜ)

end Missed

/-! ## The stages -/

section Stages

variable {p : ℝ}

lemma tendsto_coverL (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (fun n : ℕ => coverL p n) atTop atTop := by
  have hq0 : 0 < 1 - p := by linarith
  have hb : 1 < 1 / (1 - p) := by rw [lt_div_iff₀ hq0]; linarith
  exact (Real.tendsto_logb_atTop hb).comp tendsto_natCast_atTop_atTop

/-- `q^L = 1/n`. -/
lemma qpow_coverL (hp0 : 0 < p) (hp1 : p < 1) {n : ℕ} (hn : 0 < n) :
    (1 - p) ^ coverL p n = (n : ℝ)⁻¹ := by
  have hq0 : 0 < 1 - p := by linarith
  have hb : 1 < 1 / (1 - p) := by rw [lt_div_iff₀ hq0]; linarith
  have e : 1 - p = (1 / (1 - p))⁻¹ := by rw [one_div, inv_inv]
  rw [e, Real.inv_rpow (by positivity), coverL,
    Real.rpow_logb (by positivity) hb.ne' (by exact_mod_cast hn)]

lemma pos_of_coverL {n : ℕ} (hL : 1 ≤ coverL p n) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp [coverL] at hL; linarith
  · exact h

/-- **A stage with `i < k`** (note, Stage 2, second item, with Stage 1 as the case `a = ∅`): with
probability at least `1 - 2/L - ε` some `ρ`-subset of `missed a W x` is hit by every point outside
`a`, uniformly in `a`, `W`, `ρ` with `2⌈κL⌉ ≤ |W| q^{|a|}` and `γL < n q^ρ ≤ γL/q`. -/
theorem stage_cover (hp0 : 0 < p) (hp1 : p < 1) (γ κ : ℝ) (hγ : 0 < γ)
    (hκ : Real.exp ((γ + 1) / (1 - p)) < κ) (hκ1 : 1 ≤ κ) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ (a W : Finset (Fin n)) (ρ : ℕ), 1 ≤ coverL p n →
      2 * (⌈κ * coverL p n⌉₊ : ℝ) ≤ W.card * (1 - p) ^ a.card →
      γ * coverL p n < n * (1 - p) ^ ρ → (n : ℝ) * (1 - p) ^ ρ ≤ γ * coverL p n / (1 - p) →
      pr p (fun x => ¬ ∃ Q, Q ⊆ missed a W x ∧ Q.card = ρ ∧
        ∀ s ∉ a, ∃ v ∈ Q, x (s, v) = true) ≤ 2 / coverL p n + ε := by
  intro ε hε
  have hp : 0 ≤ p := hp0.le
  have hp1' : p ≤ 1 := hp1.le
  obtain ⟨N1, hN1⟩ := cover hp0 hp1 γ κ hγ hκ ε hε
  obtain ⟨N2, hN2⟩ := eventually_atTop.1 ((tendsto_coverL hp0 hp1).eventually_ge_atTop (κ + 1))
  refine ⟨max N1 N2, fun n hn a W ρ hL hμ hρ1 hρ2 => ?_⟩
  have hLκ : κ + 1 ≤ coverL p n := hN2 n (le_of_max_le_right hn)
  set L := coverL p n with hLdef
  set m := ⌈κ * L⌉₊ with hmdef
  have hmκ : κ * L ≤ m := Nat.le_ceil _
  have hm1 : (m : ℝ) < κ * L + 1 := Nat.ceil_lt_add_one (by positivity)
  have hmL2 : (m : ℝ) ≤ L ^ 2 := by nlinarith
  have hmL : L ≤ m := by nlinarith
  have hm0 : 0 < m := by
    have : (0 : ℝ) < m := by linarith
    exact_mod_cast this
  let F : Finset (Fin n) → (Fin n × Fin n → Bool) → Prop := fun d x =>
    ¬ ∃ Q, Q ⊆ d ∧ Q.card = ρ ∧ ∀ s ∉ a, ∃ v ∈ Q, x (s, v) = true
  have h1 : pr p (fun x => F (missed a W x) x) ≤
      pr p (fun x => (missed a W x).card < m) +
        pr p (fun x => m ≤ (missed a W x).card ∧ F (missed a W x) x) := by
    refine le_trans (pr_mono hp hp1' fun x h => ?_) (pr_or_le hp hp1' _ _)
    by_cases hc : (missed a W x).card < m
    · exact Or.inl hc
    · exact Or.inr ⟨not_lt.1 hc, h⟩
  have h2 := pr_card_missed_lt hp hp1' a W hm0 hμ
  have h3 : pr p (fun x => m ≤ (missed a W x).card ∧ F (missed a W x) x) ≤ ε := by
    refine pr_condition hp hp1' (K := {c | c.1 ∈ a}) (missed a W)
      (fun x y h => missed_congr a W fun u hu v _ => h (u, v) hu) (fun d => m ≤ d.card) F
      (fun d x y h => ?_) hε.le (fun d hd => ?_)
    · refine not_congr (exists_congr fun Q => and_congr_right fun _ => and_congr_right fun _ =>
        forall₂_congr fun s hs => exists_congr fun v => and_congr_right fun _ => ?_)
      rw [h (s, v) hs]
    · obtain ⟨T, hTd, hTc⟩ := Finset.exists_subset_card_eq hd
      calc pr p (F d) ≤ pr p (fun x : Fin n × Fin n → Bool => ¬ ∃ Q, Q ⊆ T ∧ Q.card = ρ ∧
            ∀ s ∉ a, ∃ v ∈ Q, x (s, v) = true) :=
            pr_mono hp hp1' fun x h ⟨Q, hQ, hQc, hQh⟩ => h ⟨Q, hQ.trans hTd, hQc, hQh⟩
        _ = _ := pr_noCover_transfer a T ρ
        _ ≤ ε := hN1 n (le_of_max_le_left hn) _ _ ρ (card_compl_le a)
            (by rw [hTc]; exact hmκ) (by rw [hTc]; exact hmL2) hρ1 hρ2
  have h4 : (2 : ℝ) / m ≤ 2 / L := div_le_div_of_nonneg_left (by norm_num) (by linarith) hmL
  show pr p (fun x => F (missed a W x) x) ≤ 2 / L + ε
  linarith

/-- **The last stage** (note, Stage 2, first item): with probability at least `1 - 2/L - 1/n`
every point outside `a` has an arrow into `missed a W x`, when `2⌈2L⌉ ≤ |W| q^{|a|}`. -/
theorem stage_last (hp0 : 0 < p) (hp1 : p < 1) {n : ℕ} (a W : Finset (Fin n))
    (hL : 1 ≤ coverL p n) (hμ : 2 * (⌈2 * coverL p n⌉₊ : ℝ) ≤ W.card * (1 - p) ^ a.card) :
    pr p (fun x => ¬ ∀ s ∉ a, ∃ v ∈ missed a W x, x (s, v) = true) ≤
      2 / coverL p n + 1 / n := by
  have hp : 0 ≤ p := hp0.le
  have hp1' : p ≤ 1 := hp1.le
  have hq0 : 0 < 1 - p := by linarith
  have hn : 0 < n := pos_of_coverL hL
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hqL := qpow_coverL hp0 hp1 hn
  set L := coverL p n with hLdef
  set m := ⌈2 * L⌉₊ with hmdef
  have hmκ : 2 * L ≤ m := Nat.le_ceil _
  have hmL : L ≤ m := by linarith
  have hm0 : 0 < m := by
    have : (0 : ℝ) < m := by linarith
    exact_mod_cast this
  have hqm : (1 - p) ^ m ≤ (n : ℝ)⁻¹ * (n : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast, ← hqL, ← Real.rpow_add hq0]
    exact Real.rpow_le_rpow_of_exponent_ge hq0 (by linarith) (by linarith)
  let F : Finset (Fin n) → (Fin n × Fin n → Bool) → Prop := fun d x =>
    ¬ ∀ s ∉ a, ∃ v ∈ d, x (s, v) = true
  have h1 : pr p (fun x => F (missed a W x) x) ≤
      pr p (fun x => (missed a W x).card < m) +
        pr p (fun x => m ≤ (missed a W x).card ∧ F (missed a W x) x) := by
    refine le_trans (pr_mono hp hp1' fun x h => ?_) (pr_or_le hp hp1' _ _)
    by_cases hc : (missed a W x).card < m
    · exact Or.inl hc
    · exact Or.inr ⟨not_lt.1 hc, h⟩
  have h2 := pr_card_missed_lt hp hp1' a W hm0 hμ
  have h3 : pr p (fun x => m ≤ (missed a W x).card ∧ F (missed a W x) x) ≤ 1 / n := by
    refine pr_condition hp hp1' (K := {c | c.1 ∈ a}) (missed a W)
      (fun x y h => missed_congr a W fun u hu v _ => h (u, v) hu) (fun d => m ≤ d.card) F
      (fun d x y h => ?_) (by positivity) (fun d hd => ?_)
    · refine not_congr (forall₂_congr fun s hs => exists_congr fun v => and_congr_right fun _ => ?_)
      rw [h (s, v) hs]
    · calc pr p (F d) ≤ pr p (fun x : Fin n × Fin n → Bool =>
            ∃ s ∈ aᶜ, ∀ v ∈ d, x (s, v) = false) := pr_mono hp hp1' fun x h => by
              simp only [F, not_forall, not_exists, not_and, Bool.not_eq_true] at h
              obtain ⟨s, hs, h⟩ := h
              exact ⟨s, Finset.mem_compl.2 hs, h⟩
        _ ≤ ∑ s ∈ aᶜ, pr p (fun x : Fin n × Fin n → Bool => ∀ v ∈ d, x (s, v) = false) :=
            pr_exists_le hp hp1' _ _
        _ = ∑ s ∈ aᶜ, (1 - p) ^ d.card := Finset.sum_congr rfl fun s _ => by
            have hinj : Function.Injective (fun v : Fin n => (s, v)) := fun v v' h => by
              simpa using congrArg Prod.snd h
            rw [← Finset.card_image_of_injective d hinj, ← pr_allFalse]
            exact pr_congr fun x => by simp
        _ ≤ n * ((n : ℝ)⁻¹ * (n : ℝ)⁻¹) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul (by exact_mod_cast card_compl_le a) ?_ (by positivity)
              (by positivity)
            exact (pow_le_pow_of_le_one hq0.le (by linarith) hd).trans hqm
        _ = 1 / n := by field_simp
  have h4 : (2 : ℝ) / m ≤ 2 / L := div_le_div_of_nonneg_left (by norm_num) (by linarith) hmL
  show pr p (fun x => F (missed a W x) x) ≤ 2 / L + 1 / n
  linarith

/-! ## The sizes `ρ` and the asymptotics of `L` -/

open Classical in
/-- The integer `ρ` with `γL < n q^ρ ≤ γL/q` (when it exists; `0` otherwise). -/
noncomputable def rhoN (p γ : ℝ) (n : ℕ) : ℕ :=
  if h : ∃ r : ℕ, (n : ℝ) * (1 - p) ^ r ≤ γ * coverL p n / (1 - p) then Nat.find h else 0

lemma rhoN_spec (hp0 : 0 < p) (hp1 : p < 1) {γ : ℝ} {n : ℕ} (hpos : 0 < γ * coverL p n)
    (hbig : γ * coverL p n / (1 - p) < n) :
    γ * coverL p n < n * (1 - p) ^ rhoN p γ n ∧
      (n : ℝ) * (1 - p) ^ rhoN p γ n ≤ γ * coverL p n / (1 - p) := by
  classical
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  set c := γ * coverL p n / (1 - p) with hc
  have hc0 : 0 < c := div_pos hpos hq0
  have hn0 : (0 : ℝ) < n := hc0.trans hbig
  have h : ∃ r : ℕ, (n : ℝ) * (1 - p) ^ r ≤ c := by
    obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one (div_pos hc0 hn0) hq1
    refine ⟨r, ?_⟩
    rw [lt_div_iff₀ hn0] at hr
    linarith
  have hdef : rhoN p γ n = Nat.find h := by
    unfold rhoN
    split_ifs with h'
    · rfl
    · exact absurd h h'
  rw [hdef]
  refine ⟨?_, Nat.find_spec h⟩
  have hne : Nat.find h ≠ 0 := by
    intro h0
    have := Nat.find_spec h
    rw [h0, pow_zero, mul_one] at this
    linarith
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hne
  have hmin := Nat.find_min h (show r < Nat.find h by omega)
  push Not at hmin
  rw [hr, pow_succ, ← mul_assoc]
  have : γ * coverL p n = c * (1 - p) := by rw [hc]; field_simp
  rw [this]
  exact mul_lt_mul_of_pos_right hmin hq0

/-- `c L + d ≤ s n` for all large `n`, when `s > 0`. -/
lemma eventually_coverL_le (hp0 : 0 < p) (hp1 : p < 1) (c d s : ℝ) (hs : 0 < s) :
    ∀ᶠ n : ℕ in atTop, c * coverL p n + d ≤ s * n := by
  have hq0 : 0 < 1 - p := by linarith
  have hb : 1 < 1 / (1 - p) := by rw [lt_div_iff₀ hq0]; linarith
  have hβ : 0 < Real.log (1 / (1 - p)) := Real.log_pos hb
  have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have ht : Tendsto (fun n : ℕ => |c| / Real.log (1 / (1 - p)) * (Real.log n / n)) atTop
      (𝓝 (|c| / Real.log (1 / (1 - p)) * 0)) :=
    (hlog.comp tendsto_natCast_atTop_atTop).const_mul _
  rw [mul_zero] at ht
  have hpos : (0 : ℝ) < s / 2 := by positivity
  filter_upwards [(tendsto_order.1 ht).2 _ hpos, eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2 * |d| / s)] with n hn hn1 hnd
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hL0 : 0 ≤ coverL p n := by
    unfold coverL
    exact Real.logb_nonneg hb (by exact_mod_cast hn1)
  have e : |c| * coverL p n = |c| / Real.log (1 / (1 - p)) * (Real.log n / n) * n := by
    rw [coverL, Real.logb]; field_simp
  have h1 : |c| * coverL p n ≤ s / 2 * n := by
    rw [e]; exact mul_le_mul_of_nonneg_right hn.le hn0.le
  have h2 : c * coverL p n ≤ |c| * coverL p n := mul_le_mul_of_nonneg_right (le_abs_self c) hL0
  have h3 : d ≤ s / 2 * n := by
    have := (div_le_iff₀ hs).1 hnd
    have := le_abs_self d
    nlinarith
  linarith

end Stages

end Modal.Random
