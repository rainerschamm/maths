import Maths.Random.GenSMSpec

/-!
# GenSM, part 2: the abstract second moment with a multiplicity bound

Configurations are elements of an arbitrary type `α`, taken from a finite set `C`, each with a
weight `w ω ≥ 0` and a good event `G ω` (any event; in applications usually `Spec.Holds` of a
specification, `Maths/Random/GenSMSpec.lean`). `W = ∑_{ω ∈ C} w ω 1[G ω]` (`gsm_W`).

* `gsm_ex_W`, `gsm_ex_W_sq`, `gsm_ex_W_sq_split`: `E[W]`, `E[W²]`, and `E[W²]` split by any
  classification `rg ω ω'` of the pairs into finitely many ranges.
* `gsm_close_le` (**multiplicity instead of uniqueness**): if the configurations `ω'` with key
  `κ` satisfy `∑_{key ω' = κ} w ω' 1[G ω'] ≤ M κ · 1[D κ]` pointwise (at most `M κ` good ones,
  all inside the event `D κ`), then `∑_{ω' ∈ T} w ω' Pr(A ∧ G ω') ≤ ∑_{κ ∈ N} M κ Pr(A ∧ D κ)`
  for every event `A` and every `T ⊆ C` whose keys lie in `N`. `gsm_mult_of_card` and
  `gsm_mult_of_unique` produce the pointwise hypothesis from a cardinality bound or from
  uniqueness (`M = 1`, the old `uniq` field of `S062Data`).
* `gsm_ex_W_sq_le`: `E[W²] ≤ ∑_ω w ω (Far ω + ∑_{κ ∈ N ω} M κ Pr(G ω ∧ D κ))`, with the far
  pairs bounded by the user and the close pairs by multiplicity; `gsm_ratio_le`: if moreover
  `Far ω ≤ (1 + ε) Pr(G ω) E[W]` and the close part is at most `δ E[W]²`, then
  `E[W²]/E[W]² ≤ 1 + ε + δ`.
* `gsm_pz` (Paley–Zygmund, every `p`), `gsm_present_of_ratio` (presence when
  `E[W²]/E[W]² → 1`), `gsm_not_absent` (positive lim sup when `E[W²] ≤ K E[W]²` infinitely
  often). These take any count `f n` (not only `gsm_W`) with "`f n x ≠ 0` and `Ev n x` give a
  partition".
-/

namespace Modal.GenSM

open Finset Filter Topology Modal.Random Modal.S045

variable {n : ℕ} {p : ℝ} {α : Type*}

/-- The weighted number of good configurations. -/
noncomputable def gsm_W (C : Finset α) (w : α → ℝ) (G : α → (Fin n × Fin n → Bool) → Prop)
    (x : Fin n × Fin n → Bool) : ℝ :=
  ∑ ω ∈ C, w ω * ind (G ω) x

lemma gsm_ex_const_mul (c : ℝ) (f : (Fin n × Fin n → Bool) → ℝ) :
    ex p (fun x => c * f x) = c * ex p f := by
  unfold ex; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring

lemma gsm_ex_W (C : Finset α) (w : α → ℝ) (G : α → (Fin n × Fin n → Bool) → Prop) :
    ex p (gsm_W C w G) = ∑ ω ∈ C, w ω * pr p (G ω) := by
  unfold gsm_W; rw [ex_sum]
  exact Finset.sum_congr rfl fun ω _ => by rw [gsm_ex_const_mul, ex_ind]

lemma gsm_ex_W_sq (C : Finset α) (w : α → ℝ) (G : α → (Fin n × Fin n → Bool) → Prop) :
    ex p (fun x => gsm_W C w G x ^ 2) =
      ∑ ω ∈ C, ∑ ω' ∈ C, w ω * w ω' * pr p (fun x => G ω x ∧ G ω' x) := by
  have e : ∀ x, gsm_W C w G x ^ 2 =
      ∑ ω ∈ C, ∑ ω' ∈ C, w ω * w ω' * ind (fun y => G ω y ∧ G ω' y) x := fun x => by
    unfold gsm_W; rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun ω' _ => by
      rw [← ind_mul_ind]; ring
  simp_rw [e]
  rw [ex_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [ex_sum]
  exact Finset.sum_congr rfl fun ω' _ => by rw [gsm_ex_const_mul, ex_ind]

/-- `E[W²]` split by a classification of the pairs into ranges. -/
lemma gsm_ex_W_sq_split {κ : Type*} [Fintype κ] [DecidableEq κ] (C : Finset α) (w : α → ℝ)
    (G : α → (Fin n × Fin n → Bool) → Prop) (rg : α → α → κ) :
    ex p (fun x => gsm_W C w G x ^ 2) =
      ∑ j, ∑ ω ∈ C, ∑ ω' ∈ C with rg ω ω' = j,
        w ω * w ω' * pr p (fun x => G ω x ∧ G ω' x) := by
  rw [gsm_ex_W_sq]
  symm
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun ω _ => Finset.sum_fiberwise C (rg ω)
    (fun ω' => w ω * w ω' * pr p (fun x => G ω x ∧ G ω' x))

lemma gsm_W_nonneg {C : Finset α} {w : α → ℝ} (hw : ∀ ω ∈ C, 0 ≤ w ω)
    (G : α → (Fin n × Fin n → Bool) → Prop) (x : Fin n × Fin n → Bool) : 0 ≤ gsm_W C w G x :=
  Finset.sum_nonneg fun ω hω => mul_nonneg (hw ω hω) (ind_nonneg _ _)

lemma gsm_W_ne_zero {C : Finset α} {w : α → ℝ} {G : α → (Fin n × Fin n → Bool) → Prop}
    {x : Fin n × Fin n → Bool} (h : gsm_W C w G x ≠ 0) : ∃ ω ∈ C, G ω x := by
  classical
  by_contra hno
  push Not at hno
  exact h (Finset.sum_eq_zero fun ω hω => by simp [ind, hno ω hω])

/-! ## Close pairs by multiplicity -/

/-- **Close pairs by a multiplicity bound.** -/
theorem gsm_close_le (hp : 0 ≤ p) (hp1 : p ≤ 1) {K : Type*} [DecidableEq K]
    (C : Finset α) (w : α → ℝ) (G : α → (Fin n × Fin n → Bool) → Prop) (key : α → K)
    (N : Finset K) (M : K → ℝ) (D : K → (Fin n × Fin n → Bool) → Prop)
    (A : (Fin n × Fin n → Bool) → Prop) (T : Finset α) (hT : T ⊆ C)
    (hTN : ∀ ω' ∈ T, key ω' ∈ N) (hw : ∀ ω ∈ C, 0 ≤ w ω)
    (hmult : ∀ κ ∈ N, ∀ x, ∑ ω' ∈ C with key ω' = κ, w ω' * ind (G ω') x ≤ M κ * ind (D κ) x) :
    ∑ ω' ∈ T, w ω' * pr p (fun x => A x ∧ G ω' x) ≤
      ∑ κ ∈ N, M κ * pr p (fun x => A x ∧ D κ x) := by
  have e1 : ∑ ω' ∈ T, w ω' * pr p (fun x => A x ∧ G ω' x) =
      ex p (fun x => ind A x * ∑ ω' ∈ T, w ω' * ind (G ω') x) := by
    simp_rw [Finset.mul_sum]
    rw [ex_sum]
    exact Finset.sum_congr rfl fun ω' _ => by
      rw [← ex_ind, ← gsm_ex_const_mul]; congr 1; funext x; rw [← ind_mul_ind]; ring
  have e2 : ∑ κ ∈ N, M κ * pr p (fun x => A x ∧ D κ x) =
      ex p (fun x => ind A x * ∑ κ ∈ N, M κ * ind (D κ) x) := by
    simp_rw [Finset.mul_sum]
    rw [ex_sum]
    exact Finset.sum_congr rfl fun κ _ => by
      rw [← ex_ind, ← gsm_ex_const_mul]; congr 1; funext x; rw [← ind_mul_ind]; ring
  rw [e1, e2]
  refine ex_mono hp hp1 fun x => mul_le_mul_of_nonneg_left ?_ (ind_nonneg _ _)
  calc ∑ ω' ∈ T, w ω' * ind (G ω') x
      ≤ ∑ ω' ∈ C with key ω' ∈ N, w ω' * ind (G ω') x := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun ω' h => mem_filter.2 ⟨hT h, hTN ω' h⟩)
          fun ω' h _ => mul_nonneg (hw ω' (mem_filter.1 h).1) (ind_nonneg _ _)
    _ = ∑ κ ∈ N, ∑ ω' ∈ C with key ω' = κ, w ω' * ind (G ω') x := by
        rw [← Finset.sum_fiberwise_of_maps_to (s := C.filter fun ω' => key ω' ∈ N) (t := N)
          (g := key) (fun ω' h => (mem_filter.1 h).2)]
        refine Finset.sum_congr rfl fun κ hκ => ?_
        rw [Finset.filter_filter]
        congr 1
        ext ω'
        simp only [mem_filter]
        constructor
        · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, h2 ▸ hκ, h2⟩
    _ ≤ ∑ κ ∈ N, M κ * ind (D κ) x := Finset.sum_le_sum fun κ hκ => hmult κ hκ x

/-- The pointwise multiplicity hypothesis from a cardinality bound (unit weights): every good
configuration with key `κ` lies in `D`, and when `D` holds at most `M` of them are good. -/
lemma gsm_mult_of_card {K : Type*} [DecidableEq K] (C : Finset α)
    (G : α → (Fin n × Fin n → Bool) → Prop)
    (key : α → K) (κ : K) (D : (Fin n × Fin n → Bool) → Prop) (M : ℕ)
    (hD : ∀ ω ∈ C, ∀ x, key ω = κ → G ω x → D x)
    (hcard : ∀ x, D x → ∀ T ⊆ C, (∀ ω ∈ T, key ω = κ ∧ G ω x) → T.card ≤ M) (x) :
    ∑ ω' ∈ C with key ω' = κ, (fun _ => (1 : ℝ)) ω' * ind (G ω') x ≤ (M : ℝ) * ind D x := by
  classical
  by_cases hx : D x
  · have e : ∑ ω' ∈ C with key ω' = κ, (fun _ => (1 : ℝ)) ω' * ind (G ω') x =
        (((C.filter fun ω => key ω = κ).filter fun ω => G ω x).card : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter (p := fun ω => G ω x)]
      refine Finset.sum_congr rfl fun ω _ => ?_
      simp only [ind, one_mul]; split_ifs <;> simp
    rw [e]; simp only [ind, hx, ↓reduceIte, mul_one]
    exact_mod_cast hcard x hx _ ((filter_subset _ _).trans (filter_subset _ _)) fun ω h => by
      simp only [mem_filter] at h; exact ⟨h.1.2, h.2⟩
  · have : ∑ ω' ∈ C with key ω' = κ, (fun _ => (1 : ℝ)) ω' * ind (G ω') x = 0 :=
      Finset.sum_eq_zero fun ω hω => by
        have hω' := mem_filter.1 hω
        have : ¬ G ω x := fun hg => hx (hD ω hω'.1 x hω'.2 hg)
        simp [ind, this]
    rw [this]; simp [ind, hx]

/-- The pointwise multiplicity hypothesis with `M = 1` from uniqueness: two good configurations
with the same key are equal. -/
lemma gsm_mult_of_unique {K : Type*} [DecidableEq K] (C : Finset α)
    (G : α → (Fin n × Fin n → Bool) → Prop)
    (key : α → K) (κ : K) (D : (Fin n × Fin n → Bool) → Prop)
    (hD : ∀ ω ∈ C, ∀ x, key ω = κ → G ω x → D x)
    (huniq : ∀ ω ∈ C, ∀ ω' ∈ C, ∀ x, key ω = κ → key ω' = κ → G ω x → G ω' x → ω = ω') (x) :
    ∑ ω' ∈ C with key ω' = κ, (fun _ => (1 : ℝ)) ω' * ind (G ω') x ≤ (1 : ℕ) * ind D x := by
  refine gsm_mult_of_card C G key κ D 1 hD (fun x _ T hT hTk => ?_) x
  refine Finset.card_le_one.2 fun a ha b hb => ?_
  exact huniq a (hT ha) b (hT hb) x (hTk a ha).1 (hTk b hb).1 (hTk a ha).2 (hTk b hb).2

/-! ## The second moment -/

/-- **The second moment, far and close pairs.** -/
theorem gsm_ex_W_sq_le (hp : 0 ≤ p) (hp1 : p ≤ 1) {K : Type*} [DecidableEq K]
    (C : Finset α) (w : α → ℝ) (G : α → (Fin n × Fin n → Bool) → Prop)
    (hw : ∀ ω ∈ C, 0 ≤ w ω) (close : α → α → Prop) [DecidableRel close] (Far : α → ℝ)
    (hfar : ∀ ω ∈ C, ∑ ω' ∈ C with ¬ close ω ω', w ω' * pr p (fun x => G ω x ∧ G ω' x) ≤ Far ω)
    (key : α → K) (N : α → Finset K) (M : K → ℝ) (D : K → (Fin n × Fin n → Bool) → Prop)
    (hkey : ∀ ω ∈ C, ∀ ω' ∈ C, close ω ω' → key ω' ∈ N ω)
    (hmult : ∀ κ x, ∑ ω' ∈ C with key ω' = κ, w ω' * ind (G ω') x ≤ M κ * ind (D κ) x) :
    ex p (fun x => gsm_W C w G x ^ 2) ≤
      ∑ ω ∈ C, w ω * (Far ω + ∑ κ ∈ N ω, M κ * pr p (fun x => G ω x ∧ D κ x)) := by
  rw [gsm_ex_W_sq]
  refine Finset.sum_le_sum fun ω hω => ?_
  have e : ∑ ω' ∈ C, w ω * w ω' * pr p (fun x => G ω x ∧ G ω' x) =
      w ω * (∑ ω' ∈ C with ¬ close ω ω', w ω' * pr p (fun x => G ω x ∧ G ω' x) +
        ∑ ω' ∈ C with close ω ω', w ω' * pr p (fun x => G ω x ∧ G ω' x)) := by
    rw [add_comm, Finset.sum_filter_add_sum_filter_not, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ω' _ => by ring
  rw [e]
  refine mul_le_mul_of_nonneg_left (add_le_add (hfar ω hω) ?_) (hw ω hω)
  exact gsm_close_le hp hp1 C w G key (N ω) M D (G ω) _ (filter_subset _ _)
    (fun ω' h => hkey ω hω ω' (mem_filter.1 h).1 (mem_filter.1 h).2) hw
    (fun κ _ x => hmult κ x)

/-- **The ratio**: far pairs at most `(1 + ε) Pr(G ω) E[W]`, close pairs at most `δ E[W]²`. -/
theorem gsm_ratio_le (C : Finset α) (w : α → ℝ) (G : α → (Fin n × Fin n → Bool) → Prop)
    (hw : ∀ ω ∈ C, 0 ≤ w ω) (Far Close : α → ℝ) {ε δ : ℝ}
    (hpos : 0 < ex p (gsm_W C w G))
    (hsq : ex p (fun x => gsm_W C w G x ^ 2) ≤ ∑ ω ∈ C, w ω * (Far ω + Close ω))
    (hfar : ∀ ω ∈ C, Far ω ≤ (1 + ε) * pr p (G ω) * ex p (gsm_W C w G))
    (hclose : ∑ ω ∈ C, w ω * Close ω ≤ δ * ex p (gsm_W C w G) ^ 2) :
    ex p (fun x => gsm_W C w G x ^ 2) / ex p (gsm_W C w G) ^ 2 ≤ 1 + ε + δ := by
  set E := ex p (gsm_W C w G) with hE
  have h1 : ∑ ω ∈ C, w ω * Far ω ≤ (1 + ε) * E ^ 2 := by
    calc ∑ ω ∈ C, w ω * Far ω ≤ ∑ ω ∈ C, w ω * ((1 + ε) * pr p (G ω) * E) :=
          Finset.sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left (hfar ω hω) (hw ω hω)
      _ = (1 + ε) * E * ∑ ω ∈ C, w ω * pr p (G ω) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ω _ => by ring
      _ = (1 + ε) * E ^ 2 := by rw [hE, gsm_ex_W]; ring
  have h2 : ex p (fun x => gsm_W C w G x ^ 2) ≤ (1 + ε + δ) * E ^ 2 := by
    have : ∑ ω ∈ C, w ω * (Far ω + Close ω) =
        ∑ ω ∈ C, w ω * Far ω + ∑ ω ∈ C, w ω * Close ω := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun ω _ => by ring
    rw [this] at hsq; nlinarith
  rw [div_le_iff₀ (by positivity)]; exact h2

/-! ## Conclusions -/

/-- **Paley–Zygmund** (every `p`): `E[f]² ≤ E[f²] Pr(f ≠ 0)`. -/
theorem gsm_pz (hp : 0 ≤ p) (hp1 : p ≤ 1) (f : (Fin n × Fin n → Bool) → ℝ) :
    ex p f ^ 2 ≤ ex p (fun x => f x ^ 2) * pr p (fun x => f x ≠ 0) := by
  classical
  unfold ex pr
  have hw := fun x => wt_nonneg (ι := Fin n × Fin n) hp hp1 x
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun x _ => mul_nonneg (hw x) (sq_nonneg _))
    (fun x _ => by split_ifs <;> norm_num; exact hw x) fun x _ => le_of_eq ?_
  split_ifs with h
  · ring
  · push Not at h; rw [h]; ring

/-- At a fixed `n`: `Pr(partition) ≥ Pr(f ≠ 0) - Pr(¬ Ev)` when `f ≠ 0` and `Ev` give one. -/
theorem gsm_prob_maps_ge (hp : 0 ≤ p) (hp1 : p ≤ 1) {F : Type*} (RF : F → F → Prop)
    (f : (Fin n × Fin n → Bool) → ℝ) (Ev : (Fin n × Fin n → Bool) → Prop)
    (hmap : ∀ x, f x ≠ 0 → Ev x → Modal.MapsOnto (fun u v : Fin n => x (u, v) = true) RF) :
    pr p (fun x => f x ≠ 0) - pr p (fun x => ¬ Ev x) ≤
      prob p (fun E : Config n => Modal.MapsOnto (rel E) RF) := by
  rw [prob_eq_pr]
  have h : pr p (fun x => f x ≠ 0) ≤
      pr p (fun x : Fin n × Fin n → Bool => Modal.MapsOnto (rel fun u v => x (u, v)) RF) +
        pr p (fun x => ¬ Ev x) := by
    refine (pr_mono hp hp1 fun x hx => ?_).trans (pr_or_le hp hp1 _ _)
    by_cases he : Ev x
    · exact Or.inl (hmap x hx he)
    · exact Or.inr he
  linarith

/-- **Presence from the second moment** of any count `f n`. -/
theorem gsm_present_of_ratio {F : Type*} (RF : F → F → Prop) (hp : 0 < p) (hp1 : p < 1)
    (f : (n : ℕ) → (Fin n × Fin n → Bool) → ℝ) (Ev : (n : ℕ) → (Fin n × Fin n → Bool) → Prop)
    (hmap : ∀ᶠ n in atTop, ∀ x, f n x ≠ 0 → Ev n x →
      Modal.MapsOnto (fun u v : Fin n => x (u, v) = true) RF)
    (hpos : ∀ᶠ n : ℕ in atTop, 0 < ex p (f n))
    (G : ℕ → ℝ) (hG : ∀ᶠ n : ℕ in atTop, ex p (fun x => f n x ^ 2) / ex p (f n) ^ 2 ≤ G n)
    (hG1 : Tendsto G atTop (𝓝 1))
    (hEv : Tendsto (fun n => pr p (fun x : Fin n × Fin n → Bool => ¬ Ev n x)) atTop (𝓝 0)) :
    Modal.Present p RF := by
  unfold Modal.Present
  have hle : ∀ᶠ n : ℕ in atTop, 1 - ((G n - 1) + pr p (fun x : Fin n × Fin n → Bool =>
      ¬ Ev n x)) ≤ prob p (fun E : Config n => Modal.MapsOnto (rel E) RF) := by
    filter_upwards [hmap, hpos, hG] with n hm hps hg
    have h1 := gsm_prob_maps_ge hp.le hp1.le RF (f n) (Ev n) hm
    have h2 := pr_eq_zero_le hp.le hp1.le (f n) hps
    have h3 := pr_add_not (p := p) (fun x => f n x = 0)
    linarith
  have hlim : Tendsto (fun n : ℕ => 1 - ((G n - 1) +
      pr p (fun x : Fin n × Fin n → Bool => ¬ Ev n x))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ((hG1.sub_const 1).add hEv)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds hle
    (Eventually.of_forall fun n => prob_le_one hp.le hp1.le _)

/-- **A positive lim sup**: if `E[f²] ≤ K E[f]²` for infinitely many `n`, the probability of a
partition is at least `1/K - o(1)` infinitely often, so the frame is not absent. -/
theorem gsm_frequently_ge {F : Type*} (RF : F → F → Prop) (hp : 0 < p) (hp1 : p < 1)
    (f : (n : ℕ) → (Fin n × Fin n → Bool) → ℝ) (Ev : (n : ℕ) → (Fin n × Fin n → Bool) → Prop)
    (hmap : ∀ᶠ n in atTop, ∀ x, f n x ≠ 0 → Ev n x →
      Modal.MapsOnto (fun u v : Fin n => x (u, v) = true) RF) {K : ℝ} (hK : 0 < K)
    (hfreq : ∃ᶠ n in atTop, 0 < ex p (f n) ∧ ex p (fun x => f n x ^ 2) ≤ K * ex p (f n) ^ 2)
    (hEv : Tendsto (fun n => pr p (fun x : Fin n × Fin n → Bool => ¬ Ev n x)) atTop (𝓝 0)) :
    ∃ᶠ n in atTop, 1 / (2 * K) ≤ prob p (fun E : Config n => Modal.MapsOnto (rel E) RF) := by
  have hsmall : ∀ᶠ n : ℕ in atTop, pr p (fun x : Fin n × Fin n → Bool => ¬ Ev n x) ≤
      1 / (2 * K) := hEv.eventually (ge_mem_nhds (by positivity))
  refine (hfreq.and_eventually (hmap.and hsmall)).mono fun n ⟨⟨hμ, hsq⟩, hm, hs⟩ => ?_
  have h1 := gsm_prob_maps_ge hp.le hp1.le RF (f n) (Ev n) hm
  have h2 := gsm_pz hp.le hp1.le (f n)
  have hpr : 1 / K ≤ pr p (fun x => f n x ≠ 0) := by
    have hE2 : 0 < ex p (f n) ^ 2 := by positivity
    have h3 : ex p (f n) ^ 2 ≤ K * ex p (f n) ^ 2 * pr p (fun x => f n x ≠ 0) :=
      h2.trans (mul_le_mul_of_nonneg_right hsq (pr_nonneg hp.le hp1.le _))
    rw [div_le_iff₀ hK]
    nlinarith
  have : 1 / K - 1 / (2 * K) = 1 / (2 * K) := by field_simp; ring
  linarith

/-- Hence the frame is not absent. -/
theorem gsm_not_absent {F : Type*} (RF : F → F → Prop) (hp : 0 < p) (hp1 : p < 1)
    (f : (n : ℕ) → (Fin n × Fin n → Bool) → ℝ) (Ev : (n : ℕ) → (Fin n × Fin n → Bool) → Prop)
    (hmap : ∀ᶠ n in atTop, ∀ x, f n x ≠ 0 → Ev n x →
      Modal.MapsOnto (fun u v : Fin n => x (u, v) = true) RF) {K : ℝ} (hK : 0 < K)
    (hfreq : ∃ᶠ n in atTop, 0 < ex p (f n) ∧ ex p (fun x => f n x ^ 2) ≤ K * ex p (f n) ^ 2)
    (hEv : Tendsto (fun n => pr p (fun x : Fin n × Fin n → Bool => ¬ Ev n x)) atTop (𝓝 0)) :
    ¬ Modal.Random.Absent p RF := by
  intro habs
  have h := gsm_frequently_ge RF hp hp1 f Ev hmap hK hfreq hEv
  have hev : ∀ᶠ n : ℕ in atTop, prob p (fun E : Config n => Modal.MapsOnto (rel E) RF) <
      1 / (2 * K) := habs.eventually (gt_mem_nhds (by positivity))
  obtain ⟨n, h1, h2⟩ := (h.and_eventually hev).exists
  linarith

end Modal.GenSM
