import Maths.Statements.S055

/-!
# Tools for S59 (Theorem 59) and S62 (Theorem 62)

General forms of steps used for frame `221` in `Maths/Statements/S055.lean`, for any target frame:

* `s059_mapsOnto`: **Lemma 38** of the book in the form used here: a partition of `Fin n` into
  non-empty clusters `P t` (one for each point `t` of the frame) such that there is no arrow from
  `P a` into `P b` when `a ↛ b`, and every point of `P a` sends an arrow into `P b` when `a → b`,
  gives a surjective p-morphism onto the frame.
* `s059_second_moment`: the second-moment reduction of `s055_second_moment` for any frame and any
  "good" predicate that implies a partition.
* `s059_bad_le`: conditioning on the arrows that end in `S` (the book's "condition on `S` being
  independent and `Z(S) \ S = C`, a fixed set").
* column versions of the Chebyshev bound of `s055_cheb_rows` (points that receive no arrow from
  a set).
-/

namespace Modal.Random

open Finset Filter Real Topology

section Cover

variable {n : ℕ} {F : Type*}

/-- **Lemma 38** (set equations), in the form of clusters. -/
theorem s059_mapsOnto (RF : F → F → Prop) (x : Fin n × Fin n → Bool) (f : Fin n → F)
    (P : F → Finset (Fin n)) (hf : ∀ v t, f v = t ↔ v ∈ P t) (hne : ∀ t, (P t).Nonempty)
    (hforth : ∀ a b, ¬ RF a b → ∀ u ∈ P a, ∀ v ∈ P b, x (u, v) = false)
    (hback : ∀ a b, RF a b → ∀ u ∈ P a, ∃ v ∈ P b, x (u, v) = true) :
    MapsOnto (fun u v : Fin n => x (u, v) = true) RF := by
  refine ⟨f, fun t => ?_, ⟨fun u v huv => ?_, fun u t ht => ?_⟩⟩
  · obtain ⟨v, hv⟩ := hne t; exact ⟨v, (hf v t).2 hv⟩
  · by_contra h
    have := hforth (f u) (f v) h u ((hf u _).1 rfl) v ((hf v _).1 rfl)
    rw [this] at huv; exact Bool.false_ne_true huv
  · obtain ⟨v, hv, hx⟩ := hback (f u) t ht u ((hf u _).1 rfl)
    exact ⟨v, hx, (hf v t).2 hv⟩

/-- The map of a family of pairwise disjoint clusters `X i` (the point `y_{i+1}`); the rest goes
to the central point `none`. -/
noncomputable def s059toF {m : ℕ} (X : Fin m → Finset (Fin n)) (v : Fin n) : Option (Fin m) := by
  classical
  exact if h : ∃ i, v ∈ X i then some (Classical.choose h) else none

lemma s059toF_some {m : ℕ} {X : Fin m → Finset (Fin n)}
    (hX : ∀ i j, i ≠ j → Disjoint (X i) (X j)) {v : Fin n} {i : Fin m} (hv : v ∈ X i) :
    s059toF X v = some i := by
  classical
  have h : ∃ i, v ∈ X i := ⟨i, hv⟩
  simp only [s059toF, h, ↓reduceDIte, Option.some.injEq]
  by_contra hne
  exact Finset.disjoint_left.1 (hX _ _ hne) (Classical.choose_spec h) hv

lemma s059toF_none {m : ℕ} {X : Fin m → Finset (Fin n)} {v : Fin n} (hv : ∀ i, v ∉ X i) :
    s059toF X v = none := by
  classical
  have h : ¬ ∃ i, v ∈ X i := fun ⟨i, hi⟩ => hv i hi
  simp only [s059toF, h, ↓reduceDIte]

lemma s059toF_eq_some {m : ℕ} {X : Fin m → Finset (Fin n)}
    (hX : ∀ i j, i ≠ j → Disjoint (X i) (X j)) (v : Fin n) (i : Fin m) :
    s059toF X v = some i ↔ v ∈ X i := by
  classical
  constructor
  · intro h
    by_cases h' : ∃ j, v ∈ X j
    · obtain ⟨j, hj⟩ := h'
      rw [s059toF_some hX hj, Option.some.injEq] at h
      exact h ▸ hj
    · rw [s059toF_none fun j hj => h' ⟨j, hj⟩] at h; exact absurd h (by simp)
  · exact s059toF_some hX

lemma s059toF_eq_none {m : ℕ} {X : Fin m → Finset (Fin n)}
    (hX : ∀ i j, i ≠ j → Disjoint (X i) (X j)) (v : Fin n) :
    s059toF X v = none ↔ ∀ i, v ∉ X i := by
  constructor
  · intro h i hi; rw [s059toF_some hX hi] at h; exact absurd h (by simp)
  · exact s059toF_none

/-- A partition into the clusters `X i` and the rest is a p-morphism as soon as there is no
arrow `u → v` with `f u ↛ f v` and every point `u` sends an arrow into the cluster of every `t`
with `f u → t` (Lemma 38). -/
theorem s059_mapsOnto_toF {m : ℕ} (RF : Option (Fin m) → Option (Fin m) → Prop)
    (x : Fin n × Fin n → Bool) (X : Fin m → Finset (Fin n))
    (hX : ∀ i j, i ≠ j → Disjoint (X i) (X j)) (hne : ∀ i, (X i).Nonempty)
    (hA : ∃ v, ∀ i, v ∉ X i)
    (hforth : ∀ u v, ¬ RF (s059toF X u) (s059toF X v) → x (u, v) = false)
    (hback : ∀ u t, RF (s059toF X u) t → ∃ v, s059toF X v = t ∧ x (u, v) = true) :
    MapsOnto (fun u v : Fin n => x (u, v) = true) RF := by
  refine ⟨s059toF X, fun t => ?_, ⟨fun u v huv => ?_, fun u t ht => ?_⟩⟩
  · rcases t with _ | i
    · obtain ⟨v, hv⟩ := hA; exact ⟨v, s059toF_none hv⟩
    · obtain ⟨v, hv⟩ := hne i; exact ⟨v, s059toF_some hX hv⟩
  · by_contra h
    rw [hforth u v h] at huv; exact Bool.false_ne_true huv
  · obtain ⟨v, hv, hx⟩ := hback u t ht
    exact ⟨v, hx, hv⟩

end Cover

section SecondMoment

variable {n : ℕ} {p : ℝ} {F : Type*}

/-- **The second-moment reduction** for any frame `RF`: if each candidate set `S` with the
pre-event `P S` is good except with probability `ε Pr(P S)`, and good sets give a partition,
then `Pr(no partition) ≤ E[Y²]/((1-ε)² E[Y]²) - 1`, `Y` the number of `S ∈ 𝒮` with `P S`. -/
theorem s059_second_moment (hp : 0 ≤ p) (hp1 : p ≤ 1) (RF : F → F → Prop)
    (Good : Finset (Fin n) → (Fin n × Fin n → Bool) → Prop)
    (hG : ∀ S x, Good S x → MapsOnto (fun u v : Fin n => x (u, v) = true) RF)
    (𝒮 : Finset (Finset (Fin n)))
    (P : Finset (Fin n) → (Fin n × Fin n → Bool) → Prop) [∀ S, DecidablePred (P S)]
    {ε : ℝ} (hε : ε < 1)
    (hbad : ∀ S ∈ 𝒮, pr p (fun x => P S x ∧ ¬ Good S x) ≤ ε * pr p (P S))
    (hpos : 0 < ∑ S ∈ 𝒮, pr p (P S)) :
    pr p (fun x => ¬ MapsOnto (fun u v : Fin n => x (u, v) = true) RF) ≤
      (∑ S ∈ 𝒮, ∑ S' ∈ 𝒮, pr p (fun x => P S x ∧ P S' x)) /
        ((1 - ε) ^ 2 * (∑ S ∈ 𝒮, pr p (P S)) ^ 2) - 1 := by
  classical
  set EY := ∑ S ∈ 𝒮, pr p (P S) with hEY
  let W : (Fin n × Fin n → Bool) → ℝ := fun x =>
    ∑ S ∈ 𝒮, if (P S x ∧ Good S x) then (1 : ℝ) else 0
  let Y : (Fin n × Fin n → Bool) → ℝ := fun x => ∑ S ∈ 𝒮, if P S x then (1 : ℝ) else 0
  have hW0 : ∀ x, 0 ≤ W x := fun x => Finset.sum_nonneg fun S _ => by split_ifs <;> norm_num
  have hWY : ∀ x, W x ≤ Y x := fun x => Finset.sum_le_sum fun S _ => by
    by_cases h1 : P S x <;> by_cases h2 : Good S x <;> simp [h1, h2]
  have hEW : ex p W = ∑ S ∈ 𝒮, pr p (fun x => P S x ∧ Good S x) := by
    simp only [W]; rw [s055_ex_sum]
    exact Finset.sum_congr rfl fun S _ => s055_ex_ind _
  have hEW' : (1 - ε) * EY ≤ ex p W := by
    rw [hEW, hEY, Finset.mul_sum]
    refine Finset.sum_le_sum fun S hS => ?_
    have h1 := pr_and_add_or (p := p) (fun x => P S x ∧ Good S x)
      (fun x => P S x ∧ ¬ Good S x)
    have h2 : pr p (fun x => (P S x ∧ Good S x) ∧ P S x ∧ ¬ Good S x) = 0 :=
      (pr_congr fun x => by tauto).trans pr_false
    have h3 : pr p (fun x => (P S x ∧ Good S x) ∨ P S x ∧ ¬ Good S x) = pr p (P S) :=
      pr_congr fun x => by tauto
    have := hbad S hS
    linarith
  have hEY2 : ex p (fun x => Y x ^ 2) =
      ∑ S ∈ 𝒮, ∑ S' ∈ 𝒮, pr p (fun x => P S x ∧ P S' x) := by
    have : ∀ x, Y x ^ 2 = ∑ S ∈ 𝒮, ∑ S' ∈ 𝒮, if (P S x ∧ P S' x) then (1 : ℝ) else 0 := by
      intro x
      simp only [Y, sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun S' _ => ?_
      by_cases h1 : P S x <;> by_cases h2 : P S' x <;> simp [h1, h2]
    simp only [this]
    rw [s055_ex_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [s055_ex_sum]
    exact Finset.sum_congr rfl fun S' _ => s055_ex_ind _
  have hW2 : ex p (fun x => W x ^ 2) ≤ ex p (fun x => Y x ^ 2) :=
    s055_ex_mono hp hp1 fun x => pow_le_pow_left₀ (hW0 x) (hWY x) 2
  have h1ε : 0 < 1 - ε := by linarith
  have hEWpos : 0 < ex p W := lt_of_lt_of_le (mul_pos h1ε hpos) hEW'
  have hmain := pr_eq_zero_le hp hp1 W hEWpos
  have hsub : pr p (fun x => ¬ MapsOnto (fun u v : Fin n => x (u, v) = true) RF) ≤
      pr p (fun x => W x = 0) := by
    refine pr_mono hp hp1 fun x hx => ?_
    refine le_antisymm ?_ (hW0 x)
    refine Finset.sum_nonpos fun S _ => ?_
    split_ifs with h
    · exact absurd (hG S x h.2) hx
    · exact le_refl 0
  refine hsub.trans (hmain.trans ?_)
  rw [← hEY2]
  have hden : ((1 - ε) * EY) ^ 2 ≤ ex p W ^ 2 :=
    pow_le_pow_left₀ (by positivity) hEW' 2
  have hnum0 : 0 ≤ ex p (fun x => W x ^ 2) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (wt_nonneg hp hp1 x) (sq_nonneg _)
  have : ex p (fun x => W x ^ 2) / ex p W ^ 2 ≤
      ex p (fun x => Y x ^ 2) / ((1 - ε) ^ 2 * EY ^ 2) := by
    rw [← mul_pow]
    exact div_le_div₀ (hnum0.trans hW2) hW2 (by positivity) hden
  linarith

/-- **Conditioning on the arrows that end in `S`** (the class `a = Z(S) \ S` is then fixed):
if for every possible class `a` of `c` points a failure event `Fail a`, on the arrows that do not
end in `S`, has probability at most `ε`, and outside it the set is good, then
`Pr(P ∧ ¬ good) ≤ ε Pr(P)` for the pre-event `P = s055F'' c S`. -/
theorem s059_bad_le (hp : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset (Fin n)) (c : ℕ)
    (Good : (Fin n × Fin n → Bool) → Prop) (Fail : Finset (Fin n) → (Fin n × Fin n → Bool) → Prop)
    (hdep : ∀ a, Disjoint a S → DependsOn (Fail a) {i : Fin n × Fin n | i.2 ∈ S}ᶜ)
    (hgood : ∀ x, s055F'' c S x → ¬ Fail (s055cls x S) x → Good x)
    {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ a : Finset (Fin n), Disjoint a S → a.card = c → pr p (Fail a) ≤ ε) :
    pr p (fun x => s055F'' c S x ∧ ¬ Good x) ≤ ε * pr p (s055F'' c S) := by
  classical
  have h := s055_pr_condition_mul hp hp1 (K := ({i | i.2 ∈ S} : Set (Fin n × Fin n)))
    (s055F'' c S) (s055_dep_F'' c S) (fun x => s055cls x S) (fun x y h => s055_dep_cls S h)
    (fun a : Finset (Fin n) => Disjoint a S ∧ a.card = c) Fail
    (fun a ha => hdep a ha.1) hε0 (fun a ha => hε a ha.1 ha.2)
  refine le_trans (pr_mono hp hp1 fun x hx => ?_) (h.trans (le_of_eq (mul_comm _ _)))
  refine ⟨hx.1, ⟨?_, hx.1.2⟩, ?_⟩
  · exact Finset.disjoint_left.2 fun u hu huS => (s055_mem_cls.1 hu).2 huS
  · by_contra hF; exact hx.2 (hgood x hx.1 hF)

end SecondMoment

/-- The second-moment ratio of `W''`: `E[W''²]/E[W'']²`, `W''` the number of independent
`k`-sets whose class `Z(S) \ S` has `c` points. -/
noncomputable def s059ratio (p : ℝ) (n k c : ℕ) : ℝ :=
  (∑ S ∈ (univ : Finset (Fin n)).powersetCard k,
    ∑ S' ∈ (univ : Finset (Fin n)).powersetCard k,
      pr p (fun x => s055F'' c S x ∧ s055F'' c S' x)) /
    (∑ S ∈ (univ : Finset (Fin n)).powersetCard k, pr p (s055F'' c S)) ^ 2

/-- **The reduction of Theorem 59 (first four frames) to the second moment of `W''`.** Let
`k(n)`, `c(n)` be sizes, and for each candidate set `S` and class `a` let `Fail n S a` be an
event on the arrows that do not end in `S`, with probability at most `ε n → 0`, outside which
an independent `k`-set with class `a` is good; good sets give a partition. If the second-moment
ratio of `W''` tends to `1`, the frame is present. -/
theorem s059_present_of_W''_core (hp0 : 0 < p) (hp1 : p < 1) (RF : F → F → Prop)
    (Good : (n : ℕ) → (Fin n × Fin n → Bool) → Finset (Fin n) → Prop)
    (hG : ∀ n x S, Good n x S → MapsOnto (fun u v : Fin n => x (u, v) = true) RF)
    (Fail : (n : ℕ) → Finset (Fin n) → Finset (Fin n) → (Fin n × Fin n → Bool) → Prop)
    (k c : ℕ → ℕ) (ε : ℕ → ℝ)
    (hdep : ∀ n (S a : Finset (Fin n)), Disjoint a S →
      DependsOn (Fail n S a) {i : Fin n × Fin n | i.2 ∈ S}ᶜ)
    (hgood : ∀ᶠ n in atTop, ∀ x (S : Finset (Fin n)), S.card = k n → s055F'' (c n) S x →
      ¬ Fail n S (s055cls x S) x → Good n x S)
    (hfail : ∀ᶠ n in atTop, ∀ S a : Finset (Fin n), S.card = k n → Disjoint a S →
      a.card = c n → pr p (Fail n S a) ≤ ε n)
    (hε : Tendsto ε atTop (𝓝 0)) (hε0all : ∀ n, 0 ≤ ε n)
    (hpos : ∀ᶠ n : ℕ in atTop,
      0 < ∑ S ∈ (univ : Finset (Fin n)).powersetCard (k n), pr p (s055F'' (c n) S))
    (hsm : Tendsto (fun n => s059ratio p n (k n) (c n)) atTop (𝓝 1)) :
    Modal.Present p RF := by
  classical
  have hbound : ∀ᶠ n : ℕ in atTop,
      pr p (fun x : Fin n × Fin n → Bool =>
        ¬ MapsOnto (fun u v : Fin n => x (u, v) = true) RF) ≤
      s059ratio p n (k n) (c n) / (1 - ε n) ^ 2 - 1 := by
    filter_upwards [hfail, hgood, hpos, hε.eventually (gt_mem_nhds one_pos)] with n hf hgd hps hε1
    have hε0 : 0 ≤ ε n := hε0all n
    have hbad : ∀ S ∈ (univ : Finset (Fin n)).powersetCard (k n),
        pr p (fun x => s055F'' (c n) S x ∧ ¬ Good n x S) ≤ ε n * pr p (s055F'' (c n) S) := by
      intro S hS
      have hSk := (mem_powersetCard.1 hS).2
      exact s059_bad_le hp0.le hp1.le S (c n) (fun x => Good n x S) (Fail n S)
        (fun a ha => hdep n S a ha) (fun x hx hF => hgd x S hSk hx hF) hε0
        (fun a had hac => hf S a hSk had hac)
    have := s059_second_moment hp0.le hp1.le RF (fun S x => Good n x S) (fun S x h => hG n x S h)
      _ (s055F'' (c n)) hε1 hbad hps
    refine this.trans (le_of_eq ?_)
    have : (1 - ε n) ≠ 0 := by linarith
    unfold s059ratio
    field_simp
  unfold Modal.Present
  have hlim : Tendsto (fun n : ℕ => s059ratio p n (k n) (c n) / (1 - ε n) ^ 2 - 1) atTop
      (𝓝 0) := by
    have h3 : Tendsto (fun n => (1 - ε n) ^ 2) atTop (𝓝 1) := by
      have := ((tendsto_const_nhds (x := (1 : ℝ))).sub hε).pow 2
      simpa using this
    have := (hsm.div h3 one_ne_zero).sub_const 1
    simpa using this
  have hnot : Tendsto (fun n => pr p (fun x : Fin n × Fin n → Bool =>
      ¬ MapsOnto (fun u v : Fin n => x (u, v) = true) RF)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun n => pr_nonneg hp0.le hp1.le _) hbound
  have e : ∀ n, prob p (fun E : Config n => MapsOnto (rel E) RF) =
      1 - pr p (fun x : Fin n × Fin n → Bool =>
        ¬ MapsOnto (fun u v : Fin n => x (u, v) = true) RF) := by
    intro n
    rw [prob_eq_pr]
    have := pr_add_not (p := p) (fun x : Fin n × Fin n → Bool =>
      MapsOnto (fun u v : Fin n => x (u, v) = true) RF)
    have h' : pr p (fun x : Fin n × Fin n → Bool =>
        MapsOnto (rel (fun u v => x (u, v))) RF) =
        pr p (fun x : Fin n × Fin n → Bool =>
          MapsOnto (fun u v : Fin n => x (u, v) = true) RF) := rfl
    linarith
  simp only [e]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hnot

/-- **The reduction of Theorem 59 (first four frames) to the second moment of `W''`.** Let
`k(n)`, `c(n)` be sizes, and for each candidate set `S` and class `a` let `Fail n S a` be an
event on the arrows that do not end in `S`, with probability at most `ε n → 0`, outside which
an independent `k`-set with class `a` is good; good sets give a partition. If `E W'' > 0` and
the second-moment ratio of `W''` tends to `1`, the frame is present. -/
theorem s059_present_of_W'' (hp0 : 0 < p) (hp1 : p < 1) (RF : F → F → Prop)
    (Good : (n : ℕ) → (Fin n × Fin n → Bool) → Finset (Fin n) → Prop)
    (hG : ∀ n x S, Good n x S → MapsOnto (fun u v : Fin n => x (u, v) = true) RF)
    (Fail : (n : ℕ) → Finset (Fin n) → Finset (Fin n) → (Fin n × Fin n → Bool) → Prop)
    (k c : ℕ → ℕ) (ε : ℕ → ℝ)
    (hdep : ∀ n (S a : Finset (Fin n)), Disjoint a S →
      DependsOn (Fail n S a) {i : Fin n × Fin n | i.2 ∈ S}ᶜ)
    (hgood : ∀ᶠ n in atTop, ∀ x (S : Finset (Fin n)), S.card = k n → s055F'' (c n) S x →
      ¬ Fail n S (s055cls x S) x → Good n x S)
    (hfail : ∀ᶠ n in atTop, ∀ S a : Finset (Fin n), S.card = k n → Disjoint a S →
      a.card = c n → pr p (Fail n S a) ≤ ε n)
    (hε : Tendsto ε atTop (𝓝 0))
    (hpos : ∀ᶠ n : ℕ in atTop,
      0 < ∑ S ∈ (univ : Finset (Fin n)).powersetCard (k n), pr p (s055F'' (c n) S))
    (hsm : Tendsto (fun n => s059ratio p n (k n) (c n)) atTop (𝓝 1)) :
    Modal.Present p RF := by
  refine s059_present_of_W''_core hp0 hp1 RF Good hG Fail k c (fun n => max (ε n) 0) hdep hgood
    ?_ ?_ (fun n => le_max_right _ _) hpos hsm
  · filter_upwards [hfail] with n h S a h1 h2 h3 using (h S a h1 h2 h3).trans (le_max_left _ _)
  · simpa using hε.max (tendsto_const_nhds (x := (0 : ℝ)))

/-! ## Columns: points that receive no arrow from a set -/

section Cols

variable {n : ℕ} {p : ℝ}

lemma s059_pr_noFrom (v : Fin n) (T : Finset (Fin n)) :
    pr p (fun x : Fin n × Fin n → Bool => ∀ u ∈ T, x (u, v) = false) = (1 - p) ^ T.card := by
  have hinj : Function.Injective (fun u : Fin n => (u, v)) := fun u u' h => by
    simpa using congrArg Prod.fst h
  rw [← Finset.card_image_of_injective T hinj, ← pr_allFalse]
  exact pr_congr fun x => by simp

lemma s059_pr_noFrom_two {v w : Fin n} (hvw : v ≠ w) (T : Finset (Fin n)) :
    pr p (fun x : Fin n × Fin n → Bool => (∀ u ∈ T, x (u, v) = false) ∧
      ∀ u ∈ T, x (u, w) = false) = ((1 - p) ^ T.card) ^ 2 := by
  have hc : (T ×ˢ ({v, w} : Finset (Fin n))).card = 2 * T.card := by
    rw [Finset.card_product, Finset.card_pair hvw, mul_comm]
  rw [← pow_mul, mul_comm, ← hc, ← pr_allFalse]
  refine pr_congr fun x => ?_
  simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, and_imp,
    Prod.forall]
  constructor
  · rintro ⟨h1, h2⟩ u a hu ha
    rcases ha with rfl | rfl
    · exact h1 u hu
    · exact h2 u hu
  · intro h
    exact ⟨fun u hu => h u v hu (Or.inl rfl), fun u hu => h u w hu (Or.inr rfl)⟩

/-- The count `|{v ∈ R : v receives no arrow from T}|` concentrates (Chebyshev). -/
lemma s059_cheb_cols (hp : 0 ≤ p) (hp1 : p ≤ 1) (R T : Finset (Fin n)) {s : ℝ} (hs : 0 < s) :
    pr p (fun x => s ≤ |((R.filter fun v => ∀ u ∈ T, x (u, v) = false).card : ℝ) -
      R.card * (1 - p) ^ T.card|) ≤ R.card * (1 - p) ^ T.card / s ^ 2 :=
  s055_cheb hp hp1 R (fun v x => ∀ u ∈ T, x (u, v) = false) (pow_nonneg (by linarith) _)
    (fun v _ => s059_pr_noFrom v T) (fun _ _ _ _ hvw => s059_pr_noFrom_two hvw T) hs

/-- Union bound over the points of `U`: one of them sends no arrow into `T`, with `q^{|T|}`
bounded by `q^t` for a real `t ≤ |T|`. -/
lemma s059_pr_exists_noSee (hp : 0 ≤ p) (hp1 : p < 1) (U T : Finset (Fin n)) {t : ℝ}
    (ht : t ≤ T.card) :
    pr p (fun x => ∃ u ∈ U, ¬ s055Sees x u T) ≤ U.card * (1 - p) ^ t := by
  refine (s055_pr_exists_noSee hp hp1.le U T).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge (by linarith) (by linarith) ht

/-- Outside a deviation event the count lies in `((1-δ)μ, (1+δ)μ)`. -/
lemma s059_dev_le {μ δ X : ℝ} (h : ¬ (δ * μ ≤ |X - μ|)) :
    (1 - δ) * μ < X ∧ X < (1 + δ) * μ := by
  rw [not_le, abs_lt] at h
  constructor <;> linarith [h.1, h.2]

/-- One stage of a staged exposure: a random set `g x` read off the coordinates in `K`, and for
each admissible value `a` an event `F a` on the other coordinates. -/
lemma s059_stage {ι : Type*} [Fintype ι] [DecidableEq ι] (hp : 0 ≤ p) (hp1 : p ≤ 1)
    {K : Set ι} {α : Type*} (g : (ι → Bool) → α)
    (hg : ∀ x y, (∀ i ∈ K, x i = y i) → g x = g y) (G : α → Prop) (F : α → (ι → Bool) → Prop)
    (hF : ∀ a, G a → DependsOn (F a) Kᶜ) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ a, G a → pr p (F a) ≤ ε) :
    pr p (fun x => G (g x) ∧ F (g x) x) ≤ ε := by
  have h := s055_pr_condition_mul hp hp1 (fun _ => True) (fun _ _ _ => Iff.rfl) g hg G F hF hε0 hε
  rw [pr_true, one_mul] at h
  exact le_trans (le_of_eq (pr_congr fun x => by simp)) h

/-- Chebyshev for the points of `R` that send no arrow into `T`, deviation `δ μ`. -/
lemma s059_dev_rows (hp : 0 ≤ p) (hp1 : p ≤ 1) (R T : Finset (Fin n)) {δ : ℝ} (hδ : 0 < δ)
    (hμ : 0 < R.card * (1 - p) ^ T.card) :
    pr p (fun x => δ * (R.card * (1 - p) ^ T.card) ≤
      |((R.filter fun u => ∀ v ∈ T, x (u, v) = false).card : ℝ) - R.card * (1 - p) ^ T.card|) ≤
      1 / (δ ^ 2 * (R.card * (1 - p) ^ T.card)) := by
  refine (s055_cheb_rows hp hp1 R T (mul_pos hδ hμ)).trans (le_of_eq ?_)
  field_simp

/-- Chebyshev for the points of `R` that receive no arrow from `T`, deviation `δ μ`. -/
lemma s059_dev_cols (hp : 0 ≤ p) (hp1 : p ≤ 1) (R T : Finset (Fin n)) {δ : ℝ} (hδ : 0 < δ)
    (hμ : 0 < R.card * (1 - p) ^ T.card) :
    pr p (fun x => δ * (R.card * (1 - p) ^ T.card) ≤
      |((R.filter fun v => ∀ u ∈ T, x (u, v) = false).card : ℝ) - R.card * (1 - p) ^ T.card|) ≤
      1 / (δ ^ 2 * (R.card * (1 - p) ^ T.card)) := by
  refine (s059_cheb_cols hp hp1 R T (mul_pos hδ hμ)).trans (le_of_eq ?_)
  field_simp

lemma s059_card_compl_union {S a : Finset (Fin n)} (h : Disjoint a S) :
    ((S ∪ a)ᶜ.card : ℝ) = n - S.card - a.card := by
  have h1 : (S ∪ a)ᶜ.card + (S ∪ a).card = n := by
    rw [add_comm, Finset.card_add_card_compl, Fintype.card_fin]
  rw [Finset.card_union_of_disjoint h.symm] at h1
  have : ((S ∪ a)ᶜ.card : ℝ) + (S.card + a.card) = n := by exact_mod_cast h1
  linarith

lemma s059_card_compl_union3 {S a b : Finset (Fin n)} (h : Disjoint a S)
    (hb : b ⊆ (S ∪ a)ᶜ) :
    ((S ∪ a ∪ b)ᶜ.card : ℝ) = n - S.card - a.card - b.card := by
  have hd : Disjoint (S ∪ a) b := Finset.disjoint_left.2 fun u hu hub =>
    Finset.mem_compl.1 (hb hub) hu
  have h1 : (S ∪ a ∪ b)ᶜ.card + (S ∪ a ∪ b).card = n := by
    rw [add_comm, Finset.card_add_card_compl, Fintype.card_fin]
  rw [Finset.card_union_of_disjoint hd, Finset.card_union_of_disjoint h.symm] at h1
  have : ((S ∪ a ∪ b)ᶜ.card : ℝ) + (S.card + a.card + b.card) = n := by exact_mod_cast h1
  linarith

lemma s059_qpow_anti (hp : 0 ≤ p) (hp1 : p < 1) {s t : ℝ} (h : s ≤ t) :
    (1 - p) ^ t ≤ (1 - p) ^ s :=
  Real.rpow_le_rpow_of_exponent_ge (by linarith) (by linarith) h

lemma s059_dep_or {ι : Type*} {A B : (ι → Bool) → Prop} {K : Set ι} (hA : DependsOn A K)
    (hB : DependsOn B K) : DependsOn (fun x => A x ∨ B x) K := fun x y h =>
  or_congr (hA x y h) (hB x y h)

/-- "Some point of `U` sends no arrow into `T`" depends on the arrows from `U` into `T`. -/
lemma s059_dep_exNoSee (U T : Finset (Fin n)) :
    DependsOn (fun x => ∃ u ∈ U, ¬ s055Sees x u T) {i | i.1 ∈ U ∧ i.2 ∈ T} := fun x y h =>
  exists_congr fun u => and_congr_right fun hu => not_congr
    (exists_congr fun v => and_congr_right fun hv => by rw [h (u, v) ⟨hu, hv⟩])

end Cols

/-! ## Clusters shared by the frames -/

section Shared

variable {n : ℕ}

/-- The points of `R` that receive no arrow from `T`. -/
def s059NoFrom (x : Fin n × Fin n → Bool) (T R : Finset (Fin n)) : Finset (Fin n) :=
  R.filter fun v => ∀ u ∈ T, x (u, v) = false

/-- `Z(C) \ (S ∪ C)` for `C = Z(S) \ S`. -/
def s059P1 (x : Fin n × Fin n → Bool) (S : Finset (Fin n)) : Finset (Fin n) :=
  s055Z x (s055cls x S) \ (S ∪ s055cls x S)

lemma s059_disj_cls (x : Fin n × Fin n → Bool) (S : Finset (Fin n)) :
    Disjoint S (s055cls x S) :=
  Finset.disjoint_right.2 fun _ hu => (s055_mem_cls.1 hu).2

lemma s059_disj_P1 (x : Fin n × Fin n → Bool) (S : Finset (Fin n)) :
    Disjoint (S ∪ s055cls x S) (s059P1 x S) :=
  Finset.disjoint_right.2 fun _ hu => (Finset.mem_sdiff.1 hu).2

lemma s059_disj_noFrom (x : Fin n × Fin n → Bool) (T R : Finset (Fin n)) :
    Disjoint Rᶜ (s059NoFrom x T R) :=
  Finset.disjoint_right.2 fun _ hu h => (Finset.mem_compl.1 h) (Finset.mem_filter.1 hu).1

lemma s059_dep_noFrom (T R : Finset (Fin n)) {x y : Fin n × Fin n → Bool}
    (h : ∀ i ∈ {i : Fin n × Fin n | i.1 ∈ T ∧ i.2 ∈ R}, x i = y i) :
    s059NoFrom x T R = s059NoFrom y T R :=
  Finset.filter_congr fun v hv => forall₂_congr fun u hu => by rw [h (u, v) ⟨hu, hv⟩]

end Shared

/-! ## Sizes at `p = 1/2` -/

section Sizes

/-- `L = log₂ n`. -/
noncomputable def s059L (n : ℕ) : ℝ := Real.logb 2 n

/-- The size `c` with `w/2 < n 2^{-c} ≤ w`: `c = ⌈L - log₂ w⌉`. -/
noncomputable def s059cw (n : ℕ) (w : ℝ) : ℕ := ⌈s059L n - Real.logb 2 w⌉₊

lemma s059_two_pow_L {n : ℕ} (hn : 1 ≤ n) : (2 : ℝ) ^ s059L n = n := by
  unfold s059L
  rw [Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast hn)]

lemma s059_half_pow (c : ℕ) : (1 / 2 : ℝ) ^ c = (2 : ℝ) ^ (-(c : ℝ)) := by
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]

/-- The window: `w/(2n) < 2^{-c} ≤ w/n`. -/
lemma s059_window {n : ℕ} (hn : 1 ≤ n) {w : ℝ} (hw : 0 < w) (hwL : Real.logb 2 w < s059L n) :
    w / (2 * n) < (1 / 2 : ℝ) ^ s059cw n w ∧ (1 / 2 : ℝ) ^ s059cw n w ≤ w / n := by
  set y := s059L n - Real.logb 2 w with hy
  have hy0 : 0 < y := by linarith
  have hc1 : y ≤ (s059cw n w : ℝ) := Nat.le_ceil y
  have hc2 : (s059cw n w : ℝ) < y + 1 := Nat.ceil_lt_add_one hy0.le
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have e : (2 : ℝ) ^ (-y) = w / n := by
    rw [hy, neg_sub, Real.rpow_sub (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hw,
      s059_two_pow_L hn]
  rw [s059_half_pow]
  constructor
  · have : (2 : ℝ) ^ (-(y + 1)) < (2 : ℝ) ^ (-(s059cw n w : ℝ)) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    rw [neg_add, Real.rpow_add (by norm_num), e, Real.rpow_neg_one] at this
    calc w / (2 * n) = w / n * 2⁻¹ := by field_simp
      _ < _ := this
  · rw [← e]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

lemma s059_tendsto_L : Tendsto s059L atTop atTop :=
  (Real.tendsto_logb_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop

lemma s059_half_rpow (x : ℝ) : (1 / 2 : ℝ) ^ x = (2 : ℝ) ^ (-x) := by
  rw [Real.rpow_neg (by norm_num), one_div, Real.inv_rpow (by norm_num)]

/-- `n 2^{-x} ≤ 2^{-L/4}` when `x ≥ 5L/4`. -/
lemma s059_n_half_le {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 5 / 4 * s059L n ≤ x) :
    (n : ℝ) * (1 / 2 : ℝ) ^ x ≤ (2 : ℝ) ^ (-(s059L n / 4)) := by
  rw [s059_half_rpow, ← s059_two_pow_L hn, ← Real.rpow_add (by norm_num)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- The limit used for all four frames: `12 L² 2^{-L/4} + 32/L → 0`. -/
lemma s059_tendsto_g : Tendsto (fun L : ℝ => 12 * L ^ 2 * (2 : ℝ) ^ (-(L / 4)) + 32 / L) atTop
    (𝓝 0) := by
  have h1 : Tendsto (fun L : ℝ => L ^ 2 * (2 : ℝ) ^ (-(L / 4))) atTop (𝓝 0) := by
    have hb : 0 < Real.log 2 / 4 := by positivity
    have := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      (tendsto_id.const_mul_atTop hb)
    have e : ∀ L : ℝ, L ^ 2 * (2 : ℝ) ^ (-(L / 4)) =
        (4 / Real.log 2) ^ 2 * ((Real.log 2 / 4 * L) ^ 2 * Real.exp (-(Real.log 2 / 4 * L))) := by
      intro L
      rw [Real.rpow_def_of_pos (by norm_num)]
      have : Real.log 2 ≠ 0 := by positivity
      field_simp
    simp only [e]
    simpa using this.const_mul ((4 / Real.log 2) ^ 2)
  have h2 : Tendsto (fun L : ℝ => 32 / L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  simpa [mul_assoc] using (h1.const_mul 12).add h2

/-- `c ≤ L`, `c ≥ 1` for `c = ⌈L - log₂ w⌉` with `2 ≤ w < n`. -/
lemma s059_cw_bounds {n : ℕ} {w : ℝ} (hw : 2 ≤ w) (hwL : Real.logb 2 w < s059L n) :
    1 ≤ s059cw n w ∧ (s059cw n w : ℝ) ≤ s059L n := by
  have h1 : 1 ≤ Real.logb 2 w := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]; simpa using hw
  have hy0 : 0 < s059L n - Real.logb 2 w := by linarith
  refine ⟨Nat.one_le_iff_ne_zero.2 fun h => ?_, ?_⟩
  · have := Nat.le_ceil (s059L n - Real.logb 2 w)
    rw [show ⌈s059L n - Real.logb 2 w⌉₊ = s059cw n w from rfl, h] at this
    push_cast at this; linarith
  · have := Nat.ceil_lt_add_one hy0.le
    rw [show ⌈s059L n - Real.logb 2 w⌉₊ = s059cw n w from rfl] at this
    linarith

/-- Eventually `L ≥ 128` and `L² ≤ 2^{L/4}`; hence `128 L ≤ n`. -/
lemma s059_eventually_L : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 128 ≤ s059L n ∧
    s059L n ^ 2 * (2 : ℝ) ^ (-(s059L n / 4)) ≤ 1 ∧ 128 * s059L n ≤ n := by
  have h1 : Tendsto (fun L : ℝ => L ^ 2 * (2 : ℝ) ^ (-(L / 4))) atTop (𝓝 0) := by
    have hb : 0 < Real.log 2 / 4 := by positivity
    have := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      (tendsto_id.const_mul_atTop hb)
    have e : ∀ L : ℝ, L ^ 2 * (2 : ℝ) ^ (-(L / 4)) =
        (4 / Real.log 2) ^ 2 * ((Real.log 2 / 4 * L) ^ 2 * Real.exp (-(Real.log 2 / 4 * L))) := by
      intro L
      rw [Real.rpow_def_of_pos (by norm_num)]
      have : Real.log 2 ≠ 0 := by positivity
      field_simp
    simp only [e]
    simpa using this.const_mul ((4 / Real.log 2) ^ 2)
  have hA := (s059_tendsto_L.eventually (h1.eventually (ge_mem_nhds one_pos)))
  have hB := s059_tendsto_L.eventually_ge_atTop 128
  filter_upwards [hA, hB, eventually_ge_atTop 1] with n h1 h2 hn
  refine ⟨hn, h2, h1, ?_⟩
  have hu : (2 : ℝ) ^ (-(s059L n / 4)) > 0 := by positivity
  have hL2 : s059L n ^ 2 ≤ (2 : ℝ) ^ (s059L n / 4) := by
    rw [Real.rpow_neg (by norm_num)] at h1
    rwa [mul_inv_le_iff₀ (by positivity), one_mul] at h1
  have h3 : (2 : ℝ) ^ (s059L n / 4) ≤ n := by
    rw [← s059_two_pow_L hn]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  nlinarith

/-- `L^j 2^{-aL} → 0`. -/
lemma s059_tendsto_pow_two (j : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun L : ℝ => L ^ j * (2 : ℝ) ^ (-(a * L))) atTop (𝓝 0) := by
  have hb : 0 < a * Real.log 2 := by positivity
  have := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).comp
    (tendsto_id.const_mul_atTop hb)
  have e : ∀ L : ℝ, L ^ j * (2 : ℝ) ^ (-(a * L)) =
      (1 / (a * Real.log 2)) ^ j * ((a * Real.log 2 * L) ^ j *
        Real.exp (-(a * Real.log 2 * L))) := by
    intro L
    rw [Real.rpow_def_of_pos (by norm_num)]
    have : a * Real.log 2 ≠ 0 := hb.ne'
    have h : (1 / (a * Real.log 2)) ^ j * (a * Real.log 2 * L) ^ j = L ^ j := by
      rw [← mul_pow]; congr 1; field_simp
    rw [← mul_assoc, h]
    congr 2; ring
  simp only [e]
  simpa using this.const_mul ((1 / (a * Real.log 2)) ^ j)

/-- `n 2^{-x} ≤ 2^{-aL}` when `x ≥ (1 + a) L`. -/
lemma s059_n_half_le' {n : ℕ} (hn : 1 ≤ n) {a x : ℝ} (hx : (1 + a) * s059L n ≤ x) :
    (n : ℝ) * (1 / 2 : ℝ) ^ x ≤ (2 : ℝ) ^ (-(a * s059L n)) := by
  rw [s059_half_rpow, ← s059_two_pow_L hn, ← Real.rpow_add (by norm_num)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- Eventually `L ≥ 128`, `64 L³ ≤ n` and `128 L ≤ n`. -/
lemma s059_eventually_L3 : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 128 ≤ s059L n ∧
    64 * s059L n ^ 3 ≤ n ∧ 128 * s059L n ≤ n ∧
    64 * s059L n ^ 3 ≤ (2 : ℝ) ^ (1 / 8 * s059L n) := by
  have h1 := s059_tendsto_pow_two 3 (by norm_num : (0 : ℝ) < 1 / 8)
  have hA := (s059_tendsto_L.eventually (h1.eventually (ge_mem_nhds
    (by norm_num : (0 : ℝ) < 1 / 64))))
  have hB := s059_tendsto_L.eventually_ge_atTop 128
  filter_upwards [hA, hB, eventually_ge_atTop 1] with n h1 h2 hn
  have hL0 : 0 < s059L n := by linarith
  have hL3 : 64 * s059L n ^ 3 ≤ (2 : ℝ) ^ (1 / 8 * s059L n) := by
    rw [Real.rpow_neg (by norm_num)] at h1
    rw [mul_inv_le_iff₀ (by positivity)] at h1
    linarith
  have h3 : (2 : ℝ) ^ (1 / 8 * s059L n) ≤ n := by
    rw [← s059_two_pow_L hn]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  refine ⟨hn, h2, by linarith, ?_, hL3⟩
  have h4 : 1 ≤ s059L n ^ 2 := by nlinarith
  have : 128 * s059L n ≤ 64 * s059L n ^ 3 := by nlinarith
  linarith

end Sizes

end Modal.Random
