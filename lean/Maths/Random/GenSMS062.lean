import Maths.Random.GenSMMoment
import Maths.Random.S062Asym

/-!
# GenSM, part 3: the old machinery (`S062Data`) is an instance

A determined configuration of `Maths/Random/S062*.lean` (`S062Data`, valid) is a family of
specifications (`gsm062Spec`): support `U(ω)`, no prescribed present arrows, the forbidden arrows
`A ω` absent, and the requirement `r` "every point outside `U(ω)` has an arrow into (or from)
the class `ω (rq r).1`". A good configuration satisfies its specification (`gsm062_holds`).

Re-derived from the framework (statements identical to the old ones, proofs only through
`GenSM`):

* `gsm062_pr_pair_le` = `s062_pr_pair_le` for `S062Data` (Step 1 for two configurations);
* `gsm062_pr_close_le` = `s062_pr_close_le` for `S062Data` (one configuration and an
  independent set);
* `gsm062_sum_uniq` = `s062_sum_uniq` (uniqueness is multiplicity `1`);
* `gsm062_present_of_ratio` = `s062_present_of_ratio`.

These are the only probabilistic inputs of `s062_ex_W_sq_le` and `s062_present_half`; the rest
of `S062Moment`/`S062Ratio`/`S062Asym` is counting and real analysis, and goes through
unchanged if these four are replaced by their `GenSM` versions (not re-run here: the files are
not modified).
-/

namespace Modal.GenSM

open Finset Filter Topology Modal.Random Modal.S045

variable {n m R : ℕ} {p : ℝ}

/-- The specification of a determined configuration. -/
def gsm062Spec (D : S062Data n m R) (ω : Fin m → Finset (Fin n)) : Spec n where
  U := s062U ω
  Pos := ∅
  Neg := D.A ω
  R := R
  req r := ⟨(D.rq r).2, ω (D.rq r).1, s062U ω⟩

lemma gsm062_valid {D : S062Data n m R} (hD : D.Valid) {ω : Fin m → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n D.s) : (gsm062Spec D ω).Valid where
  pos_sub := empty_subset _
  neg_sub := hD.A_sub ω hω
  X_sub _ := s062_sub_U ω _
  disj := disjoint_empty_left _

lemma gsm062_H (D : S062Data n m R) (ω : Fin m → Finset (Fin n)) (v : Fin n) (r : Fin R) :
    ((gsm062Spec D ω).req r).H v = s062H D.rq ω v r := rfl

lemma gsm062_act {D : S062Data n m R} {ω : Fin m → Finset (Fin n)} {v : Fin n}
    (hv : v ∉ s062U ω) : (gsm062Spec D ω).act v = univ := by
  ext r; simp [Spec.act, gsm062Spec, hv]

/-- A good configuration satisfies its specification. -/
theorem gsm062_holds {D : S062Data n m R} (hD : D.Valid) {ω : Fin m → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n D.s) {x : Fin n × Fin n → Bool} (hg : D.Good ω x) :
    (gsm062Spec D ω).Holds x := by
  refine ⟨⟨fun i hi => absurd hi (notMem_empty i), hD.good_A ω hω x hg⟩, fun v r hr => ?_⟩
  have hv : v ∉ s062U ω := (mem_filter.1 hr).2
  exact hD.good_E ω hω x hg v hv r

/-- `Pr(E_v) = e₀` at an outside point. -/
lemma gsm062_pr_E {D : S062Data n m R} (hD : D.Valid) {ω : Fin m → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n D.s) {v : Fin n} (hv : v ∉ s062U ω) :
    pr p ((gsm062Spec D ω).E v) = s062e0 (1 - p) D.s D.rq := by
  rw [gsm_pr_E_eq, gsm062_act hv]
  · unfold s062e0
    refine Finset.prod_congr rfl fun r _ => ?_
    simp only [gsm062Spec]
    rw [(s062_mem_cfg.1 hω).1]
  · intro r _ r' _ hrr'
    refine gsm_H_disj _ _ (fun h => hv (s062_sub_U ω _ h)) fun _ => ?_
    have hne : (D.rq r).1 ≠ (D.rq r').1 ∨ (D.rq r).2 ≠ (D.rq r').2 := by
      by_contra h; push Not at h
      exact hrr' (hD.rq_inj (Prod.ext h.1 h.2))
    rcases hne with h | h
    · exact (s062_mem_cfg.1 hω).2 _ _ h
    · exfalso; exact h (by assumption)

/-- **`s062_pr_pair_le`, from the framework.** -/
theorem gsm062_pr_pair_le (hp : 0 ≤ p) (hp1 : p ≤ 1) {D : S062Data n m R} (hD : D.Valid)
    {ω ω' : Fin m → Finset (Fin n)} (hω : ω ∈ s062Cfg n D.s) (hω' : ω' ∈ s062Cfg n D.s) :
    pr p (fun x => D.Good ω x ∧ D.Good ω' x) ≤
      (1 - p) ^ (D.A ω ∪ D.A ω').card *
        ∏ v ∈ univ \ (s062U ω ∪ s062U ω'),
          (s062e0 (1 - p) D.s D.rq ^ 2 +
            ∑ rs : Fin R × Fin R, (1 - p) ^ (s062H D.rq ω v rs.1 ∪ s062H D.rq ω' v rs.2).card) := by
  set σ := gsm062Spec D ω
  set σ' := gsm062Spec D ω'
  have h1 := gsm_pr_pair_le hp hp1 σ σ' (gsm062_valid hD hω) (gsm062_valid hD hω')
  have h2 : pr p (fun x => σ.Pre x ∧ σ'.Pre x) = (1 - p) ^ (D.A ω ∪ D.A ω').card := by
    rw [gsm_pr_pre_pair σ σ' (by simp [σ, σ', gsm062Spec])]
    simp [σ, σ', gsm062Spec]
  refine (pr_mono hp hp1 fun x ⟨h, h'⟩ => ⟨gsm062_holds hD hω h, gsm062_holds hD hω' h'⟩).trans
    (h1.trans (le_of_eq ?_))
  rw [h2]
  congr 1
  refine Finset.prod_congr rfl fun v hv => ?_
  have hvU : v ∉ s062U ω := fun h => (mem_sdiff.1 hv).2 (mem_union_left _ h)
  have hvU' : v ∉ s062U ω' := fun h => (mem_sdiff.1 hv).2 (mem_union_right _ h)
  rw [gsm062_pr_E hD hω hvU, gsm062_pr_E hD hω' hvU', gsm062_act hvU, gsm062_act hvU', sq,
    ← Finset.sum_product']
  rfl

/-- **`s062_pr_close_le`, from the framework**: one configuration and an independent set. -/
theorem gsm062_pr_close_le (hp : 0 ≤ p) (hp1 : p ≤ 1) {D : S062Data n m R} (hD : D.Valid)
    {ω : Fin m → Finset (Fin n)} (hω : ω ∈ s062Cfg n D.s) (S' : Finset (Fin n)) :
    pr p (fun x => D.Good ω x ∧ Ind S' x) ≤
      (1 - p) ^ (D.A ω ∪ S' ×ˢ S').card *
        s062e0 (1 - p) D.s D.rq ^ (univ \ (s062U ω ∪ S')).card := by
  set σ := gsm062Spec D ω
  let σ' : Spec n := ⟨S', ∅, S' ×ˢ S', 0, Fin.elim0⟩
  have hv' : σ'.Valid := ⟨empty_subset _, subset_rfl, fun r => r.elim0, disjoint_empty_left _⟩
  have h1 := gsm_pr_holds_pre_le hp hp1 σ σ' (gsm062_valid hD hω) hv'
  have h2 : pr p (fun x => σ.Pre x ∧ σ'.Pre x) = (1 - p) ^ (D.A ω ∪ S' ×ˢ S').card := by
    rw [gsm_pr_pre_pair σ σ' (by simp [σ, σ', gsm062Spec])]
    simp [σ, σ', gsm062Spec]
  refine (pr_mono hp hp1 fun x ⟨h, h'⟩ => ⟨gsm062_holds hD hω h,
    fun i hi => absurd hi (notMem_empty i), h'⟩).trans (h1.trans (le_of_eq ?_))
  rw [h2, Finset.prod_congr rfl fun v hv => gsm062_pr_E (p := p) hD hω
    (fun h => (mem_sdiff.1 hv).2 (mem_union_left _ h)), Finset.prod_const]
  rfl

/-- **`s062_sum_uniq`, from the framework**: uniqueness is multiplicity `1`. -/
theorem gsm062_sum_uniq {ι : Type*} (hp : 0 ≤ p) (hp1 : p ≤ 1) (J : Finset ι)
    (A D : (Fin n × Fin n → Bool) → Prop) (B : ι → (Fin n × Fin n → Bool) → Prop)
    (huniq : ∀ x, ∀ j ∈ J, ∀ j' ∈ J, B j x → B j' x → j = j') (hD : ∀ x, ∀ j ∈ J, B j x → D x) :
    ∑ j ∈ J, pr p (fun x => A x ∧ B j x) ≤ pr p (fun x => A x ∧ D x) := by
  have h := gsm_close_le hp hp1 J (fun _ => (1 : ℝ)) B (fun _ => ()) {()}
    (fun _ => ((1 : ℕ) : ℝ)) (fun _ => D) A J subset_rfl (fun _ _ => mem_singleton_self _)
    (fun _ _ => zero_le_one) fun κ _ x =>
      gsm_mult_of_unique J B (fun _ => ()) κ D (fun j hj x _ hb => hD x j hj hb)
        (fun j hj j' hj' x _ _ hb hb' => huniq x j hj j' hj' hb hb') x
  simpa using h

/-- **`s062_present_of_ratio`, from the framework.** -/
theorem gsm062_present_of_ratio {F : Type*} (RF : F → F → Prop) (hp : 0 < p) (hp1 : p < 1)
    (D : (n : ℕ) → S062Data n m R) (Ev : (n : ℕ) → (Fin n × Fin n → Bool) → Prop)
    (hmap : ∀ᶠ n in atTop, ∀ x, ∀ ω ∈ s062Cfg n (D n).s, (D n).Good ω x → Ev n x →
      Modal.MapsOnto (fun u v : Fin n => x (u, v) = true) RF)
    (hpos : ∀ᶠ n : ℕ in atTop, 0 < ex p (s062W (D n)))
    (G : ℕ → ℝ) (hG : ∀ᶠ n : ℕ in atTop,
      ex p (fun x => s062W (D n) x ^ 2) / ex p (s062W (D n)) ^ 2 ≤ G n)
    (hG1 : Tendsto G atTop (𝓝 1))
    (hEv : Tendsto (fun n => pr p (fun x : Fin n × Fin n → Bool => ¬ Ev n x)) atTop (𝓝 0)) :
    Modal.Present p RF := by
  have e : ∀ n, s062W (D n) = gsm_W (s062Cfg n (D n).s) (fun _ => 1) (D n).Good := fun n => by
    funext x; unfold s062W gsm_W; simp
  refine gsm_present_of_ratio RF hp hp1 (fun n => s062W (D n)) Ev ?_ hpos G hG hG1 hEv
  filter_upwards [hmap] with n hm x hx he
  rw [e n] at hx
  obtain ⟨ω, hω, hg⟩ := gsm_W_ne_zero hx
  exact hm x ω hω hg he

end Modal.GenSM
