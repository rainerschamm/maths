import Maths.Random.S214Cond

/-!
# S214: the big blocks (the book's (h2))

`pattern bl v mo x`: `v` misses exactly the block `mo` of the family `bl` (none if `mo = none`).
For disjoint blocks the pattern of `v` has probability `tpat bl mo = ∏_k (2^{-|bl k|}` or
`1 - 2^{-|bl k|})` (`pr_pattern`), independently for different `v` (`pr_pattern_two`).

`Zc x a mo`: the points `v ∉ S` with `r → v` (`c = 1`), `a(v) = a` and the pattern `mo` for the
small blocks — the part of the book's `Z_a^m` with `c = 1` (`Zc_sub_Zs`). It is defined through
`C₀`, the set of the points with `c = 0`, so that, given `C₀`, it is a function of the arrows into
`S`, from `r`, and into `C₀` only (`ZcP`, `ZcP_dep`).

* `pr_B5`: given the sizes of the blocks and `|R_a| ≥ ρ`, some `Zc` has fewer than `N₀` points
  with probability at most `40/(ρ t)` (`t` a lower bound for the pattern probabilities and
  `2N₀ ≤ ρt`; Chebyshev for each of the ten big blocks);
* `pr_B6`: some point other than `r` misses some `Zc` while all have at least `N₀` points:
  `10 n 2^{-N₀}`.
-/

namespace Modal.S214

open Modal.Random Modal.S213 Finset
open Modal.S207 (St Rx Kfull Kin beta beta_pos s207_cheb)

variable {n : ℕ} {D : Finset (Fin n)} {r : Fin n}

/-- `v` misses exactly the block `mo`. -/
def pattern (bl : Bool × Bool → Finset (Fin n)) (v : Fin n) (mo : Option (Bool × Bool))
    (x : St n) : Prop :=
  ∀ k, (∀ w ∈ bl k, x (v, w) = false) ↔ mo = some k

/-- The probability of a pattern. -/
noncomputable def tpat (bl : Bool × Bool → Finset (Fin n)) (mo : Option (Bool × Bool)) : ℝ :=
  ∏ k : Bool × Bool, if mo = some k then (1 / 2) ^ (bl k).card else 1 - (1 / 2) ^ (bl k).card

lemma dep_pattern (bl : Bool × Bool → Finset (Fin n)) (v : Fin n) (mo : Option (Bool × Bool)) :
    Modal.Random.DependsOn (pattern bl v mo) ↑(({v} : Finset (Fin n)) ×ˢ univ.biUnion bl) := by
  intro x y h
  refine forall_congr' fun k => iff_congr (forall₂_congr fun w hw => ?_) Iff.rfl
  rw [h (v, w) (by
    simp only [coe_product, Set.mem_prod, coe_singleton, Set.mem_singleton_iff, mem_coe,
      mem_biUnion, mem_univ, true_and]
    exact ⟨k, hw⟩)]

lemma pr_pattern (bl : Bool × Bool → Finset (Fin n))
    (hd : ∀ k k', k ≠ k' → Disjoint (bl k) (bl k')) (v : Fin n) (mo : Option (Bool × Bool)) :
    pr (1 / 2) (pattern bl v mo) = tpat bl mo := by
  classical
  have hdep : ∀ k ∈ (univ : Finset (Bool × Bool)), Modal.Random.DependsOn
      (fun x : St n => (∀ w ∈ bl k, x (v, w) = false) ↔ mo = some k)
      ↑(({v} : Finset (Fin n)) ×ˢ bl k) := by
    intro k _ x y h
    exact iff_congr (forall₂_congr fun w hw => by rw [h (v, w) (by simp [hw])]) Iff.rfl
  have hdisj : ∀ k ∈ (univ : Finset (Bool × Bool)), ∀ k' ∈ (univ : Finset (Bool × Bool)),
      k ≠ k' → Disjoint (↑(({v} : Finset (Fin n)) ×ˢ bl k) : Set (Fin n × Fin n))
        ↑(({v} : Finset (Fin n)) ×ˢ bl k') := by
    intro k _ k' _ hkk
    rw [Finset.disjoint_coe, Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [mem_product] at h1 h2
    exact Finset.disjoint_left.1 (hd k k' hkk) h1.2 h2.2
  have := pr_forall_finset (p := (1 / 2 : ℝ)) (univ : Finset (Bool × Bool))
    (fun k (x : St n) => (∀ w ∈ bl k, x (v, w) = false) ↔ mo = some k) _ hdep hdisj
  rw [pr_congr (B := fun x => ∀ k ∈ (univ : Finset (Bool × Bool)),
    (∀ w ∈ bl k, x (v, w) = false) ↔ mo = some k) (fun x => by simp [pattern]), this, tpat]
  refine Finset.prod_congr rfl fun k _ => ?_
  by_cases hk : mo = some k
  · simp only [hk, iff_true, ↓reduceIte]
    exact pr_noArrow_from v (bl k)
  · simp only [hk, iff_false, ↓reduceIte]
    have := pr_add_not (p := (1 / 2 : ℝ)) (fun x : St n => ∀ w ∈ bl k, x (v, w) = false)
    rw [pr_noArrow_from] at this
    linarith

lemma pr_pattern_two (bl : Bool × Bool → Finset (Fin n))
    (hd : ∀ k k', k ≠ k' → Disjoint (bl k) (bl k')) {u w : Fin n} (huw : u ≠ w)
    (mo : Option (Bool × Bool)) :
    pr (1 / 2) (fun x => pattern bl u mo x ∧ pattern bl w mo x) = tpat bl mo ^ 2 := by
  rw [pr_and (dep_pattern bl u mo) (dep_pattern bl w mo) (by
    rw [Finset.disjoint_coe, Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [mem_product, mem_singleton] at h1 h2
    exact huw (h1.1.symm.trans h2.1)), pr_pattern bl hd, pr_pattern bl hd, sq]

/-! ## The parametrised blocks -/

section param

variable (D r)

/-- The points with `c = 0`. -/
noncomputable def C0 (x : St n) : Finset (Fin n) := by
  classical exact (Sg D r)ᶜ.filter fun v => x (r, v) = false

open Classical in
/-- The small blocks, computed inside a given `C₀`. -/
noncomputable def blkP (C : Finset (Fin n)) (x : St n) (k : Bool × Bool) : Finset (Fin n) :=
  C.filter fun v => x (v, r) = k.2 ∧ (if k.1 then ¬ ev D x v ∧ bv D x v else ¬ bv D x v)

open Classical in
/-- The big blocks with `c = 1`, computed with a given `C₀`. -/
noncomputable def ZcP (C : Finset (Fin n)) (x : St n) (a : Bool) (mo : Option (Bool × Bool)) :
    Finset (Fin n) :=
  ((Sg D r)ᶜ \ C).filter fun v => x (v, r) = a ∧ pattern (blkP D r C x) v mo x

/-- The big blocks with `c = 1`. -/
noncomputable def Zc (x : St n) (a : Bool) (mo : Option (Bool × Bool)) : Finset (Fin n) :=
  ZcP D r (C0 D r x) x a mo

end param

lemma mem_C0 {x : St n} {v : Fin n} : v ∈ C0 D r x ↔ v ∉ Sg D r ∧ x (r, v) = false := by
  classical
  unfold C0; rw [mem_filter, mem_compl]

lemma mem_blkP {C : Finset (Fin n)} {x : St n} {k : Bool × Bool} {v : Fin n} :
    v ∈ blkP D r C x k ↔ v ∈ C ∧ x (v, r) = k.2 ∧
      (if k.1 then ¬ ev D x v ∧ bv D x v else ¬ bv D x v) := by
  classical
  unfold blkP; rw [mem_filter]

lemma mem_ZcP {C : Finset (Fin n)} {x : St n} {a : Bool} {mo : Option (Bool × Bool)}
    {v : Fin n} : v ∈ ZcP D r C x a mo ↔
      (v ∉ Sg D r ∧ v ∉ C) ∧ x (v, r) = a ∧ pattern (blkP D r C x) v mo x := by
  classical
  unfold ZcP; rw [mem_filter, mem_sdiff, mem_compl]

lemma mem_Rset {x : St n} {a : Bool} {v : Fin n} :
    v ∈ Rset D r x a ↔ v ∉ Sg D r ∧ AR D r a v x := by
  classical
  unfold Rset; rw [mem_filter, mem_compl]

lemma blkP_C0 (x : St n) : blkP D r (C0 D r x) x = blk D r x := by
  classical
  funext k
  ext v
  rw [mem_blkP, mem_C0, mem_blk]
  tauto

lemma Zc_sub_Zs (x : St n) (a : Bool) (mo : Option (Bool × Bool)) :
    Zc D r x a mo ⊆ Zs D r x a mo := by
  classical
  intro v hv
  rw [Zc, mem_ZcP, mem_C0] at hv
  obtain ⟨⟨hvS, hrv⟩, hva, hpat⟩ := hv
  have hrv' : x (r, v) = true := by
    cases h : x (r, v)
    · exact absurd ⟨hvS, h⟩ hrv
    · rfl
  rw [blkP_C0] at hpat
  refine mem_Zs.2 ⟨hvS, fun ⟨k, hk⟩ => ?_, hva, hpat⟩
  rw [(mem_blk.1 hk).2.1] at hrv'; exact Bool.noConfusion hrv'

lemma Zc_r (x : St n) {a : Bool} {mo : Option (Bool × Bool)} {v : Fin n}
    (hv : v ∈ Zc D r x a mo) : x (r, v) = true := by
  rw [Zc, mem_ZcP, mem_C0] at hv
  cases h : x (r, v)
  · exact absurd ⟨hv.1.1, h⟩ hv.1.2
  · rfl

open Classical in
/-- On `E_τ`, `Zc` is the pattern-subset of `R_a`. -/
lemma Zc_eq (hE : Ev D r x) (a : Bool) (mo : Option (Bool × Bool)) :
    Zc D r x a mo = (Rset D r x a).filter fun v => pattern (blk D r x) v mo x := by
  classical
  ext v
  rw [Zc, mem_ZcP, mem_C0, mem_filter, mem_Rset, blkP_C0]
  constructor
  · rintro ⟨⟨hvS, hrv⟩, hva, hp⟩
    have hrv' : x (r, v) = true := by
      cases h : x (r, v)
      · exact absurd ⟨hvS, h⟩ hrv
      · rfl
    exact ⟨⟨hvS, hE.2 v (mem_compl.2 hvS), hrv', hva⟩, hp⟩
  · rintro ⟨⟨hvS, -, hrv, hva⟩, hp⟩
    exact ⟨⟨hvS, fun h => by rw [h.2] at hrv; exact Bool.noConfusion hrv⟩, hva, hp⟩

/-! ## (B5): the sizes of the big blocks -/

lemma Rset_dep (x y : St n) (h : ∀ i ∈ Kin (Sg D r), x i = y i) : Rset D r x = Rset D r y := by
  classical
  funext a
  unfold Rset
  refine Finset.filter_congr fun v hv => ?_
  exact dep_AR (D := D) (r := r) a v x y fun i hi => h i (by
    simp only [Kfull, coe_union, Set.mem_union, mem_coe, mem_product, mem_singleton] at hi
    rcases hi with ⟨-, h2⟩ | ⟨h1, -⟩
    · exact Or.inr h2
    · exact Or.inl h1)

open Classical in
/-- **(B5).** -/
theorem pr_B5 (s L M ρ N0 : ℕ) {t : ℝ} (ht : 0 < t)
    (htp : ∀ bl : Bool × Bool → Finset (Fin n), SizeOK s L M bl → ∀ mo, t ≤ tpat bl mo)
    (hN0 : 2 * (N0 : ℝ) ≤ ρ * t) (hρ : 0 < ρ) :
    pr (1 / 2) (fun x => Ev D r x ∧ (SizeOK s L M (blk D r x) ∧ ∀ a, ρ ≤ (Rset D r x a).card) ∧
      ∃ a ∈ (univ : Finset Bool), ∃ mo ∈ (univ : Finset (Option (Bool × Bool))),
        (((Rset D r x a).filter fun v => pattern (blk D r x) v mo x).card : ℝ) < N0) ≤
      pr (1 / 2) (Ev D r) * (10 * (4 / (ρ * t))) := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have key := s055_pr_condition_mul hp hp1 (K := Kin (Sg D r)) (Ev D r) dep_Ev
    (fun x => (blk D r x, Rset D r x)) (fun x y h => by rw [blk_dep x y h, Rset_dep x y h])
    (fun g => (SizeOK s L M g.1 ∧ BlkOK D r g.1) ∧ (∀ a, ρ ≤ (g.2 a).card) ∧
      ∀ a, g.2 a ⊆ (Sg D r)ᶜ)
    (fun g x => ∃ a ∈ (univ : Finset Bool), ∃ mo ∈ (univ : Finset (Option (Bool × Bool))),
      (((g.2 a).filter fun v => pattern g.1 v mo x).card : ℝ) < N0)
    (fun g hg => by
      intro x y h
      refine bex_congr' fun a _ => bex_congr' fun mo _ => ?_
      have : (g.2 a).filter (fun v => pattern g.1 v mo x) =
          (g.2 a).filter (fun v => pattern g.1 v mo y) := by
        refine Finset.filter_congr fun v hv => ?_
        refine dep_pattern g.1 v mo x y fun i hi => h i ?_
        simp only [coe_product, coe_singleton, Set.mem_prod, Set.mem_singleton_iff, mem_coe,
          mem_biUnion, mem_univ, true_and] at hi
        obtain ⟨h1, k, hk⟩ := hi
        simp only [Kin, Set.mem_compl_iff, Set.mem_setOf_eq, not_or]
        exact ⟨h1 ▸ mem_compl.1 (hg.2.2 a hv), mem_compl.1 (hg.1.2.1 k hk)⟩
      simp only [this])
    (ε := 10 * (4 / (ρ * t))) (by positivity) (fun g hg => by
      obtain ⟨⟨hs, hb⟩, hR, -⟩ := hg
      refine (pr_exists_le_c _ _ (a := 5 * (4 / (ρ * t))) fun a _ => ?_).trans
        (le_of_eq (by simp; ring))
      refine (pr_exists_le_c _ _ (a := 4 / (ρ * t)) fun mo _ => ?_).trans
        (le_of_eq (by simp))
      set R := g.2 a
      set tt := tpat g.1 mo
      have htt : t ≤ tt := htp g.1 hs mo
      have htt0 : 0 < tt := lt_of_lt_of_le ht htt
      have hR0 : (ρ : ℝ) ≤ R.card := by exact_mod_cast hR a
      have hRt : (ρ : ℝ) * t ≤ R.card * tt := mul_le_mul hR0 htt ht.le (by positivity)
      have hRt0 : 0 < (R.card : ℝ) * tt := lt_of_lt_of_le (by positivity) hRt
      have hC := s207_cheb R (fun _ => True) (fun v x => pattern g.1 v mo x) htt0.le
        (fun v _ => by
          rw [pr_congr (B := pattern g.1 v mo) (fun x => by simp), pr_pattern g.1 hb.2,
            pr_true, mul_one])
        (fun u _ w _ huw => by
          rw [pr_congr (B := fun x => pattern g.1 u mo x ∧ pattern g.1 w mo x)
            (fun x => by simp), pr_pattern_two g.1 hb.2 huw, pr_true, mul_one])
        (s := R.card * tt / 2) (by positivity)
      rw [pr_true, one_mul] at hC
      have hmono : pr (1 / 2) (fun x => (((R.filter fun v => pattern g.1 v mo x).card : ℝ) <
          N0)) ≤ pr (1 / 2) (fun x => True ∧ R.card * tt / 2 ≤
            |(((R.filter fun u => pattern g.1 u mo x).card : ℝ)) - R.card * tt|) := by
        refine pr_mono hp hp1 fun x hx => ⟨trivial, ?_⟩
        rw [abs_sub_comm, le_abs]
        left
        have : (N0 : ℝ) ≤ R.card * tt / 2 := by linarith
        linarith
      refine hmono.trans (hC.trans ?_)
      rw [div_pow, show (R.card * tt) ^ 2 / 2 ^ 2 = (R.card * tt) * (R.card * tt) / 4 by ring,
        div_div_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith)
  refine le_trans (pr_mono hp hp1 fun x hx => ?_) key
  exact ⟨hx.1, ⟨⟨hx.2.1.1, blk_OK x⟩, hx.2.1.2, fun a v hv => (mem_filter.1 hv).1⟩, hx.2.2⟩

/-! ## (B6): every point sees every big block -/

/-- The second-stage coordinates. -/
def K1 (D : Finset (Fin n)) (r : Fin n) (C : Finset (Fin n)) : Set (Fin n × Fin n) :=
  KA D r ∪ {i | i.2 ∈ C}

lemma C0_dep (x y : St n) (h : ∀ i ∈ KA D r, x i = y i) : C0 D r x = C0 D r y := by
  classical
  unfold C0
  exact Finset.filter_congr fun v _ => by rw [h (r, v) (Or.inr rfl)]

lemma ZcP_dep (C : Finset (Fin n)) (hC : C ⊆ (Sg D r)ᶜ) (x y : St n)
    (h : ∀ i ∈ K1 D r C, x i = y i) : ZcP D r C x = ZcP D r C y := by
  classical
  have hb : blkP D r C x = blkP D r C y := by
    funext k
    unfold blkP
    refine Finset.filter_congr fun v hv => ?_
    have h2 : x (v, r) = y (v, r) := h _ (Or.inl (Or.inl r_mem_Sg))
    have hb : bv D x v ↔ bv D y v := by
      unfold bv
      exact exists_congr fun d => and_congr_right fun hd => by
        rw [h (v, d) (Or.inl (Or.inl (D_sub_Sg hd)))]
    have he : ev D x v ↔ ev D y v := by
      unfold ev
      exact exists_congr fun d => and_congr_right fun hd => by
        rw [h (d, v) (Or.inr hv)]
    simp only [h2, hb, he]
  funext a mo
  unfold ZcP
  refine Finset.filter_congr fun v hv => ?_
  have h2 : x (v, r) = y (v, r) := h _ (Or.inl (Or.inl r_mem_Sg))
  rw [hb, h2]
  refine and_congr_right fun _ => forall_congr' fun k => iff_congr (forall₂_congr
    fun w hw => ?_) Iff.rfl
  have hwC : w ∈ C := by unfold blkP at hw; exact (mem_filter.1 hw).1
  rw [h (v, w) (Or.inr hwC)]

/-- **(B6).** -/
theorem pr_B6 (N0 : ℕ) :
    pr (1 / 2) (fun x => Ev D r x ∧ (∀ a mo, N0 ≤ (Zc D r x a mo).card) ∧
      ∃ y ∈ univ.erase r, ∃ a ∈ (univ : Finset Bool),
        ∃ mo ∈ (univ : Finset (Option (Bool × Bool))),
          ∀ z ∈ Zc D r x a mo, x (y, z) = false) ≤
      pr (1 / 2) (Ev D r) * (n * 10 * (1 / 2) ^ N0) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have key := pr_condition2 (K0 := KA D r) (Ev D r) dep_Ev_KA (C0 D r)
    (fun x y h => C0_dep x y h) (K1 D r) (fun C => Set.subset_union_left)
    (fun C x => if C ⊆ (Sg D r)ᶜ then ZcP D r C x else fun _ _ => ∅)
    (fun C x y h => by
      split_ifs with hC
      · exact ZcP_dep C hC x y h
      · rfl)
    (fun C Z => C ⊆ (Sg D r)ᶜ ∧ (∀ a mo, Z a mo ⊆ (Sg D r)ᶜ \ C) ∧ ∀ a mo, N0 ≤ (Z a mo).card)
    (fun C Z x => ∃ y ∈ univ.erase r, ∃ a ∈ (univ : Finset Bool),
        ∃ mo ∈ (univ : Finset (Option (Bool × Bool))), ∀ z ∈ Z a mo, x (y, z) = false)
    (fun C Z hG => by
      intro x y h
      refine bex_congr' fun u hu => bex_congr' fun a _ => bex_congr' fun mo _ =>
        forall₂_congr fun z hz => ?_
      rw [h (u, z) ?_]
      have hz' := hG.2.1 a mo hz
      rw [mem_sdiff, mem_compl] at hz'
      simp only [K1, KA, Set.mem_compl_iff, Set.mem_union, Set.mem_setOf_eq, not_or]
      exact ⟨⟨hz'.1, (mem_erase.1 hu).1⟩, hz'.2⟩)
    (ε := n * 10 * (1 / 2) ^ N0) (by positivity) (fun C Z hG => by
      refine (pr_exists_le_c _ _ (a := 10 * (1 / 2) ^ N0) fun u _ => ?_).trans ?_
      · refine (pr_exists_le_c _ _ (a := 5 * (1 / 2) ^ N0) fun a _ => ?_).trans
          (le_of_eq (by simp; ring))
        refine (pr_exists_le_c _ _ (a := (1 / 2) ^ N0) fun mo _ => ?_).trans
          (le_of_eq (by simp))
        rw [pr_noArrow_from]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (hG.2.2 a mo)
      · have : ((univ.erase r).card : ℝ) ≤ n := by
          exact_mod_cast (card_erase_le).trans (by simp)
        have : (0 : ℝ) ≤ 10 * (1 / 2) ^ N0 := by positivity
        nlinarith)
  have hC0 : ∀ x : St n, C0 D r x ⊆ (Sg D r)ᶜ := fun x v hv => by
    exact mem_compl.2 (mem_C0.1 hv).1
  refine le_trans (pr_mono hp hp1 fun x hx => ?_) key
  simp only [hC0 x, ↓reduceIte]
  refine ⟨hx.1, ⟨trivial, fun a mo v hv => ?_, hx.2.1⟩, hx.2.2⟩
  rw [mem_ZcP] at hv
  exact mem_sdiff.2 ⟨mem_compl.2 hv.1.1, hv.1.2⟩

end Modal.S214
