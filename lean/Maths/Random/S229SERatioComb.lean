import Mathlib

/-!
# S229SE: the combinatorics of the likelihood ratio of case (iii) (Theorem 14.29, Lemma 3)

Pure inequalities about sums over subsets of a finite set `G` with `N = |G|` points, used in
`S229SERatio.lean` for `s229se_Piece3Ratio`. No probability here. With
`bin(N, a, g) = ∑_{j ≤ N} C(N,j) a^j (1-a)^{N-j} g(j)` (`s229sr_bin`):

* `s229sr_J_le` (**the generic part**): if per-point weights `w_v(σ, σ')` (the joint law of
  "`v ∈ E`" and "`v ∈ E'`") are at most `e · L^{[σ ∧ σ']} · π(σ) π(σ')`, with `π` the
  Bernoulli(`a`) law and `L ≥ 1`, and `g`, `h ≥ 0` vanish above `M ≤ N`, then
  `∑_{S, S' ⊆ G} ∏_v w_v · g(|S|) h(|S'|) 16^{|S ∩ S'|}
     ≤ e^N (1 + (16L - 1)(M/N)²)^N bin(N,a,g) bin(N,a,h)`.
  Proof: compare with the product law point by point; expand
  `c^{|S∩S'|} = ∑_{T ⊆ S∩S'} (c-1)^{|T|}`; under the product law the two sums over `S ⊇ T` and
  `S' ⊇ T` separate, and each is at most `(M/N)^{|T|} bin(N,a,·)`
  (`s229sr_sup_le`, from `C(N-t, j) N^t ≤ C(N, j+t) M^t` for `j + t ≤ M`).
* `s229sr_bin_shift` (**the size shift in the window**): if `g ≥ 0` vanishes above `M < N`, then
  `bin(N, a, g(· + s)) ≤ (M/((N-M)a))^s bin(N, a, g)` (from
  `C(N,j)(N-M)^s ≤ C(N,j+s) M^s` for `j + s ≤ M`).
* `s229sr_bin_mono` (**fewer trials**): `(1-a)^{N₀-N} bin(N,a,g) ≤ bin(N₀,a,g)` for `N ≤ N₀`.
* `s229sr_spec_sum` (**the special points**):
  `∑_{R ⊆ H} ∏_{v ∈ H} (β or 1-β) z^{|R|} = (1 - β + βz)^{|H|}`.

## Not formalised

Nothing is left out; these are complete statements.
-/

namespace Modal.S229S

open Finset

/-! ## Binomial coefficients -/

lemma s229sr_sub_mul_le (m N t : ℕ) (h : m ≤ N) : (m - t) * N ≤ (N - t) * m := by
  rcases le_or_gt t m with ht | ht
  · rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_comm N m]
    have : t * m ≤ t * N := Nat.mul_le_mul_left t h
    omega
  · rw [Nat.sub_eq_zero_of_le ht.le, zero_mul]
    exact Nat.zero_le _

/-- `C(m,t) N^t ≤ C(N,t) m^t` for `m ≤ N`. -/
lemma s229sr_choose_ratio {m N : ℕ} (h : m ≤ N) (t : ℕ) :
    m.choose t * N ^ t ≤ N.choose t * m ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have e1 := Nat.choose_succ_right_eq m t
    have e2 := Nat.choose_succ_right_eq N t
    have key : m.choose (t + 1) * N ^ (t + 1) * (t + 1) ≤
        N.choose (t + 1) * m ^ (t + 1) * (t + 1) := by
      calc m.choose (t + 1) * N ^ (t + 1) * (t + 1)
          = (m.choose t * N ^ t) * ((m - t) * N) := by
            rw [pow_succ]
            calc m.choose (t + 1) * (N ^ t * N) * (t + 1)
                = (m.choose (t + 1) * (t + 1)) * (N ^ t * N) := by ring
              _ = _ := by rw [e1]; ring
        _ ≤ (N.choose t * m ^ t) * ((N - t) * m) :=
            Nat.mul_le_mul ih (s229sr_sub_mul_le m N t h)
        _ = N.choose (t + 1) * m ^ (t + 1) * (t + 1) := by
            rw [pow_succ]
            calc N.choose t * m ^ t * ((N - t) * m)
                = (N.choose t * (N - t)) * (m ^ t * m) := by ring
              _ = _ := by rw [← e2]; ring
    exact Nat.le_of_mul_le_mul_right key (Nat.succ_pos t)

/-- `C(N-t, j) N^t ≤ C(N, j+t) M^t` for `j + t ≤ M ≤ N`. -/
lemma s229sr_choose_sub {N M t j : ℕ} (hM : M ≤ N) (hj : j + t ≤ M) :
    (N - t).choose j * N ^ t ≤ N.choose (j + t) * M ^ t := by
  have htN : t ≤ N := by omega
  have hc := Nat.choose_mul (n := N) (k := j + t) (s := t) (Nat.le_add_left t j)
  rw [Nat.add_sub_cancel] at hc
  have hpos : 0 < N.choose t := Nat.choose_pos htN
  have h1 := s229sr_choose_ratio (m := j + t) (N := N) (by omega) t
  have h2 : (j + t) ^ t ≤ M ^ t := Nat.pow_le_pow_left hj t
  have key : (N - t).choose j * N ^ t * N.choose t ≤ N.choose (j + t) * M ^ t * N.choose t := by
    calc (N - t).choose j * N ^ t * N.choose t
        = (N.choose t * (N - t).choose j) * N ^ t := by ring
      _ = N.choose (j + t) * ((j + t).choose t * N ^ t) := by rw [← hc]; ring
      _ ≤ N.choose (j + t) * (N.choose t * (j + t) ^ t) := Nat.mul_le_mul_left _ h1
      _ ≤ N.choose (j + t) * (N.choose t * M ^ t) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)
      _ = N.choose (j + t) * M ^ t * N.choose t := by ring
  exact Nat.le_of_mul_le_mul_right key hpos

/-- `C(N, j) (N-M)^s ≤ C(N, j+s) M^s` for `j + s ≤ M`. -/
lemma s229sr_choose_shift {N M j : ℕ} (s : ℕ) (hj : j + s ≤ M) :
    N.choose j * (N - M) ^ s ≤ N.choose (j + s) * M ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have ih' := ih (by omega)
    have e := Nat.choose_succ_right_eq N (j + s)
    have h1 : N - M ≤ N - (j + s) := by omega
    have h2 : j + s + 1 ≤ M := by omega
    calc N.choose j * (N - M) ^ (s + 1) = (N.choose j * (N - M) ^ s) * (N - M) := by ring
      _ ≤ (N.choose (j + s) * M ^ s) * (N - (j + s)) := Nat.mul_le_mul ih' h1
      _ = (N.choose (j + s) * (N - (j + s))) * M ^ s := by ring
      _ = N.choose (j + s + 1) * (j + s + 1) * M ^ s := by rw [← e]
      _ ≤ N.choose (j + s + 1) * M * M ^ s :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2)
      _ = N.choose (j + (s + 1)) * M ^ (s + 1) := by rw [← add_assoc]; ring

/-! ## Sums over subsets -/

section sets

variable {α : Type*} [DecidableEq α]

/-- The binomial functional `bin(N, a, g) = ∑_{j ≤ N} C(N,j) a^j (1-a)^{N-j} g(j)`. -/
noncomputable def s229sr_bin (N : ℕ) (a : ℝ) (g : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range (N + 1), (N.choose j : ℝ) * a ^ j * (1 - a) ^ (N - j) * g j

lemma s229sr_prod_ite {G S : Finset α} (h : S ⊆ G) (x y : ℝ) :
    ∏ v ∈ G, (if v ∈ S then x else y) = x ^ S.card * y ^ (G.card - S.card) := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.2 h]
  congr 2
  rw [← Finset.sdiff_eq_filter, Finset.card_sdiff_of_subset h]

/-- The sum over the subsets of `G` of a function of the size, with the product law. -/
lemma s229sr_sum_pow (G : Finset α) (a : ℝ) (g : ℕ → ℝ) :
    ∑ S ∈ G.powerset, (∏ v ∈ G, if v ∈ S then a else 1 - a) * g S.card =
      s229sr_bin G.card a g := by
  rw [Finset.sum_congr rfl fun S hS => by
    rw [s229sr_prod_ite (Finset.mem_powerset.1 hS)]]
  rw [Finset.sum_powerset_apply_card
    (fun j => a ^ j * (1 - a) ^ (G.card - j) * g j)]
  unfold s229sr_bin
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [nsmul_eq_mul]
  ring

/-- **The special points**: `∑_{R ⊆ H} ∏ (β or 1-β) z^{|R|} = (1 - β + βz)^{|H|}`. -/
lemma s229sr_spec_sum (H : Finset α) (β z : ℝ) :
    ∑ R ∈ H.powerset, (∏ v ∈ H, if v ∈ R then β else 1 - β) * z ^ R.card =
      (1 - β + β * z) ^ H.card := by
  rw [Finset.sum_congr rfl fun R hR => by
    rw [s229sr_prod_ite (Finset.mem_powerset.1 hR)]]
  rw [show 1 - β + β * z = β * z + (1 - β) by ring, ← Finset.sum_pow_mul_eq_add_pow]
  refine Finset.sum_congr rfl fun R _ => ?_
  rw [mul_pow]
  ring

/-- Reindexing a sum of nonnegative terms that vanish above `K`. -/
lemma s229sr_reindex (ψ : ℕ → ℝ) (hψ : ∀ j, 0 ≤ ψ j) (K t : ℕ) (hz : ∀ j, K < j → ψ j = 0) :
    ∑ j ∈ range (K + 1), ψ (j + t) ≤ ∑ j ∈ range (K + 1), ψ j := by
  have h1 : ∑ j ∈ range (K + 1), ψ (j + t) ≤ ∑ j ∈ range (t + (K + 1)), ψ j := by
    rw [Finset.sum_range_add ψ t (K + 1)]
    have : 0 ≤ ∑ x ∈ range t, ψ x := Finset.sum_nonneg fun j _ => hψ j
    have e : ∑ x ∈ range (K + 1), ψ (t + x) = ∑ x ∈ range (K + 1), ψ (x + t) :=
      Finset.sum_congr rfl fun x _ => by rw [add_comm]
    linarith
  have h2 : ∑ j ∈ range (t + (K + 1)), ψ j = ∑ j ∈ range (K + 1), ψ j := by
    symm
    refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun j _ hj => ?_
    exact hz j (by simp only [Finset.mem_range] at hj; omega)
  linarith

/-- The terms of `bin` vanish above `N`. -/
lemma s229sr_term_zero (N : ℕ) (a : ℝ) (g : ℕ → ℝ) (c : ℝ) (j : ℕ) (hj : N < j) :
    c * ((N.choose j : ℝ) * a ^ j * (1 - a) ^ (N - j) * g j) = 0 := by
  rw [Nat.choose_eq_zero_of_lt hj]; simp

/-- The sum over the supersets `S ⊇ T` in `G`, under the product law, of `g(|S|)`:
at most `(M/N)^{|T|} bin(N, a, g)` when `g ≥ 0` vanishes above `M ≤ N`. -/
lemma s229sr_sup_le (G T : Finset α) (hT : T ⊆ G) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (g : ℕ → ℝ) (hg : ∀ j, 0 ≤ g j) {M : ℕ} (hM : M ≤ G.card) (hN : 0 < G.card)
    (hsupp : ∀ j, M < j → g j = 0) :
    ∑ S ∈ G.powerset, (if T ⊆ S then (∏ v ∈ G, if v ∈ S then a else 1 - a) * g S.card else 0) ≤
      ((M : ℝ) / G.card) ^ T.card * s229sr_bin G.card a g := by
  set N := G.card with hNdef
  set t := T.card with htdef
  have htN : t ≤ N := Finset.card_le_card hT
  have ha1' : 0 ≤ 1 - a := by linarith
  -- the supersets of `T` are the sets `S' ∪ T` with `S' ⊆ G \ T`
  rw [← Finset.sum_filter]
  have hbij : ∑ S ∈ G.powerset.filter (fun S => T ⊆ S),
      (∏ v ∈ G, if v ∈ S then a else 1 - a) * g S.card =
      ∑ S' ∈ (G \ T).powerset, a ^ (S'.card + t) * (1 - a) ^ (N - (S'.card + t)) *
        g (S'.card + t) := by
    refine Finset.sum_nbij' (fun S => S \ T) (fun S' => S' ∪ T) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powerset] at hS
      simp only [Finset.mem_powerset]
      exact Finset.sdiff_subset_sdiff hS.1 le_rfl
    · intro S' hS'
      simp only [Finset.mem_powerset] at hS'
      simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.union_subset (hS'.trans Finset.sdiff_subset) hT,
        Finset.subset_union_right⟩
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powerset] at hS
      exact Finset.sdiff_union_of_subset hS.2
    · intro S' hS'
      simp only [Finset.mem_powerset] at hS'
      exact Finset.union_sdiff_cancel_right (Finset.disjoint_of_subset_left hS'
        Finset.sdiff_disjoint)
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powerset] at hS
      have hc : (S \ T).card + t = S.card := by
        rw [Finset.card_sdiff_of_subset hS.2]
        have := Finset.card_le_card hS.2
        omega
      rw [hc, s229sr_prod_ite hS.1]
  rw [hbij, Finset.sum_powerset_apply_card
    (fun j => a ^ (j + t) * (1 - a) ^ (N - (j + t)) * g (j + t)),
    Finset.card_sdiff_of_subset hT]
  -- termwise comparison, then reindexing
  set ψ : ℕ → ℝ := fun j => ((M : ℝ) / N) ^ t *
    ((N.choose j : ℝ) * a ^ j * (1 - a) ^ (N - j) * g j) with hψ
  have hψ0 : ∀ j, 0 ≤ ψ j := fun j => by
    simp only [hψ]
    have := hg j
    positivity
  have hterm : ∀ j ∈ range (N - t + 1), (N - t).choose j •
      (a ^ (j + t) * (1 - a) ^ (N - (j + t)) * g (j + t)) ≤ ψ (j + t) := by
    intro j _
    rw [nsmul_eq_mul]
    simp only [hψ]
    by_cases hjM : j + t ≤ M
    · have hc := s229sr_choose_sub (N := N) hM hjM
      have hc' : ((N - t).choose j : ℝ) ≤ ((M : ℝ) / N) ^ t * (N.choose (j + t) : ℝ) := by
        have hNpos : (0 : ℝ) < (N : ℝ) ^ t := by positivity
        rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ hNpos]
        exact_mod_cast (by linarith [hc] : (N - t).choose j * N ^ t ≤
          N.choose (j + t) * M ^ t).trans (le_of_eq (Nat.mul_comm _ _))
      have hx : 0 ≤ a ^ (j + t) * (1 - a) ^ (N - (j + t)) * g (j + t) := by
        have := hg (j + t); positivity
      calc ((N - t).choose j : ℝ) * (a ^ (j + t) * (1 - a) ^ (N - (j + t)) * g (j + t))
          ≤ ((M : ℝ) / N) ^ t * (N.choose (j + t) : ℝ) *
              (a ^ (j + t) * (1 - a) ^ (N - (j + t)) * g (j + t)) :=
            mul_le_mul_of_nonneg_right hc' hx
        _ = _ := by ring
    · rw [hsupp (j + t) (by omega)]; simp
  calc ∑ j ∈ range (N - t + 1), (N - t).choose j •
        (a ^ (j + t) * (1 - a) ^ (N - (j + t)) * g (j + t))
      ≤ ∑ j ∈ range (N - t + 1), ψ (j + t) := Finset.sum_le_sum hterm
    _ ≤ ∑ j ∈ range (N + 1), ψ (j + t) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
          fun j _ _ => hψ0 _
    _ ≤ ∑ j ∈ range (N + 1), ψ j :=
        s229sr_reindex ψ hψ0 N t fun j hj => s229sr_term_zero N a g _ j hj
    _ = ((M : ℝ) / N) ^ t * s229sr_bin N a g := by
        simp only [hψ, s229sr_bin, Finset.mul_sum]

/-- `c^{|S ∩ S'|}` expanded over the subsets `T ⊆ S ∩ S'`, and the order of summation
exchanged. -/
lemma s229sr_expand (G : Finset α) (u v : Finset α → ℝ) (c : ℝ) :
    ∑ S ∈ G.powerset, ∑ S' ∈ G.powerset, u S * v S' * c ^ (S ∩ S').card =
      ∑ T ∈ G.powerset, (c - 1) ^ T.card *
        ((∑ S ∈ G.powerset, if T ⊆ S then u S else 0) *
          ∑ S' ∈ G.powerset, if T ⊆ S' then v S' else 0) := by
  have hc : ∀ S ∈ G.powerset, ∀ S' ∈ G.powerset, c ^ (S ∩ S').card =
      ∑ T ∈ G.powerset, if T ⊆ S ∧ T ⊆ S' then (c - 1) ^ T.card else 0 := by
    intro S hS S' _
    have hS := Finset.mem_powerset.1 hS
    rw [← Finset.sum_filter]
    have hf : G.powerset.filter (fun T => T ⊆ S ∧ T ⊆ S') = (S ∩ S').powerset := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_inter_iff]
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨h.1.trans hS, h⟩
    rw [hf]
    have := Finset.sum_pow_mul_eq_add_pow (c - 1) 1 (S ∩ S')
    simp only [one_pow, mul_one, sub_add_cancel] at this
    exact this.symm
  calc ∑ S ∈ G.powerset, ∑ S' ∈ G.powerset, u S * v S' * c ^ (S ∩ S').card
      = ∑ S ∈ G.powerset, ∑ S' ∈ G.powerset, ∑ T ∈ G.powerset,
          (c - 1) ^ T.card * ((if T ⊆ S then u S else 0) * (if T ⊆ S' then v S' else 0)) := by
        refine Finset.sum_congr rfl fun S hS => Finset.sum_congr rfl fun S' hS' => ?_
        rw [hc S hS S' hS', Finset.mul_sum]
        refine Finset.sum_congr rfl fun T _ => ?_
        by_cases h1 : T ⊆ S <;> by_cases h2 : T ⊆ S' <;> simp [h1, h2]; ring
    _ = ∑ T ∈ G.powerset, ∑ S ∈ G.powerset, ∑ S' ∈ G.powerset,
          (c - 1) ^ T.card * ((if T ⊆ S then u S else 0) * (if T ⊆ S' then v S' else 0)) := by
        exact (Finset.sum_congr rfl fun S _ => Finset.sum_comm).trans Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.mul_sum]

/-- **The generic part.** -/
theorem s229sr_J_le (G : Finset α) (w : α → Bool → Bool → ℝ) {a e L : ℝ} (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) (he : 0 ≤ e) (hL : 1 ≤ L) (hw0 : ∀ v ∈ G, ∀ σ σ', 0 ≤ w v σ σ')
    (hw : ∀ v ∈ G, ∀ σ σ', w v σ σ' ≤
      e * (if σ && σ' then L else 1) * (if σ then a else 1 - a) * (if σ' then a else 1 - a))
    (g h : ℕ → ℝ) (hg : ∀ j, 0 ≤ g j) (hh : ∀ j, 0 ≤ h j) {M : ℕ} (hM : M ≤ G.card)
    (hN : 0 < G.card) (hgs : ∀ j, M < j → g j = 0) (hhs : ∀ j, M < j → h j = 0) :
    ∑ S ∈ G.powerset, ∑ S' ∈ G.powerset,
        (∏ v ∈ G, w v (decide (v ∈ S)) (decide (v ∈ S'))) * g S.card * h S'.card *
          (16 : ℝ) ^ (S ∩ S').card ≤
      e ^ G.card * (1 + (16 * L - 1) * ((M : ℝ) / G.card) ^ 2) ^ G.card *
        s229sr_bin G.card a g * s229sr_bin G.card a h := by
  set P : Finset α → ℝ := fun S => ∏ v ∈ G, if v ∈ S then a else 1 - a with hP
  have hP0 : ∀ S, 0 ≤ P S := fun S => Finset.prod_nonneg fun v _ => by
    split_ifs <;> linarith
  -- step 1: compare with the product law
  have hstep1 : ∀ S ∈ G.powerset, ∀ S' ∈ G.powerset,
      (∏ v ∈ G, w v (decide (v ∈ S)) (decide (v ∈ S'))) * g S.card * h S'.card *
        (16 : ℝ) ^ (S ∩ S').card ≤
      e ^ G.card * ((P S * g S.card) * (P S' * h S'.card) * (16 * L) ^ (S ∩ S').card) := by
    intro S hS S' hS'
    have hS := Finset.mem_powerset.1 hS
    have hprod : ∏ v ∈ G, w v (decide (v ∈ S)) (decide (v ∈ S')) ≤
        ∏ v ∈ G, (e * ((if v ∈ S ∩ S' then L else 1) *
          ((if v ∈ S then a else 1 - a) * (if v ∈ S' then a else 1 - a)))) := by
      refine Finset.prod_le_prod₀ (fun v hv => hw0 v hv _ _) fun v hv => ?_
      refine (hw v hv _ _).trans (le_of_eq ?_)
      by_cases h1 : v ∈ S <;> by_cases h2 : v ∈ S' <;> simp [h1, h2] <;> ring
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_mul_distrib,
      Finset.prod_ite_mem, Finset.prod_const, Finset.prod_mul_distrib,
      Finset.inter_eq_right.2 (Finset.inter_subset_left.trans hS)] at hprod
    have hx : 0 ≤ g S.card * h S'.card * (16 : ℝ) ^ (S ∩ S').card := by
      have := hg S.card; have := hh S'.card; positivity
    calc (∏ v ∈ G, w v (decide (v ∈ S)) (decide (v ∈ S'))) * g S.card * h S'.card *
          (16 : ℝ) ^ (S ∩ S').card
        = (∏ v ∈ G, w v (decide (v ∈ S)) (decide (v ∈ S'))) *
            (g S.card * h S'.card * (16 : ℝ) ^ (S ∩ S').card) := by ring
      _ ≤ (e ^ G.card * (L ^ (S ∩ S').card * (P S * P S'))) *
            (g S.card * h S'.card * (16 : ℝ) ^ (S ∩ S').card) :=
          mul_le_mul_of_nonneg_right hprod hx
      _ = _ := by rw [mul_pow]; ring
  -- step 2: expand and separate
  have hL16 : 0 ≤ 16 * L - 1 := by linarith
  have hX : ∀ T ∈ G.powerset, ∀ f : ℕ → ℝ, (∀ j, 0 ≤ f j) → (∀ j, M < j → f j = 0) →
      0 ≤ ∑ S ∈ G.powerset, (if T ⊆ S then P S * f S.card else 0) ∧
      ∑ S ∈ G.powerset, (if T ⊆ S then P S * f S.card else 0) ≤
        ((M : ℝ) / G.card) ^ T.card * s229sr_bin G.card a f := by
    intro T hT f hf hfs
    refine ⟨Finset.sum_nonneg fun S _ => ?_,
      s229sr_sup_le G T (Finset.mem_powerset.1 hT) ha0 ha1 f hf hM hN hfs⟩
    split_ifs
    · exact mul_nonneg (hP0 S) (hf _)
    · exact le_rfl
  have hbin : ∀ f : ℕ → ℝ, (∀ j, 0 ≤ f j) → 0 ≤ s229sr_bin G.card a f := fun f hf =>
    Finset.sum_nonneg fun j _ => by
      have := hf j; have : 0 ≤ 1 - a := by linarith
      positivity
  calc ∑ S ∈ G.powerset, ∑ S' ∈ G.powerset,
        (∏ v ∈ G, w v (decide (v ∈ S)) (decide (v ∈ S'))) * g S.card * h S'.card *
          (16 : ℝ) ^ (S ∩ S').card
      ≤ ∑ S ∈ G.powerset, ∑ S' ∈ G.powerset,
          e ^ G.card * ((P S * g S.card) * (P S' * h S'.card) * (16 * L) ^ (S ∩ S').card) :=
        Finset.sum_le_sum fun S hS => Finset.sum_le_sum fun S' hS' => hstep1 S hS S' hS'
    _ = e ^ G.card * ∑ T ∈ G.powerset, (16 * L - 1) ^ T.card *
          ((∑ S ∈ G.powerset, if T ⊆ S then P S * g S.card else 0) *
            ∑ S' ∈ G.powerset, if T ⊆ S' then P S' * h S'.card else 0) := by
        rw [← s229sr_expand G (fun S => P S * g S.card) (fun S' => P S' * h S'.card) (16 * L),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.mul_sum]
    _ ≤ e ^ G.card * ∑ T ∈ G.powerset, (16 * L - 1) ^ T.card *
          ((((M : ℝ) / G.card) ^ T.card * s229sr_bin G.card a g) *
            (((M : ℝ) / G.card) ^ T.card * s229sr_bin G.card a h)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun T hT => ?_) (by positivity)
        obtain ⟨h1, h2⟩ := hX T hT g hg hgs
        obtain ⟨h3, h4⟩ := hX T hT h hh hhs
        exact mul_le_mul_of_nonneg_left (mul_le_mul h2 h4 h3 (by
          have := hbin g hg; positivity)) (by positivity)
    _ = e ^ G.card * (1 + (16 * L - 1) * ((M : ℝ) / G.card) ^ 2) ^ G.card *
          s229sr_bin G.card a g * s229sr_bin G.card a h := by
        have := Finset.sum_pow_mul_eq_add_pow ((16 * L - 1) * ((M : ℝ) / G.card) ^ 2) 1 G
        simp only [one_pow, mul_one] at this
        rw [add_comm 1, ← this, mul_assoc, mul_assoc, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [mul_pow, ← pow_mul, mul_comm 2 T.card, pow_mul]
        ring

end sets

/-! ## The binomial functional: shifts and fewer trials -/

/-- **The size shift.** -/
theorem s229sr_bin_shift {N M : ℕ} (hMN : M < N) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (g : ℕ → ℝ) (hg : ∀ j, 0 ≤ g j) (hsupp : ∀ j, M < j → g j = 0) (s : ℕ) :
    s229sr_bin N a (fun j => g (j + s)) ≤
      ((M : ℝ) / ((N - M : ℕ) * a)) ^ s * s229sr_bin N a g := by
  have ha1' : 0 ≤ 1 - a := by linarith
  set ψ : ℕ → ℝ := fun j => ((M : ℝ) / ((N - M : ℕ) * a)) ^ s *
    ((N.choose j : ℝ) * a ^ j * (1 - a) ^ (N - j) * g j) with hψ
  have hNM : (0 : ℝ) < ((N - M : ℕ) : ℝ) := by
    have : 0 < N - M := by omega
    exact_mod_cast this
  have hψ0 : ∀ j, 0 ≤ ψ j := fun j => by
    simp only [hψ]; have := hg j; positivity
  have hterm : ∀ j ∈ range (N + 1), (N.choose j : ℝ) * a ^ j * (1 - a) ^ (N - j) * g (j + s) ≤
      ψ (j + s) := by
    intro j _
    simp only [hψ]
    by_cases hjM : j + s ≤ M
    · have hc := s229sr_choose_shift (N := N) s hjM
      have hc' : (N.choose j : ℝ) * ((N - M : ℕ) : ℝ) ^ s ≤ (N.choose (j + s) : ℝ) * M ^ s := by
        exact_mod_cast hc
      have hp : (1 - a) ^ (N - j) ≤ (1 - a) ^ (N - (j + s)) :=
        pow_le_pow_of_le_one ha1' (by linarith) (by omega)
      have hgx := hg (j + s)
      have e1 : ((M : ℝ) / ((N - M : ℕ) * a)) ^ s * a ^ (j + s) =
          ((M : ℝ) ^ s / ((N - M : ℕ) : ℝ) ^ s) * a ^ j := by
        rw [div_pow, mul_pow, pow_add]
        field_simp
      have hcm : (N.choose j : ℝ) ≤ (M : ℝ) ^ s / ((N - M : ℕ) : ℝ) ^ s *
          (N.choose (j + s) : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        linarith
      calc (N.choose j : ℝ) * a ^ j * (1 - a) ^ (N - j) * g (j + s)
          ≤ ((M : ℝ) ^ s / ((N - M : ℕ) : ℝ) ^ s * (N.choose (j + s) : ℝ)) * a ^ j *
              (1 - a) ^ (N - (j + s)) * g (j + s) := by gcongr
        _ = ((M : ℝ) / ((N - M : ℕ) * a)) ^ s * a ^ (j + s) * (N.choose (j + s) : ℝ) *
              (1 - a) ^ (N - (j + s)) * g (j + s) := by rw [e1]; ring
        _ = _ := by ring
    · rw [hsupp (j + s) (by omega)]
      simp
  calc s229sr_bin N a (fun j => g (j + s))
      ≤ ∑ j ∈ range (N + 1), ψ (j + s) := Finset.sum_le_sum hterm
    _ ≤ ∑ j ∈ range (N + 1), ψ j :=
        s229sr_reindex ψ hψ0 N s fun j hj => s229sr_term_zero N a g _ j hj
    _ = _ := by simp only [hψ, s229sr_bin, Finset.mul_sum]

/-- **Fewer trials.** -/
theorem s229sr_bin_mono {N N0 : ℕ} (h : N ≤ N0) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (g : ℕ → ℝ) (hg : ∀ j, 0 ≤ g j) :
    (1 - a) ^ (N0 - N) * s229sr_bin N a g ≤ s229sr_bin N0 a g := by
  have ha1' : 0 ≤ 1 - a := by linarith
  unfold s229sr_bin
  rw [Finset.mul_sum]
  calc ∑ j ∈ range (N + 1), (1 - a) ^ (N0 - N) *
        ((N.choose j : ℝ) * a ^ j * (1 - a) ^ (N - j) * g j)
      ≤ ∑ j ∈ range (N + 1), (N0.choose j : ℝ) * a ^ j * (1 - a) ^ (N0 - j) * g j := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjN : j ≤ N := by simp only [Finset.mem_range] at hj; omega
        have e : (1 - a) ^ (N0 - N) * (1 - a) ^ (N - j) = (1 - a) ^ (N0 - j) := by
          rw [← pow_add]; congr 1; omega
        have hc : (N.choose j : ℝ) ≤ (N0.choose j : ℝ) := by
          exact_mod_cast Nat.choose_le_choose j h
        have := hg j
        calc (1 - a) ^ (N0 - N) * ((N.choose j : ℝ) * a ^ j * (1 - a) ^ (N - j) * g j)
            = (N.choose j : ℝ) * a ^ j * ((1 - a) ^ (N0 - N) * (1 - a) ^ (N - j)) * g j := by
              ring
          _ = (N.choose j : ℝ) * a ^ j * (1 - a) ^ (N0 - j) * g j := by rw [e]
          _ ≤ _ := by gcongr
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
        fun j _ _ => by have := hg j; positivity

end Modal.S229S
