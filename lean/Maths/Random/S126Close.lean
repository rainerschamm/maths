import Maths.Random.S126Step3

/-!
# S126, part 4: the close pairs

For a configuration `ω = (S, C, T)` and the configurations `ω' = (S', C', T')` with
`|S ∩ S'| > i₂` (`s126_close`):

`∑_{ω'} Pr(good ω ∧ good ω') ≤ 2^{-α} e₀^{n-t-(k+y)} · Close · (t + k + n 2^{-c})^y`,

with `Close = s062Close (1/2) n k t i₂ 1` (the weighted count of the sets `S'`, bounded by `2`
in `s062_close_le_two`). This is the book's argument (the device `G⁻_ω`, the cost arrows of `S'`
and of `T'`, the sum over `C*`) with the cost arrows of `T'` cut down to the arrows from its new
points outside `U ∪ S'` into `C'`: the event is bounded by `K ∧ H(C') ∧ J(C')` with

* `K`: the forbidden arrows of `ω` and the arrows inside `S'` absent, and every point outside
  `U ∪ S' ∪ T'` sees `S` (the requirements of the points of `S' ∪ T'` are dropped);
* `H(C')`: `Z(S') \ S' = C'` (it depends only on the arrows that end in `S'`);
* `J(C')`: no arrow from `T' \ (U ∪ S')` into `C'`;

`J(C')` is independent of `K ∧ H(C')` and has probability `2^{-c |T' \ (U ∪ S')|}`; the events
`H(C')` exclude each other, so the sum over `C'` is at most `Pr(K)`; and
`Pr(K) = 2^{-|A ∪ S'×S'|} e₀^{|outside|}` with the cost arrows of `S'` (`s062_card_close`).
The sum over `T'` is `∑_{T'} ∏_{v ∈ T'} z_v ≤ (∑ z)^y` with `z_v = 1` on `U ∪ S'` and `2^{-c}`
elsewhere. The book's sharper count (also the arrows inside `T'`, and the factor `2^{-M/2}` for
the new points of `T'` in `S ∪ C`) is not needed: the close pairs only have to be `o(E W)`.
-/

namespace Modal.Random

open Finset Modal.S045

variable {n : ℕ}

/-- The points outside `U ∪ S' ∪ T'`. -/
def s126Vc (ω : Fin 3 → Finset (Fin n)) (S' T' : Finset (Fin n)) : Finset (Fin n) :=
  univ \ (s062U ω ∪ S' ∪ T')

/-- The new points of `T'` outside `U ∪ S'`. -/
def s126Ta (ω : Fin 3 → Finset (Fin n)) (S' T' : Finset (Fin n)) : Finset (Fin n) :=
  T' \ (s062U ω ∪ S')

/-- The event `K`. -/
def s126K (ω : Fin 3 → Finset (Fin n)) (S' T' : Finset (Fin n)) (x : Fin n × Fin n → Bool) :
    Prop :=
  (∀ i ∈ s062A15831 ω ∪ S' ×ˢ S', x i = false) ∧ ∀ v ∈ s126Vc ω S' T', s055Sees x v (ω 0)

/-- **Two good configurations**: `K ∧ H(C') ∧ J(C')`. -/
lemma s126_pair_imp {k c y : ℕ} {ω ω' : Fin 3 → Finset (Fin n)}
    (hω' : ω' ∈ s062Cfg n (s126D n k c y).s) {x : Fin n × Fin n → Bool}
    (h : s126Good ω x) (h' : s126Good ω' x) :
    s126K ω (ω' 0) (ω' 2) x ∧ s055cls x (ω' 0) = ω' 1 ∧
      ∀ i ∈ s126Ta ω (ω' 0) (ω' 2) ×ˢ ω' 1, x i = false := by
  obtain ⟨-, -, -, d01', d02', d12'⟩ := s126_cfg hω'
  obtain ⟨⟨hA, hO, -, -⟩, -⟩ := h
  obtain ⟨⟨hA', hO', -, hT'⟩, -⟩ := h'
  refine ⟨⟨fun i hi => ?_, fun v hv => ?_⟩, ?_, fun i hi => ?_⟩
  · rcases mem_union.1 hi with hi | hi
    · exact hA i hi
    · exact hA' i (by simp only [s062A15831, mem_union]; exact Or.inl (Or.inl hi))
  · refine hO v fun hU => ?_
    simp only [s126Vc, mem_sdiff, mem_univ, true_and, mem_union, not_or] at hv
    exact hv.1.1 hU
  · ext v
    rw [s055_mem_cls, s055_mem_Z]
    constructor
    · rintro ⟨hno, hvS⟩
      by_contra hvC
      have seen : s055Sees x v (ω' 0) := by
        by_cases hvT : v ∈ ω' 2
        · exact hT' v hvT
        · exact hO' v fun hU => by
            rcases s062_mem_U3.1 hU with h | h | h
            · exact hvS h
            · exact hvC h
            · exact hvT h
      obtain ⟨w, hw, hx⟩ := seen
      rw [hno w hw] at hx; exact Bool.false_ne_true hx
    · intro hvC
      exact ⟨fun w hw => hA' _ (by simp [s062A15831, hvC, hw]),
        fun hvS => Finset.disjoint_left.1 d01' hvS hvC⟩
  · simp only [mem_product, s126Ta, mem_sdiff] at hi
    exact hA' i (by
      simp only [s062A15831, mem_union, mem_product]; exact Or.inr ⟨hi.1.1, Or.inl hi.2⟩)

/-- `J(C')` is independent of `K ∧ H(C')`. -/
lemma s126_pr_KHJ {ω : Fin 3 → Finset (Fin n)} (S' T' C' : Finset (Fin n))
    (hA : s062A15831 ω ⊆ s062U ω ×ˢ s062U ω) (hd : Disjoint S' C') :
    pr (1 / 2) (fun x => (s126K ω S' T' x ∧ s055cls x S' = C') ∧
        ∀ i ∈ s126Ta ω S' T' ×ˢ C', x i = false) =
      pr (1 / 2) (fun x => s126K ω S' T' x ∧ s055cls x S' = C') *
        (1 / 2 : ℝ) ^ ((s126Ta ω S' T').card * C'.card) := by
  set D1 : Set (Fin n × Fin n) := ↑(s062A15831 ω ∪ S' ×ˢ S') ∪
    (⋃ v ∈ s126Vc ω S' T', ↑({v} ×ˢ ω 0)) ∪ {i | i.2 ∈ S'}
  have hdK : DependsOn (s126K ω S' T') (↑(s062A15831 ω ∪ S' ×ˢ S') ∪
      ⋃ v ∈ s126Vc ω S' T', ↑({v} ×ˢ ω 0)) :=
    (dep_allFalse _).and (DependsOn.forall_finset _ (fun v x => s055Sees x v (ω 0)) _
      fun v _ => s126_dep_row_sees v (ω 0))
  have hdH : DependsOn (fun x : Fin n × Fin n → Bool => s055cls x S' = C') {i | i.2 ∈ S'} :=
    fun x y h => by show s055cls x S' = C' ↔ s055cls y S' = C'; rw [s055_dep_cls S' h]
  have hd1 : DependsOn (fun x => s126K ω S' T' x ∧ s055cls x S' = C') D1 := hdK.and hdH
  rw [pr_and hd1 (dep_allFalse _), pr_allFalse, card_product]
  · norm_num
  · rw [Set.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, s126Ta, mem_sdiff,
      mem_union, not_or] at h2
    obtain ⟨⟨haT, haU, haS⟩, hbC⟩ := h2
    simp only [D1, Set.mem_union, Finset.mem_coe, mem_union, mem_product, Set.mem_iUnion,
      Set.mem_ofPred_eq, mem_singleton] at h1
    rcases h1 with (h1 | ⟨v, hv, rfl, -⟩) | h1
    · rcases h1 with h1 | h1
      · exact haU (mem_product.1 (hA h1)).1
      · exact haS h1.1
    · simp only [s126Vc, mem_sdiff, mem_univ, true_and, mem_union, not_or] at hv
      exact hv.2 haT
    · exact Finset.disjoint_left.1 hd h1 hbC

/-- `Pr(K) = 2^{-|A ∪ S'×S'|} e₀^{|outside|}`. -/
lemma s126_pr_K {k : ℕ} {ω : Fin 3 → Finset (Fin n)} (S' T' : Finset (Fin n))
    (hA : s062A15831 ω ⊆ s062U ω ×ˢ s062U ω) (hk : (ω 0).card = k) :
    pr (1 / 2) (s126K ω S' T') = (1 / 2 : ℝ) ^ (s062A15831 ω ∪ S' ×ˢ S').card *
      (1 - (1 / 2 : ℝ) ^ k) ^ (s126Vc ω S' T').card := by
  have hdV := DependsOn.forall_finset (s126Vc ω S' T') (fun v x => s055Sees x v (ω 0))
    (fun v => ↑({v} ×ˢ ω 0)) fun v _ => s126_dep_row_sees v (ω 0)
  unfold s126K
  rw [pr_and (dep_allFalse _) hdV, pr_allFalse, pr_forall_finset (s126Vc ω S' T')
    (fun v x => s055Sees x v (ω 0)) (fun v => ↑({v} ×ˢ ω 0))
    (fun v _ => s126_dep_row_sees v (ω 0))
    (fun v _ w _ hvw => s126_rows_disj hvw _ _)]
  · rw [Finset.prod_congr rfl fun v _ => s126_pr_sees v (ω 0), prod_const, hk]
    norm_num
  · refine Set.disjoint_iUnion₂_right.2 fun v hv => ?_
    rw [Finset.disjoint_coe, Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [mem_product, mem_singleton] at h2
    obtain ⟨rfl, -⟩ := h2
    simp only [s126Vc, mem_sdiff, mem_univ, true_and, mem_union, not_or] at hv
    rcases mem_union.1 h1 with h1 | h1
    · exact hv.1.1 (mem_product.1 (hA h1)).1
    · exact hv.1.2 (mem_product.1 h1).1

/-- `∑_{T'} 2^{-c |T' \ V|} ≤ (|V| + n 2^{-c})^y`. -/
lemma s126_sum_T (V : Finset (Fin n)) (c y : ℕ) :
    ∑ T' ∈ powersetCard y (univ : Finset (Fin n)), (1 / 2 : ℝ) ^ (c * (T' \ V).card) ≤
      (V.card + n * (1 / 2 : ℝ) ^ c) ^ y := by
  classical
  set z : Fin n → ℝ := fun v => if v ∈ V then 1 else (1 / 2 : ℝ) ^ c
  have hz : ∀ v, 0 ≤ z v := fun v => by simp only [z]; split_ifs <;> positivity
  have e : ∀ T' : Finset (Fin n), (1 / 2 : ℝ) ^ (c * (T' \ V).card) = ∏ v ∈ T', z v := by
    intro T'
    simp only [z]
    have hf : (T'.filter fun v => v ∉ V) = T' \ V := by ext v; simp
    rw [Finset.prod_ite, prod_const_one, one_mul, prod_const, hf, ← pow_mul, mul_comm]
  rw [Finset.sum_congr rfl fun T' _ => e T']
  refine (esymm_le z hz univ y).trans ?_
  have hs : ∑ v, z v ≤ V.card + n * (1 / 2 : ℝ) ^ c := by
    calc ∑ v, z v ≤ ∑ v : Fin n, ((if v ∈ V then (1 : ℝ) else 0) + (1 / 2 : ℝ) ^ c) :=
          Finset.sum_le_sum fun v _ => by
            simp only [z]; split_ifs
            · have : (0 : ℝ) ≤ (1 / 2) ^ c := by positivity
              linarith
            · linarith
      _ = V.card + n * (1 / 2 : ℝ) ^ c := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_mem, univ_inter, sum_const, sum_const,
            card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, mul_one]
  have h0 : 0 ≤ ∑ v, z v := Finset.sum_nonneg fun v _ => hz v
  calc (∑ v, z v) ^ y / y.factorial ≤ (∑ v, z v) ^ y :=
        div_le_self (by positivity) (Nat.one_le_cast.2 (Nat.factorial_pos y))
    _ ≤ _ := pow_le_pow_left₀ h0 hs y

/-- The weighted count of the sets `S'` with `|S ∩ S'| > i₂`. -/
lemma s126_sum_S {k i₂ t : ℕ} (S U : Finset (Fin n)) (hS : S.card = k) (hU : U.card = t) :
    ∑ S' ∈ (powersetCard k (univ : Finset (Fin n))).filter (fun S' => i₂ < (S ∩ S').card),
        ∏ u ∈ S' \ S, (if u ∈ U then (1 / 2 : ℝ) ^ (S ∩ S').card
          else (1 / 2 : ℝ) ^ (2 * (S ∩ S').card)) ≤
      s062Close (1 / 2) n k t i₂ 1 := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun S' => (S ∩ S').card) (t := Ioc i₂ k)]
  · unfold s062Close
    refine Finset.sum_le_sum fun i hi => ?_
    set w : Fin n → ℝ := fun u => if u ∈ U then (1 / 2 : ℝ) ^ i else (1 / 2 : ℝ) ^ (2 * i)
    have hw : ∀ u, 0 ≤ w u := fun u => by simp only [w]; split_ifs <;> positivity
    calc ∑ S' ∈ ((powersetCard k (univ : Finset (Fin n))).filter
            (fun S' => i₂ < (S ∩ S').card)).filter (fun S' => (S ∩ S').card = i),
          ∏ u ∈ S' \ S, (if u ∈ U then (1 / 2 : ℝ) ^ (S ∩ S').card
            else (1 / 2 : ℝ) ^ (2 * (S ∩ S').card))
        ≤ ∑ S' ∈ (powersetCard k (univ : Finset (Fin n))).filter
            (fun S' => (S ∩ S').card = i), ∏ u ∈ S' \ S, w u := by
          rw [Finset.filter_filter]
          refine (Finset.sum_le_sum fun S' hS' => le_of_eq ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun S' _ _ =>
              Finset.prod_nonneg fun u _ => hw u)
          · rw [(mem_filter.1 hS').2.2]
          · intro S' hS'
            simp only [mem_filter] at hS' ⊢
            exact ⟨hS'.1, hS'.2.2⟩
      _ ≤ (k.choose i : ℝ) * ((∑ u ∈ univ \ S, w u) ^ (k - i) / (k - i).factorial) :=
          s062_sum_meet_le S hS w hw
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_left₀
            (Finset.sum_nonneg fun u _ => hw u) ?_ _) (by positivity)) (by positivity)
          rw [div_one]
          calc ∑ u ∈ univ \ S, w u ≤ ∑ u, w u :=
                Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun u _ _ => hw u
            _ ≤ ∑ u : Fin n, ((if u ∈ U then (1 / 2 : ℝ) ^ i else 0) + (1 / 2 : ℝ) ^ (2 * i)) :=
                Finset.sum_le_sum fun u _ => by
                  simp only [w]; split_ifs <;> simp [pow_nonneg]
            _ = (t : ℝ) * (1 - 1 / 2) ^ i + n * (1 - 1 / 2) ^ (2 * i) := by
                rw [Finset.sum_add_distrib, Finset.sum_ite_mem, univ_inter, sum_const, sum_const,
                  card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, hU]
                norm_num
  · intro S' hS'
    obtain ⟨h1, h2⟩ := mem_filter.1 hS'
    refine mem_Ioc.2 ⟨h2, ?_⟩
    rw [← hS]; exact card_le_card inter_subset_left

/-- **The close pairs** at a fixed `n`. -/
theorem s126_close {k c y i₂ : ℕ} {ω : Fin 3 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s126D n k c y).s) :
    ∑ ω' ∈ (s062Cfg n (s126D n k c y).s).filter (fun ω' => ¬ (ω 0 ∩ ω' 0).card ≤ i₂),
        pr (1 / 2) (fun x => s126Good ω x ∧ s126Good ω' x) ≤
      (1 / 2 : ℝ) ^ (k ^ 2 + c * k + y * (c + y)) *
        (1 - (1 / 2 : ℝ) ^ k) ^ (n - (k + c + y) - (k + y)) *
        s062Close (1 / 2) n k (k + c + y) i₂ 1 *
        ((k + c + y + k : ℕ) + n * (1 / 2 : ℝ) ^ c) ^ y := by
  classical
  obtain ⟨c0, c1, c2, d01, d02, d12⟩ := s126_cfg hω
  have hA : s062A15831 ω ⊆ s062U ω ×ˢ s062U ω := (s126_valid (n := n) k c y).A_sub ω
  set S := ω 0
  set U := s062U ω
  set t := k + c + y
  have hUc : U.card = t := by rw [s062_card_U hω, s126_t]
  set e0 : ℝ := 1 - (1 / 2 : ℝ) ^ k
  have he0 : 0 ≤ e0 := by
    have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num); simp only [e0]; linarith
  have he1 : e0 ≤ 1 := by have : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
                          simp only [e0]; linarith
  set α := k ^ 2 + c * k + y * (c + y)
  have hα : (s062A15831 ω).card = α := s126_card_A hω
  set w : Finset (Fin n) → Fin n → ℝ := fun S' u =>
    if u ∈ U then (1 / 2 : ℝ) ^ (S ∩ S').card else (1 / 2 : ℝ) ^ (2 * (S ∩ S').card)
  have hw : ∀ S' u, 0 ≤ w S' u := fun S' u => by simp only [w]; split_ifs <;> positivity
  set Sset := (powersetCard k (univ : Finset (Fin n))).filter (fun S' => i₂ < (S ∩ S').card)
  set Tset := powersetCard y (univ : Finset (Fin n))
  -- the bound for one key `(S', T')`
  have hkey : ∀ S' ∈ Sset, ∀ T' ∈ Tset,
      ∑ ω' ∈ ((s062Cfg n (s126D n k c y).s).filter
          (fun ω' => ¬ (S ∩ ω' 0).card ≤ i₂)).filter (fun ω' => (ω' 0, ω' 2) = (S', T')),
        pr (1 / 2) (fun x => s126Good ω x ∧ s126Good ω' x) ≤
      (1 / 2 : ℝ) ^ α * e0 ^ (n - t - (k + y)) * (∏ u ∈ S' \ S, w S' u) *
        (1 / 2 : ℝ) ^ (c * (T' \ (U ∪ S')).card) := by
    intro S' hS' T' hT'
    have hS'k : S'.card = k := (mem_powersetCard.1 (mem_filter.1 hS').1).2
    have hT'y : T'.card = y := (mem_powersetCard.1 hT').2
    set F := ((s062Cfg n (s126D n k c y).s).filter
          (fun ω' => ¬ (S ∩ ω' 0).card ≤ i₂)).filter (fun ω' => (ω' 0, ω' 2) = (S', T'))
    have hmemF : ∀ ω' ∈ F, ω' ∈ s062Cfg n (s126D n k c y).s ∧ ω' 0 = S' ∧ ω' 2 = T' :=
      fun ω' h => by
        obtain ⟨h1, h2⟩ := mem_filter.1 h
        simp only [Prod.mk.injEq] at h2
        exact ⟨(mem_filter.1 h1).1, h2.1, h2.2⟩
    -- step 1: `K ∧ H ∧ J`, and `J` independent
    have step1 : ∀ ω' ∈ F, pr (1 / 2) (fun x => s126Good ω x ∧ s126Good ω' x) ≤
        pr (1 / 2) (fun x => s126K ω S' T' x ∧ s055cls x S' = ω' 1) *
          (1 / 2 : ℝ) ^ (c * (T' \ (U ∪ S')).card) := by
      intro ω' hω'F
      obtain ⟨hω', e0', e2'⟩ := hmemF ω' hω'F
      obtain ⟨-, hc1', -, d01', -, -⟩ := s126_cfg hω'
      have h := s126_pr_KHJ S' T' (ω' 1) hA (e0' ▸ d01')
      rw [hc1'] at h
      calc pr (1 / 2) (fun x => s126Good ω x ∧ s126Good ω' x)
          ≤ pr (1 / 2) (fun x => (s126K ω S' T' x ∧ s055cls x S' = ω' 1) ∧
              ∀ i ∈ s126Ta ω S' T' ×ˢ ω' 1, x i = false) := by
            refine pr_mono (by norm_num) (by norm_num) fun x ⟨g, g'⟩ => ?_
            obtain ⟨a, b, d⟩ := s126_pair_imp hω' g g'
            rw [e0', e2'] at a d
            rw [e0'] at b
            exact ⟨⟨a, b⟩, d⟩
        _ = _ := by rw [h, mul_comm (s126Ta ω S' T').card c]; rfl
    -- step 2: the events `H(C')` exclude each other
    have step2 : ∑ ω' ∈ F, pr (1 / 2) (fun x => s126K ω S' T' x ∧ s055cls x S' = ω' 1) ≤
        pr (1 / 2) (fun x => s126K ω S' T' x ∧ True) := by
      refine s062_sum_uniq (by norm_num) (by norm_num) F (s126K ω S' T') (fun _ => True)
        (fun ω' x => s055cls x S' = ω' 1) (fun x ω1 h1 ω2 h2 g1 g2 => ?_) fun _ _ _ _ => trivial
      obtain ⟨-, a1, b1⟩ := hmemF ω1 h1
      obtain ⟨-, a2, b2⟩ := hmemF ω2 h2
      funext j
      fin_cases j
      · exact a1.trans a2.symm
      · exact g1.symm.trans g2
      · exact b1.trans b2.symm
    -- step 3: `Pr(K)` and the cost arrows of `S'`
    have step3 : pr (1 / 2) (fun x => s126K ω S' T' x ∧ True) ≤
        (1 / 2 : ℝ) ^ α * e0 ^ (n - t - (k + y)) * ∏ u ∈ S' \ S, w S' u := by
      rw [show (fun x => s126K ω S' T' x ∧ True) = s126K ω S' T' from funext fun x => by simp,
        s126_pr_K S' T' hA c0]
      have hcl := s062_card_close (A := s062A15831 ω) (S := S) (U := U) (S' := S')
        (fun u hu w' hw' => (s062_valid15831 (n := n) k c y).close ω (s126_cfg15831 hω) u hu
          w' hw')
      rw [hα] at hcl
      have hV : n - t - (k + y) ≤ (s126Vc ω S' T').card := by
        unfold s126Vc
        rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
        have : (s062U ω ∪ S' ∪ T').card ≤ t + k + y := by
          calc (s062U ω ∪ S' ∪ T').card ≤ (U ∪ S').card + T'.card := card_union_le _ _
            _ ≤ U.card + S'.card + T'.card := by gcongr; exact card_union_le _ _
            _ = t + k + y := by rw [hUc, hS'k, hT'y]
        omega
      have h1 : (1 / 2 : ℝ) ^ (s062A15831 ω ∪ S' ×ˢ S').card ≤
          (1 / 2 : ℝ) ^ α * ∏ u ∈ S' \ S, w S' u := by
        calc (1 / 2 : ℝ) ^ (s062A15831 ω ∪ S' ×ˢ S').card
            ≤ (1 / 2 : ℝ) ^ (α + ∑ u ∈ S' \ S,
                (if u ∈ U then (S ∩ S').card else 2 * (S ∩ S').card)) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hcl
          _ = _ := by
              rw [pow_add, ← Finset.prod_pow_eq_pow_sum]
              congr 1
              exact Finset.prod_congr rfl fun u _ => by simp only [w]; split_ifs <;> rfl
      have h2 : e0 ^ (s126Vc ω S' T').card ≤ e0 ^ (n - t - (k + y)) :=
        pow_le_pow_of_le_one he0 he1 hV
      calc (1 / 2 : ℝ) ^ (s062A15831 ω ∪ S' ×ˢ S').card * e0 ^ (s126Vc ω S' T').card
          ≤ ((1 / 2 : ℝ) ^ α * ∏ u ∈ S' \ S, w S' u) * e0 ^ (n - t - (k + y)) :=
            mul_le_mul h1 h2 (by positivity) (mul_nonneg (by positivity)
              (Finset.prod_nonneg fun u _ => hw S' u))
        _ = _ := by ring
    calc ∑ ω' ∈ F, pr (1 / 2) (fun x => s126Good ω x ∧ s126Good ω' x)
        ≤ ∑ ω' ∈ F, pr (1 / 2) (fun x => s126K ω S' T' x ∧ s055cls x S' = ω' 1) *
            (1 / 2 : ℝ) ^ (c * (T' \ (U ∪ S')).card) := Finset.sum_le_sum step1
      _ = (∑ ω' ∈ F, pr (1 / 2) (fun x => s126K ω S' T' x ∧ s055cls x S' = ω' 1)) *
            (1 / 2 : ℝ) ^ (c * (T' \ (U ∪ S')).card) := by rw [Finset.sum_mul]
      _ ≤ ((1 / 2 : ℝ) ^ α * e0 ^ (n - t - (k + y)) * ∏ u ∈ S' \ S, w S' u) *
            (1 / 2 : ℝ) ^ (c * (T' \ (U ∪ S')).card) :=
          mul_le_mul_of_nonneg_right (step2.trans step3) (by positivity)
  -- group by the key
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun ω' : Fin 3 → Finset (Fin n) => (ω' 0, ω' 2))
    (t := Sset ×ˢ Tset)]
  · refine (Finset.sum_le_sum fun ST hST => hkey ST.1 (mem_product.1 hST).1 ST.2
      (mem_product.1 hST).2).trans ?_
    rw [Finset.sum_product]
    have hT : ∀ S' ∈ Sset, ∑ T' ∈ Tset, (1 / 2 : ℝ) ^ α * e0 ^ (n - t - (k + y)) *
        (∏ u ∈ S' \ S, w S' u) * (1 / 2 : ℝ) ^ (c * (T' \ (U ∪ S')).card) ≤
        (1 / 2 : ℝ) ^ α * e0 ^ (n - t - (k + y)) * (∏ u ∈ S' \ S, w S' u) *
          ((t + k : ℕ) + n * (1 / 2 : ℝ) ^ c) ^ y := by
      intro S' hS'
      have hS'k : S'.card = k := (mem_powersetCard.1 (mem_filter.1 hS').1).2
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ((s126_sum_T (U ∪ S') c y).trans ?_)
        (mul_nonneg (by positivity) (Finset.prod_nonneg fun u _ => hw S' u))
      have : ((U ∪ S').card : ℝ) ≤ ((t + k : ℕ) : ℝ) := by
        have := card_union_le U S'
        rw [hUc, hS'k] at this
        exact_mod_cast this
      exact pow_le_pow_left₀ (by positivity) (by linarith) y
    refine (Finset.sum_le_sum hT).trans ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
      (by positivity)
    exact s126_sum_S S U c0 hUc
  · intro ω' hω'
    obtain ⟨h1, h2⟩ := mem_filter.1 hω'
    obtain ⟨c0', -, c2', -, -, -⟩ := s126_cfg h1
    refine mem_product.2 ⟨mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, c0'⟩, ?_⟩,
      mem_powersetCard.2 ⟨subset_univ _, c2'⟩⟩
    exact Nat.lt_of_not_le h2

end Modal.Random
