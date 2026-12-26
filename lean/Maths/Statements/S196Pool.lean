import Maths.Statements.S196Plan

/-!
# S196, stage 2: Lemma S at a fixed size (monograph Theorem 10.25, `thm:axiom-share-upper`,
`lem:196-pools`, the second moment over the `t`-subsets of a pool)

Notation of `S196Plan.lean`: uniform labelled frames `e : Fin k × Fin k → Bool` (`pr (1/2)`,
loops included), `t = |T|`, `q = 2^{-t}`, `β = q(1-q)`, `α = s172α t = 1 - β`,
`s196G1V V T D` (no `w ∈ V \ T` is bad), `μ(d) = s196μ N d t = C(d,t) α^{N-t}`,
`R(N,d,t) = s196R N d t`, `f = s172f`.

The book's frame induced on `V_i` (`k'` points) is replaced by (G1) relative to `V`: no transport
of `pr` is needed, `N = |V|` is just a number.

* `s196_G1V_univ`: (G1) relative to `univ` is `s172G1`.
* `s196_G1V_dep`: (G1) relative to `V` depends only on the arrows between `T` and `V \ T`.
* `s196_pr_G1V` (Step 1): for `T ⊆ V`, `Pr(G1_V(T)) = α^{|V| - |T|}`.
* `s196_pr_G1V_pair`: for `T, T' ⊆ V` with `|T| = |T'| = t`,
  `Pr(G1_V(T) ∧ G1_V(T')) ≤ (1 - 2β + 2^{-|T ∪ T'|})^{|V| - |T ∪ T'|}`; `s196_pair_le`: this is at
  most `f(|V|, t, |T ∩ T'|)`.
* `s196_sum_inter_le`: for `S ⊆ D`, `∑_{S' ⊆ D, |S'| = |S|} f(|S ∩ S'|) ≤
  ∑_i C(|S|,i) C(|D|-|S|, |S|-i) f(i)` (`f ≥ 0`; the count `c_i` of the book).
* `s196_pool_sm` (**Lemma S at a fixed size**, with any second condition): for `D ⊆ V`,
  `|D| = d`, `t ≤ d`, events `Q_T` (`T ⊆ D`, `|T| = t`) with
  `Pr(G1_V(T) ∧ ¬Q_T) ≤ η Pr(G1_V(T))`, `η < 1`:
  `Pr(no t-set T ⊆ D with G1_V(T) ∧ Q_T) ≤ R(|V|, d, t)/(1-η)² - 1`.
* `s196_f_le` (the sharp pair bound): for `i < t`, `2t ≤ N`,
  `f(N,t,i) ≤ α^{2(N-t)}/α^{2t} · exp(N 2^{-(2t-i)}/α²)`. (S172's `s172_f_le` has `2N 2^{-(2t-i)}`
  in the exponent, which is too weak for pools.)
* `s196_ratio_le`: for `1 ≤ t`, `2t ≤ N`, `t < d`,
  `R(N,d,t) ≤ 1/μ(d) + α^{-2t} ∑_{i<t} (t²/(d-t))^i exp(N 2^{-(2t-i)}/α²)`.
* `s196_convex_max` and `s196_term_le`: for `1 ≤ i ≤ n`,
  `ρ^i exp(c 2^i) ≤ ρ exp(2c) + ρ^n exp(c 2^n)` (`ρ > 0`, `c ≥ 0`; the book's convexity of `f`).
* `s196_ratio_le'`: for `2 ≤ t`, `2t ≤ N`, `t < d`, with `ρ = t²/(d-t)` and `c = N 4^{-t}/α²`,
  `R(N,d,t) ≤ 1/μ(d) + α^{-2t} (e^{c} + (t-1)(ρ e^{2c} + ρ^{t-1} e^{c 2^{t-1}}))`: the book's
  `1/E[X] + ρ e^{ω' 2^{-t}} + ρ ∑_{i ≥ 1} e^{f(i)}` with `max f = max(f(1), f(t-1))`.

The choice of `d` and the asymptotic bounds are in `S196PoolEst.lean` and `S196PoolAsym.lean`.

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Real Modal.Random

variable {k : ℕ}

/-! ## (G1) relative to `V` -/

lemma s196_G1V_univ (T : Finset (Fin k)) (D : s172D k) : s196G1V univ T D ↔ s172G1 T D := by
  simp [s196G1V, s172G1]

/-- The arrows between `T` and `V \ T`. -/
def s196KV (V T : Finset (Fin k)) : Set (Fin k × Fin k) :=
  ⋃ w ∈ V \ T, s172Kw T w

lemma s196_G1V_iff (V T : Finset (Fin k)) (e : Fin k × Fin k → Bool) :
    s196G1V V T (s172Data T e) ↔ ∀ w ∈ V \ T, ¬ s172Bad T (s172Data T e) w := by
  simp only [s196G1V, mem_sdiff, and_imp]

lemma s196_G1V_dep (V T : Finset (Fin k)) :
    Random.DependsOn (fun e => s196G1V V T (s172Data T e)) (s196KV V T) := by
  intro e e' h
  simp only [s196_G1V_iff]
  refine forall₂_congr fun w hw => ?_
  exact not_congr (s172_dep_bad (mem_sdiff.1 hw).2 e e' fun i hi =>
    h i (Set.mem_biUnion hw hi))

lemma s196_card_out {V T : Finset (Fin k)} (h : T ⊆ V) : (V \ T).card = V.card - T.card :=
  card_sdiff_of_subset h

/-- **Step 1 on `V`**: `Pr(G1_V(T)) = α^{|V| - |T|}`. -/
theorem s196_pr_G1V {V T : Finset (Fin k)} (hT : T ⊆ V) :
    pr (1 / 2 : ℝ) (fun e => s196G1V V T (s172Data T e)) =
      (1 - (1 / 2 : ℝ) ^ T.card * (1 - (1 / 2 : ℝ) ^ T.card)) ^ (V.card - T.card) := by
  rw [pr_congr (s196_G1V_iff V T)]
  rw [pr_forall_finset (V \ T) (fun w e => ¬ s172Bad T (s172Data T e) w) (s172Kw T)
    (fun w hw => (s172_dep_bad (mem_sdiff.1 hw).2).not)
    (fun w hw w' hw' hne => s172Kw_disj (mem_sdiff.1 hw).2 (mem_sdiff.1 hw').2 hne)]
  rw [prod_congr rfl fun w hw => s172_pr_notbad (mem_sdiff.1 hw).2, prod_const,
    s196_card_out hT]

/-- **Pairs on `V`**. -/
theorem s196_pr_G1V_pair {V T T' : Finset (Fin k)} {t : ℕ} (hTV : T ⊆ V) (hT'V : T' ⊆ V)
    (hT : T.card = t) (hT' : T'.card = t) :
    pr (1 / 2 : ℝ) (fun e => s196G1V V T (s172Data T e) ∧ s196G1V V T' (s172Data T' e)) ≤
      (1 - 2 * ((1 / 2 : ℝ) ^ t * (1 - (1 / 2 : ℝ) ^ t)) + (1 / 2 : ℝ) ^ (T ∪ T').card) ^
        (V.card - (T ∪ T').card) := by
  set U := T ∪ T'
  have hUV : U ⊆ V := union_subset hTV hT'V
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hhalf1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hsub : ∀ e : Fin k × Fin k → Bool,
      (s196G1V V T (s172Data T e) ∧ s196G1V V T' (s172Data T' e)) →
      ∀ w ∈ V \ U, ¬ (s172Bad T (s172Data T e) w ∨ s172Bad T' (s172Data T' e) w) := by
    rintro e ⟨h1, h2⟩ w hw
    obtain ⟨hwV, hw'⟩ := mem_sdiff.1 hw
    rintro (h | h)
    · exact h1 w hwV (fun h' => hw' (mem_union_left _ h')) h
    · exact h2 w hwV (fun h' => hw' (mem_union_right _ h')) h
  have hdep : ∀ w ∈ V \ U, Random.DependsOn
      (fun e => ¬ (s172Bad T (s172Data T e) w ∨ s172Bad T' (s172Data T' e) w)) (s172Kw U w) := by
    intro w hw
    have hw' := (mem_sdiff.1 hw).2
    have hT1 : w ∉ T := fun h => hw' (mem_union_left _ h)
    have hT2 : w ∉ T' := fun h => hw' (mem_union_right _ h)
    have h1 := (s172_dep_bad hT1).mono (s172Kw_mono (show T ⊆ U from subset_union_left) w)
    have h2 := (s172_dep_bad hT2).mono (s172Kw_mono (show T' ⊆ U from subset_union_right) w)
    intro e e' h
    exact not_congr (or_congr (h1 e e' h) (h2 e e' h))
  refine (pr_mono hhalf hhalf1 hsub).trans ?_
  rw [pr_forall_finset (V \ U) _ (s172Kw U) hdep
    (fun w hw w' hw' hne => s172Kw_disj (mem_sdiff.1 hw).2 (mem_sdiff.1 hw').2 hne)]
  rw [← s196_card_out hUV, ← prod_const]
  refine Finset.prod_le_prod₀ (fun w _ => pr_nonneg hhalf hhalf1 _) fun w hw => ?_
  have hw' := (mem_sdiff.1 hw).2
  have hT1 : w ∉ T := fun h => hw' (mem_union_left _ h)
  have hT2 : w ∉ T' := fun h => hw' (mem_union_right _ h)
  have hA := s172_pr_bad (T := T) hT1
  have hB := s172_pr_bad (T := T') hT2
  rw [hT] at hA
  rw [hT'] at hB
  have hor := pr_and_add_or (p := (1 / 2 : ℝ)) (fun e => s172Bad T (s172Data T e) w)
    (fun e => s172Bad T' (s172Data T' e) w)
  have hnot := pr_add_not (p := (1 / 2 : ℝ))
    (fun e => s172Bad T (s172Data T e) w ∨ s172Bad T' (s172Data T' e) w)
  have hboth : pr (1 / 2 : ℝ) (fun e => s172Bad T (s172Data T e) w ∧
      s172Bad T' (s172Data T' e) w) ≤ (1 / 2 : ℝ) ^ U.card := by
    rw [← s172_pr_col w U (fun _ => true)]
    refine pr_mono hhalf hhalf1 fun e ⟨h1, h2⟩ s hs => ?_
    rcases mem_union.1 hs with hs | hs
    · exact ((s172_bad_iff hT1 e).1 h1).1 s hs
    · exact ((s172_bad_iff hT2 e).1 h2).1 s hs
  linarith

/-- The pair probability on `V` is at most `f(|V|, t, |T ∩ T'|)`. -/
lemma s196_pair_le {V T T' : Finset (Fin k)} {t : ℕ} (hTV : T ⊆ V) (hT'V : T' ⊆ V)
    (hT : T.card = t) (hT' : T'.card = t) :
    pr (1 / 2 : ℝ) (fun e => s196G1V V T (s172Data T e) ∧ s196G1V V T' (s172Data T' e)) ≤
      s172f V.card t (T ∩ T').card := by
  unfold s172f
  split_ifs with hi
  · have hTT : T = T' := by
      have h1 : T ∩ T' = T := eq_of_subset_of_card_le inter_subset_left (by omega)
      have h2 : T ∩ T' = T' := eq_of_subset_of_card_le inter_subset_right (by omega)
      rw [← h1, h2]
    subst hTT
    rw [pr_congr (fun e => and_self_iff), s196_pr_G1V hTV, hT]
    rfl
  · have hu : (T ∪ T').card = 2 * t - (T ∩ T').card := by
      have := card_union_add_card_inter T T'
      omega
    have := s196_pr_G1V_pair hTV hT'V hT hT'
    rwa [hu] at this

/-! ## Counting by the intersection, inside a pool -/

/-- The book's `c_i` inside a pool `D`. -/
lemma s196_sum_inter_le {α : Type*} [DecidableEq α] {D S : Finset α} (hS : S ⊆ D)
    (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ S' ∈ D.powersetCard S.card, f (S ∩ S').card ≤
      ∑ i ∈ range (S.card + 1),
        (S.card.choose i : ℝ) * ((D.card - S.card).choose (S.card - i) : ℝ) * f i := by
  set t := S.card
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun S' => (S ∩ S').card) (t := range (t + 1))
    (fun S' _ => mem_range.2 (Nat.lt_succ_of_le (Finset.card_le_card inter_subset_left)))]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.sum_congr rfl (fun S' hS' => by rw [(mem_filter.1 hS').2]), Finset.sum_const,
    nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hf i)
  have hcard : ((D.powersetCard t).filter fun S' => (S ∩ S').card = i).card ≤
      (S.powersetCard i ×ˢ (D \ S).powersetCard (t - i)).card := by
    refine Finset.card_le_card_of_injOn (fun S' => (S ∩ S', S' \ S)) ?_ ?_
    · intro S' hS'
      rw [mem_coe, mem_filter, mem_powersetCard] at hS'
      rw [mem_coe, mem_product, mem_powersetCard, mem_powersetCard]
      refine ⟨⟨inter_subset_left, hS'.2⟩, ?_, ?_⟩
      · exact sdiff_subset_sdiff hS'.1.1 (subset_refl _)
      · change (S' \ S).card = t - i
        have h1 := Finset.card_sdiff_add_card_inter S' S
        have h2 : (S' ∩ S).card = i := by rw [inter_comm]; exact hS'.2
        have h3 := hS'.1.2
        omega
    · intro A _ B _ h
      simp only [Prod.mk.injEq] at h
      rw [← Finset.sdiff_union_inter A S, ← Finset.sdiff_union_inter B S, h.2, inter_comm A,
        inter_comm B, h.1]
  rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
    card_sdiff_of_subset hS] at hcard
  exact_mod_cast hcard

/-! ## The second moment for a pool -/

/-- **Lemma S at a fixed size**: the second-moment reduction over the `t`-subsets of a pool. -/
theorem s196_pool_sm {V D : Finset (Fin k)} (hDV : D ⊆ V) {t : ℕ} (htd : t ≤ D.card)
    (Qev : Finset (Fin k) → (Fin k × Fin k → Bool) → Prop) {η : ℝ} (hη : η < 1)
    (hbad : ∀ T ∈ D.powersetCard t,
      pr (1 / 2 : ℝ) (fun e => s196G1V V T (s172Data T e) ∧ ¬ Qev T e) ≤
        η * pr (1 / 2 : ℝ) (fun e => s196G1V V T (s172Data T e))) :
    pr (1 / 2 : ℝ) (fun e => ¬ ∃ T ∈ D.powersetCard t, s196G1V V T (s172Data T e) ∧ Qev T e) ≤
      s196R V.card D.card t / (1 - η) ^ 2 - 1 := by
  classical
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hhalf1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set 𝒮 := D.powersetCard t
  set α := s172α t
  have hα := s172α_bounds t
  have hG1 : ∀ T ∈ 𝒮, pr (1 / 2 : ℝ) (fun e => s196G1V V T (s172Data T e)) =
      α ^ (V.card - t) := by
    intro T hT
    obtain ⟨hTD, hc⟩ := mem_powersetCard.1 hT
    rw [s196_pr_G1V (hTD.trans hDV), hc]
    rfl
  have hsum : ∑ T ∈ 𝒮, pr (1 / 2 : ℝ) (fun e => s196G1V V T (s172Data T e)) =
      (D.card.choose t : ℝ) * α ^ (V.card - t) := by
    rw [sum_congr rfl hG1, sum_const, card_powersetCard, nsmul_eq_mul]
  have hC : (0 : ℝ) < D.card.choose t := by exact_mod_cast Nat.choose_pos htd
  have hαp : (0 : ℝ) < α := by linarith
  have hpos : 0 < ∑ T ∈ 𝒮, pr (1 / 2 : ℝ) (fun e => s196G1V V T (s172Data T e)) := by
    rw [hsum]; positivity
  have hmain := s172_sm hhalf hhalf1 𝒮 (fun T e => s196G1V V T (s172Data T e)) Qev hη hbad hpos
  have hpair : ∑ T ∈ 𝒮, ∑ T' ∈ 𝒮,
      pr (1 / 2 : ℝ) (fun e => s196G1V V T (s172Data T e) ∧ s196G1V V T' (s172Data T' e)) ≤
      (D.card.choose t : ℝ) * ∑ i ∈ range (t + 1),
        (t.choose i : ℝ) * ((D.card - t).choose (t - i) : ℝ) * s172f V.card t i := by
    have hin : ∀ T ∈ 𝒮, ∑ T' ∈ 𝒮,
        pr (1 / 2 : ℝ) (fun e => s196G1V V T (s172Data T e) ∧ s196G1V V T' (s172Data T' e)) ≤
        ∑ i ∈ range (t + 1),
          (t.choose i : ℝ) * ((D.card - t).choose (t - i) : ℝ) * s172f V.card t i := by
      intro T hT
      obtain ⟨hTD, hc⟩ := mem_powersetCard.1 hT
      have h := s196_sum_inter_le hTD (s172f V.card t) (s172f_nonneg V.card t)
      rw [hc] at h
      refine le_trans (sum_le_sum fun T' hT' => ?_) h
      obtain ⟨hT'D, hc'⟩ := mem_powersetCard.1 hT'
      exact s196_pair_le (hTD.trans hDV) (hT'D.trans hDV) hc hc'
    refine (sum_le_sum hin).trans (le_of_eq ?_)
    rw [sum_const, card_powersetCard, nsmul_eq_mul]
  refine hmain.trans ?_
  rw [hsum]
  have h1η : 0 < 1 - η := by linarith
  have hden : 0 < (1 - η) ^ 2 * ((D.card.choose t : ℝ) * α ^ (V.card - t)) ^ 2 := by
    positivity
  have : (∑ T ∈ 𝒮, ∑ T' ∈ 𝒮,
      pr (1 / 2 : ℝ) (fun e => s196G1V V T (s172Data T e) ∧ s196G1V V T' (s172Data T' e))) /
        ((1 - η) ^ 2 * ((D.card.choose t : ℝ) * α ^ (V.card - t)) ^ 2) ≤
        s196R V.card D.card t / (1 - η) ^ 2 := by
    rw [div_le_div_iff₀ hden (by positivity)]
    unfold s196R
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc (∑ T ∈ 𝒮, ∑ T' ∈ 𝒮,
          pr (1 / 2 : ℝ) (fun e => s196G1V V T (s172Data T e) ∧ s196G1V V T' (s172Data T' e))) *
          (1 - η) ^ 2 * ((D.card.choose t : ℝ) * α ^ (2 * (V.card - t)))
        ≤ ((D.card.choose t : ℝ) * ∑ i ∈ range (t + 1),
            (t.choose i : ℝ) * ((D.card - t).choose (t - i) : ℝ) * s172f V.card t i) *
          (1 - η) ^ 2 * ((D.card.choose t : ℝ) * α ^ (2 * (V.card - t))) := by
          gcongr
      _ = _ := by rw [pow_mul]; ring
  linarith

/-! ## The ratio, with the sharp pair bound -/

/-- **The sharp pair bound**: `f(N,t,i) ≤ α^{2(N-t)}/α^{2t} · exp(N 2^{-(2t-i)}/α²)`. -/
lemma s196_f_le {N t i : ℕ} (hi : i < t) (h2t : 2 * t ≤ N) :
    s172f N t i ≤ s172α t ^ (2 * (N - t)) / s172α t ^ (2 * t) *
      exp (N * (1 / 2 : ℝ) ^ (2 * t - i) / s172α t ^ 2) := by
  have hα := s172α_bounds t
  set α := s172α t
  set x := (1 / 2 : ℝ) ^ (2 * t - i)
  have hx0 : 0 ≤ x := by positivity
  have hαp : 0 < α := by linarith
  have hα2 : 0 < α ^ 2 := by positivity
  have hβ : 1 - 2 * ((1 / 2 : ℝ) ^ t * (1 - (1 / 2 : ℝ) ^ t)) ≤ α ^ 2 := by
    have : α = 1 - (1 / 2 : ℝ) ^ t * (1 - (1 / 2 : ℝ) ^ t) := rfl
    rw [this]; nlinarith [sq_nonneg ((1 / 2 : ℝ) ^ t * (1 - (1 / 2 : ℝ) ^ t))]
  have hbase : 1 - 2 * ((1 / 2 : ℝ) ^ t * (1 - (1 / 2 : ℝ) ^ t)) + x ≤ α ^ 2 * exp (x / α ^ 2) := by
    have h1 : 1 + x / α ^ 2 ≤ exp (x / α ^ 2) := by linarith [Real.add_one_le_exp (x / α ^ 2)]
    have h2 : α ^ 2 * (1 + x / α ^ 2) = α ^ 2 + x := by field_simp
    nlinarith
  have hb0 : 0 ≤ 1 - 2 * ((1 / 2 : ℝ) ^ t * (1 - (1 / 2 : ℝ) ^ t)) + x := by
    nlinarith [sq_nonneg ((1 / 2 : ℝ) ^ t - 1 / 2), pow_le_one₀ (n := t)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)]
  unfold s172f
  simp only [hi.ne, ↓reduceIte]
  set m := N - (2 * t - i)
  have hm : m ≤ N := Nat.sub_le _ _
  have hm2 : N - t - t ≤ m := by omega
  calc (1 - 2 * ((1 / 2 : ℝ) ^ t * (1 - (1 / 2 : ℝ) ^ t)) + x) ^ m
      ≤ (α ^ 2 * exp (x / α ^ 2)) ^ m := pow_le_pow_left₀ hb0 hbase m
    _ = α ^ (2 * m) * exp (m * (x / α ^ 2)) := by
        rw [mul_pow, ← pow_mul, ← exp_natCast_mul]
    _ ≤ α ^ (2 * (N - t - t)) * exp (N * x / α ^ 2) := by
        have hm' : (m : ℝ) ≤ N := by exact_mod_cast hm
        refine mul_le_mul (pow_le_pow_of_le_one hαp.le hα.2 (by omega))
          (exp_le_exp.2 ?_) (exp_pos _).le (by positivity)
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_right hm' (by positivity)
    _ = α ^ (2 * (N - t)) / α ^ (2 * t) * exp (N * x / α ^ 2) := by
        congr 1
        rw [eq_div_iff (by positivity), ← pow_add]
        congr 1; omega

/-- **The ratio for a pool.** -/
theorem s196_ratio_le {N d t : ℕ} (ht1 : 1 ≤ t) (h2t : 2 * t ≤ N) (htd : t < d) :
    s196R N d t ≤ 1 / s196μ N d t +
      1 / s172α t ^ (2 * t) * ∑ i ∈ range t,
        ((t : ℝ) ^ 2 / (d - t : ℕ)) ^ i * exp (N * (1 / 2 : ℝ) ^ (2 * t - i) / s172α t ^ 2) := by
  unfold s196R s196μ
  have hα := s172α_bounds t
  set α := s172α t
  have hαp : 0 < α := by linarith
  have hC : (0 : ℝ) < d.choose t := by exact_mod_cast Nat.choose_pos htd.le
  set ρ := (t : ℝ) ^ 2 / (d - t : ℕ)
  rw [sum_range_succ, add_div, add_comm]
  refine add_le_add (le_of_eq ?_) ?_
  · simp only [Nat.choose_self, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_mul]
    unfold s172f
    simp only [↓reduceIte]
    change (α ^ (N - t)) / ((d.choose t : ℝ) * α ^ (2 * (N - t))) = _
    rw [pow_mul', sq]
    field_simp
  · rw [sum_div, mul_sum]
    refine sum_le_sum fun i hi => ?_
    have hi' := mem_range.1 hi
    have hr := s172_choose_ratio hi'.le htd
    have hf := s196_f_le hi' h2t
    have hf0 := s172f_nonneg N t i
    have hE0 : 0 ≤ exp (N * (1 / 2 : ℝ) ^ (2 * t - i) / α ^ 2) := (exp_pos _).le
    rw [div_le_iff₀ (by positivity)]
    calc (t.choose i : ℝ) * ((d - t).choose (t - i) : ℝ) * s172f N t i
        ≤ (ρ ^ i * (d.choose t : ℝ)) * (α ^ (2 * (N - t)) / α ^ (2 * t) *
            exp (N * (1 / 2 : ℝ) ^ (2 * t - i) / α ^ 2)) := by
          gcongr
      _ = _ := by field_simp

/-! ## Convexity: the largest terms are at the ends -/

/-- `z ↦ z L + c 2^z` is convex, so on `[x, y]` it is at most its larger end value. -/
lemma s196_convex_max {L c : ℝ} (hc : 0 ≤ c) {x y z : ℝ} (hz : z ∈ Set.Icc x y) :
    z * L + c * exp (z * log 2) ≤
      max (x * L + c * exp (x * log 2)) (y * L + c * exp (y * log 2)) := by
  have hconv : ConvexOn ℝ Set.univ fun z : ℝ => z * L + c * exp (z * log 2) := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab => ?_⟩
    have he := convexOn_exp.2 (Set.mem_univ (u * log 2)) (Set.mem_univ (v * log 2)) ha hb hab
    simp only [smul_eq_mul] at he ⊢
    have h1 : (a * u + b * v) * log 2 = a * (u * log 2) + b * (v * log 2) := by ring
    rw [h1]
    nlinarith [mul_le_mul_of_nonneg_left he hc]
  exact hconv.le_max_of_mem_Icc (Set.mem_univ _) (Set.mem_univ _) hz

/-- For `1 ≤ i ≤ n`: `ρ^i exp(c 2^i) ≤ ρ exp(2c) + ρ^n exp(c 2^n)`. -/
lemma s196_term_le {ρ c : ℝ} (hρ : 0 < ρ) (hc : 0 ≤ c) {i n : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) :
    ρ ^ i * exp (c * 2 ^ i) ≤ ρ * exp (2 * c) + ρ ^ n * exp (c * 2 ^ n) := by
  have hrep : ∀ m : ℕ, ρ ^ m * exp (c * 2 ^ m) = exp (m * log ρ + c * exp (m * log 2)) := by
    intro m
    rw [exp_add, ← rpow_natCast, rpow_def_of_pos hρ, ← rpow_natCast 2 m,
      rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring_nf
  have h := s196_convex_max (L := log ρ) hc (x := 1) (y := n) (z := i)
    ⟨by exact_mod_cast hi1, by exact_mod_cast hin⟩
  have h1 := hrep 1
  simp only [pow_one, Nat.cast_one] at h1
  rw [hrep i, hrep n]
  have e1 : exp (1 * log ρ + c * exp (1 * log 2)) = ρ * exp (2 * c) := by
    rw [← h1]; ring_nf
  rcases le_total (1 * log ρ + c * exp (1 * log 2)) (n * log ρ + c * exp (n * log 2))
    with h' | h'
  · rw [max_eq_right h'] at h
    have : 0 ≤ ρ * exp (2 * c) := by positivity
    linarith [exp_le_exp.2 h]
  · rw [max_eq_left h'] at h
    have := exp_le_exp.2 h
    rw [e1] at this
    have : 0 ≤ exp (n * log ρ + c * exp (n * log 2)) := (exp_pos _).le
    linarith

/-- **The ratio with the ends**: for `2 ≤ t`, `2t ≤ N`, `t < d`, `ρ = t²/(d-t)`,
`c = N 4^{-t}/α²`: `R ≤ 1/μ(d) + α^{-2t}(e^{c} + (t-1)(ρ e^{2c} + ρ^{t-1} e^{c 2^{t-1}}))`. -/
theorem s196_ratio_le' {N d t : ℕ} (ht2 : 2 ≤ t) (h2t : 2 * t ≤ N) (htd : t < d) :
    s196R N d t ≤ 1 / s196μ N d t +
      1 / s172α t ^ (2 * t) * (exp (N * (1 / 2 : ℝ) ^ (2 * t) / s172α t ^ 2) +
        (t - 1 : ℕ) * ((t : ℝ) ^ 2 / (d - t : ℕ) *
            exp (2 * (N * (1 / 2 : ℝ) ^ (2 * t) / s172α t ^ 2)) +
          ((t : ℝ) ^ 2 / (d - t : ℕ)) ^ (t - 1) *
            exp (N * (1 / 2 : ℝ) ^ (2 * t) / s172α t ^ 2 * 2 ^ (t - 1)))) := by
  refine (s196_ratio_le (by omega) h2t htd).trans ?_
  have hα := s172α_bounds t
  set α := s172α t
  have hαp : 0 < α := by linarith
  set c := N * (1 / 2 : ℝ) ^ (2 * t) / α ^ 2 with hcdef
  have hc : 0 ≤ c := by positivity
  set ρ := (t : ℝ) ^ 2 / (d - t : ℕ)
  have hdt : (0 : ℝ) < (d - t : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt htd
  have hρ : 0 < ρ := by
    have : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
    positivity
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hexp : ∀ i ∈ range t, exp (N * (1 / 2 : ℝ) ^ (2 * t - i) / α ^ 2) = exp (c * 2 ^ i) := by
    intro i hi
    congr 1
    have hi' := mem_range.1 hi
    have : (1 / 2 : ℝ) ^ (2 * t - i) = (1 / 2 : ℝ) ^ (2 * t) * 2 ^ i := by
      have e : 2 * t = (2 * t - i) + i := by omega
      rw [e, pow_add]
      simp only [Nat.add_sub_cancel]
      rw [mul_assoc, ← mul_pow]
      norm_num
    rw [this, hcdef]
    ring
  rw [sum_congr rfl fun i hi => by rw [hexp i hi]]
  rw [← Finset.sum_range_add_sum_Ico _ (by omega : 1 ≤ t)]
  simp only [range_one, sum_singleton, pow_zero, one_mul]
  refine add_le_add (by rw [mul_one]) ?_
  calc ∑ i ∈ Ico 1 t, ρ ^ i * exp (c * 2 ^ i)
      ≤ ∑ _i ∈ Ico 1 t, (ρ * exp (2 * c) + ρ ^ (t - 1) * exp (c * 2 ^ (t - 1))) :=
        sum_le_sum fun i hi => by
          have := mem_Ico.1 hi
          exact s196_term_le hρ hc this.1 (by omega)
    _ = _ := by
        rw [sum_const, Nat.card_Ico, nsmul_eq_mul]

end Modal
