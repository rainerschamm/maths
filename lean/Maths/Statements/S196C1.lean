import Maths.Statements.S196Pool

/-!
# S196, stage 3: Claim 1 at a fixed size (monograph Theorem 10.25, `thm:axiom-share-upper`,
Step 1 of the proof of (a), Claim 1)

Notation of `S196Plan.lean`: uniform labelled frames `e : Fin k × Fin k → Bool` (`pr (1/2)`, all
`k²` arrows, loops included), `t = |T|`, `q = 2^{-t}`, `α = s172α t = 1 - q(1-q)`, (G1) relative
to `V` (`s196G1V`), the local (G2ᵢ) (`s196G2loc`), the candidates `s196Cand` and the event `S`
(`s196S`).

* `s196_pr_CXQ_low` (the lower tail in (G2ᵢ)(i)): for `T ⊆ V`, `Q ⊆ V` disjoint from `T`,
  `a ⊆ T`, `s ∈ T`,
  `Pr(G1_V(T) ∧ |C_a ∩ Ξ_s ∩ Q| < m) ≤ 2^m α^{|V|-t} (1 - q/4)^{|Q|}`.
* `s196_pr_UV_high` (the upper tail in (G2ᵢ)(ii)): for `T ⊆ V`, `j ≤ t`, `a ⊆ T`,
  `Pr(G1_V(T) ∧ m ≤ |U_a ∩ V|) ≤ C(|V|-t, m) (q 2^{-j})^m α^{|V|-t-m}`.
* `s196_pr_notG2loc`: `Pr(G1_V(T) ∧ ¬G2ᵢ(T)) ≤ Pr(G1_V(T)) η` with
  `η = s196ηloc |V| |Q| t j g r`
  (the union bound over the fewer than `2^t` cells and the `t` points `s`).
* `s196_claim1` (**Claim 1 at a fixed size**, discharges the plan's `s196Claim1`): for a pool
  `P` disjoint from `Q`, `V = Q ∪ P`, `N = |Q| + |P|`, `1 ≤ t ≤ |P|`, `r ≤ j ≤ t`, if
  `η = s196ηloc N |Q| t j g r < 1` then `Pr(¬S) ≤ R(N, |P|, t)/(1-η)² - 1`.

**Proof.** The book bounds `Pr(¬S_i) ≤ Pr(X = 0) + E[X] ζ`; here, as planned, the second-moment
reduction `s196_pool_sm` (Lemma S at a fixed size) is applied with the second condition (G2ᵢ),
so that only `Pr(G1_V(T) ∧ ¬G2ᵢ(T)) ≤ η Pr(G1_V(T))` is needed. The tails are the book's
Chernoff and binomial bounds in the exponential-moment form of `s172_low` and `s172_high`
(the book conditions on (G1ᵢ) and uses that the data of the points of `V_i \ T` are independent
and uniform; here the joint events with (G1ᵢ) are computed directly). In (i) the book's `ω/5` is
`2jg` (as in the plan); in (ii) the threshold is `|U_a ∩ V_i| + r ≤ j`.

**Not formalised** here: the asymptotic size of the bound (that `R → 1` and `η → 0` for the
parameters of the book, stage 6, with `s196_lemmaS`).

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Real Modal.Random

variable {k : ℕ}

section tails

variable {V T Q : Finset (Fin k)}

lemma s196_CXQ_eq (hQV : Q ⊆ V) (D : s172D k) (a : Finset (Fin k))
    (s : Fin k) :
    (V \ T).filter (fun w => w ∈ Q ∧ ((D w).1 = a ∧ s ∈ (D w).2)) = s196CXQ Q T D a s := by
  ext w
  simp only [s196CXQ, s172CX, mem_filter, mem_sdiff, mem_inter, mem_univ, true_and]
  constructor
  · rintro ⟨⟨-, hT⟩, hQ, hc⟩
    exact ⟨⟨hT, hc⟩, hQ⟩
  · rintro ⟨⟨hT, hc⟩, hQ⟩
    exact ⟨⟨hQV hQ, hT⟩, hQ, hc⟩

lemma s196_UV_eq (T : Finset (Fin k)) (j : ℕ) (D : s172D k) (a : Finset (Fin k)) :
    (V \ T).filter (fun w => (D w).1 = a ∧ Disjoint (D w).2 (s172Sig0 T j)) =
      s172U T j D a ∩ V := by
  ext w
  simp only [s172U, mem_filter, mem_sdiff, mem_inter, mem_univ, true_and]
  tauto

/-- **The lower tail of `|C_a ∩ Ξ_s ∩ Q|`**, jointly with (G1) relative to `V`. -/
theorem s196_pr_CXQ_low (hTV : T ⊆ V) (hQV : Q ⊆ V) (hQT : Disjoint Q T) {a : Finset (Fin k)}
    (ha : a ⊆ T) {s : Fin k} (hs : s ∈ T) (m : ℕ) :
    pr (1 / 2 : ℝ) (fun e => s196G1V V T (s172Data T e) ∧
        (s196CXQ Q T (s172Data T e) a s).card < m) ≤
      2 ^ m * s172α T.card ^ (V.card - T.card) * (1 - (1 / 2 : ℝ) ^ T.card / 4) ^ Q.card := by
  classical
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hhalf1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set q := (1 / 2 : ℝ) ^ T.card with hqdef
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := pow_le_one₀ hhalf hhalf1
  have hα := s172α_bounds T.card
  have h := s172_low hhalf hhalf1 (V \ T) (s172Kw T)
    (fun w hw w' hw' hne => s172Kw_disj (mem_sdiff.1 hw).2 (mem_sdiff.1 hw').2 hne)
    (fun w e => ¬ s172Bad T (s172Data T e) w)
    (fun w e => w ∈ Q ∧ ((s172Data T e w).1 = a ∧ s ∈ (s172Data T e w).2))
    (fun w hw => (s172_dep_bad (mem_sdiff.1 hw).2).not)
    (fun w hw => s172_dep_data (mem_sdiff.1 hw).2 (fun d => w ∈ Q ∧ (d.1 = a ∧ s ∈ d.2)))
    (fun w _ e h => s172_B1_notbad h.2) m
  have hev : (fun e => s196G1V V T (s172Data T e) ∧
      (s196CXQ Q T (s172Data T e) a s).card < m) =
      (fun e => (∀ w ∈ V \ T, ¬ s172Bad T (s172Data T e) w) ∧
        ((V \ T).filter fun w => w ∈ Q ∧
          ((s172Data T e w).1 = a ∧ s ∈ (s172Data T e w).2)).card < m) :=
    funext fun e => by rw [s196_G1V_iff, s196_CXQ_eq hQV]
  rw [hev]
  refine h.trans ?_
  have hfac : ∀ w ∈ V \ T,
      pr (1 / 2 : ℝ) (fun e => ¬ s172Bad T (s172Data T e) w) -
        pr (1 / 2 : ℝ) (fun e => w ∈ Q ∧ ((s172Data T e w).1 = a ∧
          s ∈ (s172Data T e w).2)) / 2 ≤
      s172α T.card * (if w ∈ Q then 1 - q / 4 else 1) := by
    intro w hw
    have hwT := (mem_sdiff.1 hw).2
    rw [s172_pr_notbad hwT]
    have hαe : 1 - (1 / 2 : ℝ) ^ T.card * (1 - (1 / 2 : ℝ) ^ T.card) = s172α T.card := rfl
    rw [hαe]
    by_cases hwQ : w ∈ Q
    · rw [pr_congr (fun e => and_iff_right hwQ), s172_pr_B1 hwT ha hs]
      simp only [hwQ, ↓reduceIte]
      rw [← hqdef]
      nlinarith
    · have hite : (if w ∈ Q then 1 - q / 4 else (1 : ℝ)) = 1 := by simp [hwQ]
      rw [hite, mul_one]
      have := pr_nonneg hhalf hhalf1 (fun e => w ∈ Q ∧ ((s172Data T e w).1 = a ∧
        s ∈ (s172Data T e w).2))
      linarith
  have hfac0 : ∀ w ∈ V \ T, 0 ≤
      pr (1 / 2 : ℝ) (fun e => ¬ s172Bad T (s172Data T e) w) -
        pr (1 / 2 : ℝ) (fun e => w ∈ Q ∧ ((s172Data T e w).1 = a ∧
          s ∈ (s172Data T e w).2)) / 2 := by
    intro w hw
    have h1 := pr_mono hhalf hhalf1 (fun e (h : w ∈ Q ∧ ((s172Data T e w).1 = a ∧
      s ∈ (s172Data T e w).2)) => s172_B1_notbad (T := T) h.2)
    have h2 := pr_nonneg hhalf hhalf1 (fun e => w ∈ Q ∧ ((s172Data T e w).1 = a ∧
        s ∈ (s172Data T e w).2))
    linarith
  have hprod := prod_le_prod₀ hfac0 hfac
  rw [prod_mul_distrib, prod_const, prod_ite_mem, prod_const] at hprod
  have hVQ : (V \ T) ∩ Q = Q := by
    refine inter_eq_right.2 fun w hw => mem_sdiff.2 ⟨hQV hw, disjoint_left.1 hQT hw⟩
  rw [hVQ, s196_card_out hTV] at hprod
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hprod (by positivity)

/-- **The upper tail of `|U_a ∩ V|`**, jointly with (G1) relative to `V`. -/
theorem s196_pr_UV_high (hTV : T ⊆ V) {j : ℕ} (hj : j ≤ T.card) {a : Finset (Fin k)}
    (ha : a ⊆ T) (m : ℕ) :
    pr (1 / 2 : ℝ) (fun e => s196G1V V T (s172Data T e) ∧
        m ≤ (s172U T j (s172Data T e) a ∩ V).card) ≤
      ((V.card - T.card).choose m : ℝ) * ((1 / 2 : ℝ) ^ T.card * (1 / 2 : ℝ) ^ j) ^ m *
        s172α T.card ^ (V.card - T.card - m) := by
  classical
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hhalf1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hS := s172Sig0_sub T j
  have hSc := s172Sig0_card hj
  have h := s172_high hhalf hhalf1 (V \ T) (s172Kw T)
    (fun w hw w' hw' hne => s172Kw_disj (mem_sdiff.1 hw).2 (mem_sdiff.1 hw').2 hne)
    (fun w e => ¬ s172Bad T (s172Data T e) w)
    (fun w e => (s172Data T e w).1 = a ∧ Disjoint (s172Data T e w).2 (s172Sig0 T j))
    (fun w hw => (s172_dep_bad (mem_sdiff.1 hw).2).not)
    (fun w hw => s172_dep_data (mem_sdiff.1 hw).2
      (fun d => d.1 = a ∧ Disjoint d.2 (s172Sig0 T j))) m
  have hev : (fun e => s196G1V V T (s172Data T e) ∧
      m ≤ (s172U T j (s172Data T e) a ∩ V).card) =
      (fun e => (∀ w ∈ V \ T, ¬ s172Bad T (s172Data T e) w) ∧
        m ≤ ((V \ T).filter fun w => (s172Data T e w).1 = a ∧
          Disjoint (s172Data T e w).2 (s172Sig0 T j)).card) :=
    funext fun e => by rw [s196_G1V_iff, s196_UV_eq]
  rw [hev]
  refine h.trans (le_of_eq ?_)
  rw [sum_congr rfl fun S hS' => by
    have hSW : S ⊆ V \ T := (mem_powersetCard.1 hS').1
    rw [prod_congr rfl fun w hw => s172_pr_B2 (mem_sdiff.1 (hSW hw)).2 ha hS,
      prod_congr rfl fun w hw => s172_pr_notbad (mem_sdiff.1 (mem_sdiff.1 hw).1).2, prod_const,
      prod_const, card_sdiff_of_subset hSW, (mem_powersetCard.1 hS').2, s196_card_out hTV,
      hSc]]
  rw [sum_const, card_powersetCard, s196_card_out hTV, nsmul_eq_mul]
  unfold s172α
  ring

/-- **(G2ᵢ) fails rarely**: `Pr(G1_V(T) ∧ ¬G2ᵢ(T)) ≤ Pr(G1_V(T)) η`,
`η = s196ηloc |V| |Q| t j g r`. -/
theorem s196_pr_notG2loc (hTV : T ⊆ V) (hQV : Q ⊆ V) (hQT : Disjoint Q T) {j g r : ℕ}
    (hj : j ≤ T.card) :
    pr (1 / 2 : ℝ) (fun e => s196G1V V T (s172Data T e) ∧
        ¬ s196G2loc Q V T j g r (s172Data T e)) ≤
      pr (1 / 2 : ℝ) (fun e => s196G1V V T (s172Data T e)) *
        s196ηloc V.card Q.card T.card j g r := by
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hhalf1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set t := T.card
  set n := V.card - t
  set q := (1 / 2 : ℝ) ^ t
  set α := s172α t
  set m := j + 1 - r
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := pow_le_one₀ hhalf hhalf1
  have hα := s172α_bounds t
  rw [s196_pr_G1V hTV]
  have hαe : 1 - (1 / 2 : ℝ) ^ T.card * (1 - (1 / 2 : ℝ) ^ T.card) = α := rfl
  rw [hαe]
  set P := (T.powerset.erase T)
  have hsub : ∀ e : Fin k × Fin k → Bool,
      (s196G1V V T (s172Data T e) ∧ ¬ s196G2loc Q V T j g r (s172Data T e)) →
      ∃ a ∈ P, (∃ s ∈ T, s196G1V V T (s172Data T e) ∧
          (s196CXQ Q T (s172Data T e) a s).card < 2 * j * g) ∨
        (s196G1V V T (s172Data T e) ∧ m ≤ (s172U T j (s172Data T e) a ∩ V).card) := by
    rintro e ⟨h1, h2⟩
    simp only [s196G2loc, not_forall, not_and_or, not_le] at h2
    obtain ⟨a, haT, hne, h⟩ := h2
    refine ⟨a, mem_erase.2 ⟨hne, haT⟩, ?_⟩
    rcases h with ⟨s, hs, hlt⟩ | hlt
    · exact Or.inl ⟨s, hs, h1, hlt⟩
    · exact Or.inr ⟨h1, by omega⟩
  have hterm : ∀ a ∈ P, pr (1 / 2 : ℝ) (fun e => (∃ s ∈ T, s196G1V V T (s172Data T e) ∧
          (s196CXQ Q T (s172Data T e) a s).card < 2 * j * g) ∨
        (s196G1V V T (s172Data T e) ∧ m ≤ (s172U T j (s172Data T e) a ∩ V).card)) ≤
      α ^ n * (t * 2 ^ (2 * j * g) * (1 - q / 4) ^ Q.card +
        (n.choose m : ℝ) * (2 * q * (1 / 2 : ℝ) ^ j) ^ m) := by
    intro a haP
    have ha : a ⊆ T := mem_powerset.1 (mem_of_mem_erase haP)
    refine (pr_or_le hhalf hhalf1 _ _).trans ?_
    have h1 : pr (1 / 2 : ℝ) (fun e => ∃ s ∈ T, s196G1V V T (s172Data T e) ∧
        (s196CXQ Q T (s172Data T e) a s).card < 2 * j * g) ≤
        α ^ n * (t * 2 ^ (2 * j * g) * (1 - q / 4) ^ Q.card) := by
      refine (pr_exists_le hhalf hhalf1 _ _).trans ?_
      refine (sum_le_sum fun s hs => s196_pr_CXQ_low hTV hQV hQT ha hs (2 * j * g)).trans
        (le_of_eq ?_)
      rw [sum_const, nsmul_eq_mul]
      ring
    have h2 : pr (1 / 2 : ℝ) (fun e => s196G1V V T (s172Data T e) ∧
        m ≤ (s172U T j (s172Data T e) a ∩ V).card) ≤
        α ^ n * ((n.choose m : ℝ) * (2 * q * (1 / 2 : ℝ) ^ j) ^ m) := by
      refine (s196_pr_UV_high hTV hj ha m).trans ?_
      by_cases hjn : m ≤ n
      · have hpow : α ^ (n - m) ≤ α ^ n * 2 ^ m := by
          have : α ^ n = α ^ (n - m) * α ^ m := by
            rw [← pow_add]; congr 1; omega
          rw [this, mul_assoc]
          have h2a : 1 ≤ α ^ m * 2 ^ m := by
            rw [← mul_pow]; exact one_le_pow₀ (by linarith)
          have : 0 ≤ α ^ (n - m) := pow_nonneg (by linarith) _
          nlinarith
        have hc : (0 : ℝ) ≤ (n.choose m : ℝ) * (q * (1 / 2 : ℝ) ^ j) ^ m := by
          positivity
        calc (n.choose m : ℝ) * (q * (1 / 2 : ℝ) ^ j) ^ m * α ^ (n - m)
            ≤ (n.choose m : ℝ) * (q * (1 / 2 : ℝ) ^ j) ^ m *
                (α ^ n * 2 ^ m) := mul_le_mul_of_nonneg_left hpow hc
          _ = _ := by ring
      · rw [Nat.choose_eq_zero_of_lt (by omega)]
        simp
    nlinarith
  calc _ ≤ pr (1 / 2 : ℝ) (fun e => ∃ a ∈ P, (∃ s ∈ T, s196G1V V T (s172Data T e) ∧
          (s196CXQ Q T (s172Data T e) a s).card < 2 * j * g) ∨
        (s196G1V V T (s172Data T e) ∧ m ≤ (s172U T j (s172Data T e) a ∩ V).card)) :=
        pr_mono hhalf hhalf1 hsub
    _ ≤ ∑ a ∈ P, pr (1 / 2 : ℝ) (fun e => (∃ s ∈ T, s196G1V V T (s172Data T e) ∧
          (s196CXQ Q T (s172Data T e) a s).card < 2 * j * g) ∨
        (s196G1V V T (s172Data T e) ∧ m ≤ (s172U T j (s172Data T e) a ∩ V).card)) :=
        pr_exists_le hhalf hhalf1 _ _
    _ ≤ ∑ a ∈ P, α ^ n * (t * 2 ^ (2 * j * g) * (1 - q / 4) ^ Q.card +
        (n.choose m : ℝ) * (2 * q * (1 / 2 : ℝ) ^ j) ^ m) := sum_le_sum hterm
    _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        have hP : (P.card : ℝ) ≤ 2 ^ t := by
          have : P.card ≤ 2 ^ t := (card_erase_le).trans (card_powerset T).le
          exact_mod_cast this
        have h0 : 0 ≤ α ^ n * (t * 2 ^ (2 * j * g) * (1 - q / 4) ^ Q.card +
            (n.choose m : ℝ) * (2 * q * (1 / 2 : ℝ) ^ j) ^ m) := by
          have : 0 ≤ 1 - q / 4 := by linarith
          have : 0 ≤ α := by linarith
          positivity
        calc (P.card : ℝ) * (α ^ n * (t * 2 ^ (2 * j * g) * (1 - q / 4) ^ Q.card +
            (n.choose m : ℝ) * (2 * q * (1 / 2 : ℝ) ^ j) ^ m))
            ≤ 2 ^ t * (α ^ n * (t * 2 ^ (2 * j * g) * (1 - q / 4) ^ Q.card +
              (n.choose m : ℝ) * (2 * q * (1 / 2 : ℝ) ^ j) ^ m)) :=
              mul_le_mul_of_nonneg_right hP h0
          _ = _ := by unfold s196ηloc; ring

end tails

/-- **Claim 1 at a fixed size** (the plan's `s196Claim1`). -/
theorem s196_claim1 : s196Claim1 := by
  intro k Q P t j g r hPQ _ htP _ hjt hη
  have hV : (Q ∪ P).card = Q.card + P.card := card_union_of_disjoint hPQ.symm
  have h := s196_pool_sm (V := Q ∪ P) (D := P) subset_union_right htP
    (fun T e => s196G2loc Q (Q ∪ P) T j g r (s172Data T e)) hη ?_
  · rw [hV] at h
    exact h
  · intro T hT
    obtain ⟨hTP, hc⟩ := mem_powersetCard.1 hT
    have h1 := s196_pr_notG2loc (V := Q ∪ P) (Q := Q) (T := T) (j := j) (g := g) (r := r)
      (hTP.trans subset_union_right) subset_union_left
      (disjoint_of_subset_right hTP hPQ.symm) (by omega)
    rw [hc, hV] at h1
    linarith

end Modal
