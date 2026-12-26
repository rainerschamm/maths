import Maths.Statements.S196C3Blocks

/-!
# S196, stage 5: Claim 3, the overlap event (monograph Theorem 10.25, `thm:axiom-share-upper`,
Step 3 of the proof of (a), Claim 3)

Notation of `S196Plan.lean` and `S196C3Blocks.lean`: `m = |J'|`, pairwise disjoint `t`-sets
`T_i ⊆ univ \ Q`, `V° = univ \ T*`, `α = s172α t`, `ϑ = m 2^{1-t}`. For `I ⊆ J'` and patterns
`a_i ⊆ T_i` the overlap is `ov(I, (a_i)) = ∑_{v ∈ Q} (mult(v) - 1)` with
`mult(v) = #{i ∈ I : a_v = a_i}` (`s196ov`); `𝒪` (`s196O`) says `2 ov < |I| g` whenever
`|I| ≥ m₀`.

**Theorem** (`s196_claim3`, discharges the plan's `s196Claim3`). If `8ϑ ≤ 1` and `t ≤ g`, then
`Pr(G1⁻ ∧ ¬𝒪) ≤ Pr(G1⁻) · 2^m (1 + 8ϑ²)^{|Q|} (2^t 2^{-g})^{m₀}`.

**Proof** (the book's Markov argument, written as a union bound). For fixed `I` and `(a_i)`
(`s196_pr_fixed`): if `2 ov ≥ |I| g`, the *profile* `P v = {i ∈ I : a_v = a_i}` (if it has at
least two elements, else `∅`) has `∑_{v ∈ Q} (|P v| - 1) = ov` (`s196_profile`). For a fixed
profile, `Pr(G1⁻ ∧ all i ∈ P v match at v) ≤ Pr(G1⁻) ∏_{v ∈ Q} (2^{1-t})^{|P v|}`
(`s196_pr_profile`, by the blocks: `Pr(¬bad ∧ a_v = a) ≤ α 2^{1-t}`). Weighting each profile
by `4^{∑ (|P v| - 1)} 2^{-|I| g} ≥ 1` (Markov) and summing over all profiles gives
`2^{-|I|g} ∏_{v ∈ Q} ∑_{S ⊆ I, |S| ≠ 1} 4^{|S|-1} (2^{1-t})^{|S|}`, and each factor is at
most `1 + 8ϑ²` (`s196_profile_sum`: `∑_{r ≥ 2} C(|I|,r) 4^{r-1} y^r ≤ (4|I|y)²/(4(1-4|I|y))`).
Then a union bound over `I` (at most `2^m`) and the patterns (`2^{t|I|}`), with
`(2^t 2^{-g})^{|I|} ≤ (2^t 2^{-g})^{m₀}`.

**Deviations.** The book bounds `E⁻[4^{(mult(v)-1)^+}]` through `Pr⁻(mult(v) ≥ r')`; here the
same sum appears from the expansion over profiles. The book's exponent `k` in `(1 + 8ϑ²)^k` is
`|Q|` here.

**Not formalised** here: the book's specialisation `e^{m'} 2^{-10h|I|}` and
`Pr⁻(¬𝒪) ≤ 2^{-m'h}` (asymptotic, stage 6).

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Real Modal.Random

variable {k b : ℕ}

/-- The profiles: for `v ∈ Q` a set `P v ⊆ I` with `|P v| ≠ 1`; `P v = ∅` for `v ∉ Q`. -/
def s196Prof (Q : Finset (Fin k)) (I : Finset (Fin b)) : Fin k → Finset (Finset (Fin b)) :=
  fun v => if v ∈ Q then I.powerset.filter (fun S => S.card ≠ 1) else {∅}

lemma s196_prof_mem {Q : Finset (Fin k)} {I : Finset (Fin b)} {P : Fin k → Finset (Fin b)}
    (hP : P ∈ Fintype.piFinset (s196Prof Q I)) (w : Fin k) :
    P w ⊆ I ∧ (w ∉ Q → P w = ∅) := by
  have := Fintype.mem_piFinset.1 hP w
  by_cases hw : w ∈ Q
  · simp only [s196Prof, hw, ↓reduceIte, mem_filter, mem_powerset] at this
    exact ⟨this.1, fun h => absurd hw h⟩
  · simp only [s196Prof, hw, ↓reduceIte, mem_singleton] at this
    exact ⟨by rw [this]; exact empty_subset _, fun _ => this⟩

/-- The profile of a frame. -/
lemma s196_profile (Q : Finset (Fin k)) (Ts : Fin b → Finset (Fin k)) (I : Finset (Fin b))
    (as : Fin b → Finset (Fin k)) (e : Fin k × Fin k → Bool) :
    ∃ P ∈ Fintype.piFinset (s196Prof Q I),
      ∑ v ∈ Q, ((P v).card - 1) = s196ov Q Ts I as e ∧
        ∀ v ∈ Q, ∀ i ∈ P v, s172Pat (Ts i) e v = as i := by
  classical
  let F : Fin k → Finset (Fin b) := fun v => I.filter fun i => s172Pat (Ts i) e v = as i
  let P : Fin k → Finset (Fin b) := fun v => if v ∈ Q ∧ 2 ≤ (F v).card then F v else ∅
  refine ⟨P, Fintype.mem_piFinset.2 fun v => ?_, ?_, ?_⟩
  · by_cases hv : v ∈ Q
    · simp only [s196Prof, hv, ↓reduceIte, mem_filter, mem_powerset, P, true_and]
      split_ifs with h2
      · exact ⟨filter_subset _ _, by omega⟩
      · simp
    · simp [s196Prof, hv, P]
  · unfold s196ov
    refine sum_congr rfl fun v hv => ?_
    simp only [P, hv, true_and]
    split_ifs with h2
    · rfl
    · simp only [card_empty, zero_tsub]
      change 0 = (F v).card - 1
      omega
  · intro v hv i hi
    simp only [P, hv, true_and] at hi
    split_ifs at hi with h2
    · exact (mem_filter.1 hi).2
    · simp at hi

/-- **A fixed profile.** -/
theorem s196_pr_profile {t : ℕ} {Q : Finset (Fin k)} {J' I : Finset (Fin b)}
    {Ts : Fin b → Finset (Fin k)}
    (hT : ∀ i ∈ J', (Ts i).card = t ∧ Disjoint (Ts i) Q)
    (hdisj : ∀ i ∈ J', ∀ i' ∈ J', i ≠ i' → Disjoint (Ts i) (Ts i')) (hI : I ⊆ J')
    {as : Fin b → Finset (Fin k)} (has : ∀ i ∈ I, as i ⊆ Ts i)
    {P : Fin k → Finset (Fin b)} (hP : P ∈ Fintype.piFinset (s196Prof Q I)) :
    pr (1 / 2 : ℝ) (fun e => s196G1minus J' Ts e ∧
        ∀ v ∈ Q, ∀ i ∈ P v, s172Pat (Ts i) e v = as i) ≤
      pr (1 / 2 : ℝ) (s196G1minus J' Ts) * ∏ v ∈ Q, (2 * (1 / 2 : ℝ) ^ t) ^ (P v).card := by
  classical
  have hcard : ∀ i ∈ J', (Ts i).card = t := fun i hi => (hT i hi).1
  set V := univ \ s196Star J' Ts
  have hQV : Q ⊆ V := fun v hv => mem_sdiff.2 ⟨mem_univ _, fun h => by
    obtain ⟨i, hi, hvi⟩ := mem_biUnion.1 h
    exact disjoint_left.1 (hT i hi).2 hvi hv⟩
  set E : Fin k → Fin b → (Fin k × Fin k → Bool) → Prop := fun w i e =>
    ¬ s172Bad (Ts i) (s172Data (Ts i) e) w ∧ (i ∈ P w → s172Pat (Ts i) e w = as i)
  have hsub : ∀ e, (s196G1minus J' Ts e ∧ ∀ v ∈ Q, ∀ i ∈ P v, s172Pat (Ts i) e v = as i) →
      ∀ w ∈ V, ∀ i ∈ J', E w i e := by
    rintro e ⟨h1, h2⟩ w hw i hi
    simp only [E]
    refine ⟨(s196_G1L_iff subset_rfl e).1 h1 w hw i hi, fun hiP => ?_⟩
    by_cases hwQ : w ∈ Q
    · exact h2 w hwQ i hiP
    · rw [(s196_prof_mem hP w).2 hwQ] at hiP; simp at hiP
  have hdep : ∀ w ∈ V, ∀ i ∈ J', Random.DependsOn (E w i) (s172Kw (Ts i) w) :=
    fun w hw i hi e e' h => and_congr (s196_G1L_dep hi hw e e' h)
      (imp_congr_right fun _ => s196_dep_pat (as i) e e' h)
  set y : ℝ := 2 * (1 / 2 : ℝ) ^ t
  have hc : ∀ w ∈ V, ∀ i ∈ J', pr (1 / 2 : ℝ) (E w i) ≤
      s172α t * (if i ∈ P w then y else 1) := by
    intro w hw i hi
    have hwi : w ∉ Ts i := s196_not_mem_T hi (mem_sdiff.1 hw).2
    split_ifs with hiP
    · have hiI : i ∈ I := (s196_prof_mem hP w).1 hiP
      have := s196_pr_notbad_pat (hcard i hi) hwi (has i hiI)
      refine le_trans (pr_mono (by norm_num) (by norm_num) ?_) this
      intro e h
      exact ⟨h.1, h.2 hiP⟩
    · rw [mul_one, ← s196_pr_notbad_eq (hcard i hi) hwi]
      exact pr_mono (by norm_num) (by norm_num) fun e h => h.1
  calc _ ≤ pr (1 / 2 : ℝ) (fun e => ∀ w ∈ V, ∀ i ∈ J', E w i e) :=
        pr_mono (by norm_num) (by norm_num) hsub
    _ ≤ ∏ w ∈ V, ∏ i ∈ J', s172α t * (if i ∈ P w then y else 1) :=
        s196_pr_blocks_le hdisj V (fun w hw => (mem_sdiff.1 hw).2) J' subset_rfl E hdep _ hc
    _ = (∏ _w ∈ V, ∏ _i ∈ J', s172α t) * ∏ w ∈ V, y ^ (P w).card := by
        rw [← prod_mul_distrib]
        refine prod_congr rfl fun w _ => ?_
        rw [prod_mul_distrib, prod_ite_mem, prod_const, prod_const,
          inter_eq_right.2 ((s196_prof_mem hP w).1.trans hI)]
    _ = _ := by
        rw [← s196_pr_G1L hcard hdisj subset_rfl]
        congr 1
        refine (prod_subset hQV fun w _ hwQ => ?_).symm
        rw [(s196_prof_mem hP w).2 hwQ, card_empty, pow_zero]

/-- **The sum over the profiles of one point.** -/
theorem s196_profile_sum (I : Finset (Fin b)) {y ϑ : ℝ} (hy : 0 ≤ y) (hIy : I.card * y ≤ ϑ)
    (hϑ : 8 * ϑ ≤ 1) :
    ∑ S ∈ I.powerset.filter (fun S => S.card ≠ 1), (4 : ℝ) ^ (S.card - 1) * y ^ S.card ≤
      1 + 8 * ϑ ^ 2 := by
  set n := I.card
  set z : ℝ := 4 * n * y with hz
  have hny : 0 ≤ (n : ℝ) * y := by positivity
  have hz0 : 0 ≤ z := by positivity
  have hz1 : z ≤ 1 / 2 := by rw [hz]; nlinarith
  rw [sum_filter]
  rw [sum_powerset_apply_card (fun r => if r ≠ 1 then (4 : ℝ) ^ (r - 1) * y ^ r else 0)]
  have hterm : ∀ r ∈ range (n + 1),
      (n.choose r) • (if r ≠ 1 then (4 : ℝ) ^ (r - 1) * y ^ r else 0) ≤
        (if r = 0 then 1 else 0) + (if 2 ≤ r then z ^ r / 4 else 0) := by
    intro r _
    rw [nsmul_eq_mul]
    rcases Nat.lt_or_ge r 2 with hr | hr
    · interval_cases r <;> simp
    · have hr0 : r ≠ 0 := by omega
      have hr1 : r ≠ 1 := by omega
      simp only [hr1, ne_eq, not_false_eq_true, ↓reduceIte, hr0, hr, zero_add]
      have hc : (n.choose r : ℝ) ≤ (n : ℝ) ^ r := by exact_mod_cast Nat.choose_le_pow n r
      have h4 : (4 : ℝ) ^ (r - 1) = 4 ^ r / 4 := by
        rw [eq_div_iff (by norm_num), ← pow_succ, Nat.sub_add_cancel (by omega)]
      rw [h4, hz, mul_pow, mul_pow]
      have : (0 : ℝ) ≤ 4 ^ r / 4 * y ^ r := by positivity
      calc (n.choose r : ℝ) * (4 ^ r / 4 * y ^ r) ≤ (n : ℝ) ^ r * (4 ^ r / 4 * y ^ r) :=
            mul_le_mul_of_nonneg_right hc this
        _ = _ := by ring
  refine (sum_le_sum hterm).trans ?_
  rw [sum_add_distrib, sum_ite_eq' (range (n + 1)) 0 (fun _ => (1 : ℝ))]
  simp only [mem_range, Nat.zero_lt_succ, ↓reduceIte]
  rw [← sum_filter]
  have hfil : (range (n + 1)).filter (fun r => 2 ≤ r) = Ico 2 (n + 1) := by
    ext r; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [hfil, ← sum_div]
  have hg := geom_sum_Ico_le_of_lt_one (m := 2) (n := n + 1) hz0 (by linarith)
  have h2 : z ^ 2 / (1 - z) ≤ 2 * z ^ 2 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg z]
  have h3 : z ^ 2 ≤ 16 * ϑ ^ 2 := by
    rw [hz]
    have : 4 * (n : ℝ) * y ≤ 4 * ϑ := by nlinarith
    nlinarith
  have : (∑ i ∈ Ico 2 (n + 1), z ^ i) / 4 ≤ 2 * z ^ 2 / 4 :=
    div_le_div_of_nonneg_right (hg.trans h2) (by norm_num)
  linarith

/-- **Claim 3 for fixed `I` and `(a_i)`.** -/
theorem s196_pr_fixed {t g : ℕ} {Q : Finset (Fin k)} {J' I : Finset (Fin b)}
    {Ts : Fin b → Finset (Fin k)}
    (hT : ∀ i ∈ J', (Ts i).card = t ∧ Disjoint (Ts i) Q)
    (hdisj : ∀ i ∈ J', ∀ i' ∈ J', i ≠ i' → Disjoint (Ts i) (Ts i')) (hI : I ⊆ J')
    {as : Fin b → Finset (Fin k)} (has : ∀ i ∈ I, as i ⊆ Ts i)
    (hϑ : 8 * ((J'.card : ℝ) * 2 * (1 / 2 : ℝ) ^ t) ≤ 1) :
    pr (1 / 2 : ℝ) (fun e => s196G1minus J' Ts e ∧ I.card * g ≤ 2 * s196ov Q Ts I as e) ≤
      pr (1 / 2 : ℝ) (s196G1minus J' Ts) * ((1 / 2 : ℝ) ^ (I.card * g) *
        (1 + 8 * ((J'.card : ℝ) * 2 * (1 / 2 : ℝ) ^ t) ^ 2) ^ Q.card) := by
  classical
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hhalf1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set y : ℝ := 2 * (1 / 2 : ℝ) ^ t
  set ϑ : ℝ := (J'.card : ℝ) * 2 * (1 / 2 : ℝ) ^ t
  set G := pr (1 / 2 : ℝ) (s196G1minus J' Ts)
  have hG0 : 0 ≤ G := pr_nonneg hhalf hhalf1 _
  set A := Fintype.piFinset (s196Prof Q I)
  let W : (Fin k → Finset (Fin b)) → ℕ := fun P => ∑ v ∈ Q, ((P v).card - 1)
  let Ev : (Fin k → Finset (Fin b)) → (Fin k × Fin k → Bool) → Prop := fun P e =>
    s196G1minus J' Ts e ∧ ∀ v ∈ Q, ∀ i ∈ P v, s172Pat (Ts i) e v = as i
  have hsub : ∀ e, (s196G1minus J' Ts e ∧ I.card * g ≤ 2 * s196ov Q Ts I as e) →
      ∃ P ∈ A, I.card * g ≤ 2 * W P ∧ Ev P e := by
    rintro e ⟨h1, h2⟩
    obtain ⟨P, hP, hW, hm⟩ := s196_profile Q Ts I as e
    exact ⟨P, hP, by simp only [W, hW]; exact h2, h1, hm⟩
  have hterm : ∀ P ∈ A, pr (1 / 2 : ℝ) (fun e => I.card * g ≤ 2 * W P ∧ Ev P e) ≤
      (1 / 2 : ℝ) ^ (I.card * g) * G * ∏ v ∈ Q, ((4 : ℝ) ^ ((P v).card - 1) * y ^ (P v).card) := by
    intro P hP
    have hEv := s196_pr_profile (Q := Q) hT hdisj hI has hP
    have hprod : ∏ v ∈ Q, ((4 : ℝ) ^ ((P v).card - 1) * y ^ (P v).card) =
        (4 : ℝ) ^ W P * ∏ v ∈ Q, y ^ (P v).card := by
      rw [prod_mul_distrib, prod_pow_eq_pow_sum]
    rw [hprod]
    by_cases hC : I.card * g ≤ 2 * W P
    · have h1 : (1 : ℝ) ≤ (1 / 2 : ℝ) ^ (I.card * g) * 4 ^ W P := by
        have : (2 : ℝ) ^ (I.card * g) ≤ 4 ^ W P := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
          exact pow_le_pow_right₀ (by norm_num) hC
        rw [one_div_pow, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity), one_mul]
        exact this
      have hpos : 0 ≤ G * ∏ v ∈ Q, y ^ (P v).card := mul_nonneg hG0 (by positivity)
      calc pr (1 / 2 : ℝ) (fun e => I.card * g ≤ 2 * W P ∧ Ev P e)
          = pr (1 / 2 : ℝ) (Ev P) := pr_congr fun e => by simp [hC]
        _ ≤ G * ∏ v ∈ Q, y ^ (P v).card := hEv
        _ ≤ ((1 / 2 : ℝ) ^ (I.card * g) * 4 ^ W P) * (G * ∏ v ∈ Q, y ^ (P v).card) :=
            le_mul_of_one_le_left hpos h1
        _ = _ := by ring
    · calc pr (1 / 2 : ℝ) (fun e => I.card * g ≤ 2 * W P ∧ Ev P e) = 0 := by
            unfold pr; simp [hC]
        _ ≤ _ := by positivity
  have hswap : ∑ P ∈ A, ∏ v ∈ Q, ((4 : ℝ) ^ ((P v).card - 1) * y ^ (P v).card) =
      ∏ v ∈ Q, ∑ S ∈ I.powerset.filter (fun S => S.card ≠ 1),
        (4 : ℝ) ^ (S.card - 1) * y ^ S.card := by
    let φ : Fin k → Finset (Fin b) → ℝ := fun v S =>
      if v ∈ Q then (4 : ℝ) ^ (S.card - 1) * y ^ S.card else 1
    have h1 : ∀ P ∈ A, ∏ v ∈ Q, ((4 : ℝ) ^ ((P v).card - 1) * y ^ (P v).card) =
        ∏ v, φ v (P v) := by
      intro P _
      simp only [φ]
      rw [prod_ite_mem, univ_inter]
    rw [sum_congr rfl h1, ← prod_univ_sum]
    have h2 : ∀ v, ∑ S ∈ s196Prof Q I v, φ v S = if v ∈ Q then ∑ S ∈ I.powerset.filter
        (fun S => S.card ≠ 1), (4 : ℝ) ^ (S.card - 1) * y ^ S.card else 1 := by
      intro v
      by_cases hv : v ∈ Q
      · simp only [φ, s196Prof, hv, ↓reduceIte]
      · simp [φ, s196Prof, hv]
    rw [prod_congr rfl fun v _ => h2 v, prod_ite_mem, univ_inter]
  have hfac : ∀ v ∈ Q, ∑ S ∈ I.powerset.filter (fun S => S.card ≠ 1),
      (4 : ℝ) ^ (S.card - 1) * y ^ S.card ≤ 1 + 8 * ϑ ^ 2 := by
    intro v _
    refine s196_profile_sum I (by positivity) ?_ hϑ
    have : (I.card : ℝ) ≤ J'.card := by exact_mod_cast card_le_card hI
    have hy : (0 : ℝ) ≤ y := by positivity
    calc (I.card : ℝ) * y ≤ J'.card * y := mul_le_mul_of_nonneg_right this hy
      _ = ϑ := by simp only [y, ϑ]; ring
  calc _ ≤ pr (1 / 2 : ℝ) (fun e => ∃ P ∈ A, I.card * g ≤ 2 * W P ∧ Ev P e) :=
        pr_mono hhalf hhalf1 hsub
    _ ≤ ∑ P ∈ A, pr (1 / 2 : ℝ) (fun e => I.card * g ≤ 2 * W P ∧ Ev P e) :=
        pr_exists_le hhalf hhalf1 _ _
    _ ≤ ∑ P ∈ A, (1 / 2 : ℝ) ^ (I.card * g) * G *
          ∏ v ∈ Q, ((4 : ℝ) ^ ((P v).card - 1) * y ^ (P v).card) := sum_le_sum hterm
    _ = (1 / 2 : ℝ) ^ (I.card * g) * G * ∏ v ∈ Q, ∑ S ∈ I.powerset.filter
          (fun S => S.card ≠ 1), (4 : ℝ) ^ (S.card - 1) * y ^ S.card := by
        rw [← mul_sum, hswap]
    _ ≤ (1 / 2 : ℝ) ^ (I.card * g) * G * ∏ _v ∈ Q, (1 + 8 * ϑ ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact prod_le_prod₀ (fun v _ => sum_nonneg fun S _ => by positivity) hfac
    _ = _ := by rw [prod_const]; ring

/-- **Claim 3** (the plan's `s196Claim3`). -/
theorem s196_claim3 : s196Claim3 := by
  intro k b t g m₀ Q J' Ts hT hdisj hϑ htg
  classical
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hhalf1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set G := pr (1 / 2 : ℝ) (s196G1minus J' Ts)
  have hG0 : 0 ≤ G := pr_nonneg hhalf hhalf1 _
  set ϑ : ℝ := (J'.card : ℝ) * 2 * (1 / 2 : ℝ) ^ t
  set 𝓘 := J'.powerset.filter fun I => m₀ ≤ I.card
  let 𝓐 : (I : Finset (Fin b)) → Finset ((i : Fin b) → i ∈ I → Finset (Fin k)) := fun I =>
    I.pi fun i => (Ts i).powerset
  let asf : (I : Finset (Fin b)) → ((i : Fin b) → i ∈ I → Finset (Fin k)) →
      Fin b → Finset (Fin k) := fun I as' i => if h : i ∈ I then as' i h else ∅
  have hsub : ∀ e, (s196G1minus J' Ts e ∧ ¬ s196O Q J' Ts g m₀ e) →
      ∃ I ∈ 𝓘, ∃ as' ∈ 𝓐 I, s196G1minus J' Ts e ∧
        I.card * g ≤ 2 * s196ov Q Ts I (asf I as') e := by
    rintro e ⟨h1, h2⟩
    simp only [s196O, not_forall, not_lt, exists_prop] at h2
    obtain ⟨I, hIJ, hm, as, has, hov⟩ := h2
    refine ⟨I, mem_filter.2 ⟨mem_powerset.2 hIJ, hm⟩, fun i _ => as i,
      mem_pi.2 fun i hi => mem_powerset.2 (has i hi), h1, ?_⟩
    have : s196ov Q Ts I (asf I fun i _ => as i) e = s196ov Q Ts I as e := by
      unfold s196ov
      refine sum_congr rfl fun v _ => ?_
      congr 2
      exact filter_congr fun i hi => by simp only [asf, hi, ↓reduceDIte]
    rw [this]; exact hov
  have hterm : ∀ I ∈ 𝓘, ∀ as' ∈ 𝓐 I, pr (1 / 2 : ℝ) (fun e => s196G1minus J' Ts e ∧
      I.card * g ≤ 2 * s196ov Q Ts I (asf I as') e) ≤
        G * ((1 / 2 : ℝ) ^ (I.card * g) * (1 + 8 * ϑ ^ 2) ^ Q.card) := by
    intro I hI as' has'
    have hIJ : I ⊆ J' := mem_powerset.1 (mem_filter.1 hI).1
    refine s196_pr_fixed hT hdisj hIJ (fun i hi => ?_) hϑ
    simp only [asf, hi, ↓reduceDIte]
    exact mem_powerset.1 (mem_pi.1 has' i hi)
  have hcardA : ∀ I ∈ 𝓘, ((𝓐 I).card : ℝ) = (2 ^ t : ℝ) ^ I.card := by
    intro I hI
    have hIJ : I ⊆ J' := mem_powerset.1 (mem_filter.1 hI).1
    simp only [𝓐, card_pi, card_powerset]
    rw [prod_congr rfl fun i hi => by rw [(hT i (hIJ hi)).1], prod_const]
    push_cast; ring
  have hbase0 : (0 : ℝ) ≤ 2 ^ t * (1 / 2 : ℝ) ^ g := by positivity
  have hbase1 : (2 : ℝ) ^ t * (1 / 2 : ℝ) ^ g ≤ 1 := by
    rw [one_div_pow, mul_one_div, div_le_one (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) htg
  have hI2 : ∀ I ∈ 𝓘, ((2 : ℝ) ^ t) ^ I.card * (1 / 2 : ℝ) ^ (I.card * g) ≤
      (2 ^ t * (1 / 2 : ℝ) ^ g) ^ m₀ := by
    intro I hI
    rw [mul_comm I.card g, pow_mul, ← mul_pow]
    exact pow_le_pow_of_le_one hbase0 hbase1 (mem_filter.1 hI).2
  have h𝓘 : (𝓘.card : ℝ) ≤ 2 ^ J'.card := by
    have : 𝓘.card ≤ 2 ^ J'.card := (card_filter_le _ _).trans (card_powerset J').le
    exact_mod_cast this
  calc _ ≤ pr (1 / 2 : ℝ) (fun e => ∃ I ∈ 𝓘, ∃ as' ∈ 𝓐 I, s196G1minus J' Ts e ∧
        I.card * g ≤ 2 * s196ov Q Ts I (asf I as') e) := pr_mono hhalf hhalf1 hsub
    _ ≤ ∑ I ∈ 𝓘, ∑ as' ∈ 𝓐 I, pr (1 / 2 : ℝ) (fun e => s196G1minus J' Ts e ∧
          I.card * g ≤ 2 * s196ov Q Ts I (asf I as') e) := by
        refine (pr_exists_le hhalf hhalf1 _ _).trans (sum_le_sum fun I _ => ?_)
        exact pr_exists_le hhalf hhalf1 _ _
    _ ≤ ∑ I ∈ 𝓘, ∑ _as' ∈ 𝓐 I,
          G * ((1 / 2 : ℝ) ^ (I.card * g) * (1 + 8 * ϑ ^ 2) ^ Q.card) :=
        sum_le_sum fun I hI => sum_le_sum fun as' has' => hterm I hI as' has'
    _ = ∑ I ∈ 𝓘, G * (1 + 8 * ϑ ^ 2) ^ Q.card *
          (((2 : ℝ) ^ t) ^ I.card * (1 / 2 : ℝ) ^ (I.card * g)) := by
        refine sum_congr rfl fun I hI => ?_
        rw [sum_const, nsmul_eq_mul, hcardA I hI]; ring
    _ ≤ ∑ _I ∈ 𝓘, G * (1 + 8 * ϑ ^ 2) ^ Q.card * (2 ^ t * (1 / 2 : ℝ) ^ g) ^ m₀ :=
        sum_le_sum fun I hI => mul_le_mul_of_nonneg_left (hI2 I hI) (by positivity)
    _ ≤ G * s196c3 Q.card J'.card t g m₀ := by
        rw [sum_const, nsmul_eq_mul, s196c3]
        have : (0 : ℝ) ≤ G * (1 + 8 * ϑ ^ 2) ^ Q.card * (2 ^ t * (1 / 2 : ℝ) ^ g) ^ m₀ := by
          positivity
        calc (𝓘.card : ℝ) * (G * (1 + 8 * ϑ ^ 2) ^ Q.card * (2 ^ t * (1 / 2 : ℝ) ^ g) ^ m₀)
            ≤ 2 ^ J'.card * (G * (1 + 8 * ϑ ^ 2) ^ Q.card * (2 ^ t * (1 / 2 : ℝ) ^ g) ^ m₀) :=
              mul_le_mul_of_nonneg_right h𝓘 this
          _ = _ := by simp only [ϑ]; ring

end Modal
