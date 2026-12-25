import Maths.Random.S104SameA
import Maths.Random.S077BBnd

/-!
# S104, part 13: the pairs with the same seed, split and summed

For a configuration `ω` and a configuration `ω'` with the same seed:
* `s104_same_split`: `Pr(Good_ω ∧ Good_ω') = 0` unless `ω' = ω`, or `ω'` is of kind `TA`
  (`C' = C`, `B' = B`, `P' = P`, `R' = R` and `|D \ D'| > m₀`), or of kind `TB` (`C' = C`,
  `B' = B`, `|P \ P'| > m₀` and `|R ∩ R'| < j₀`); this uses the exclusions `N2`, `N3`, `N4`;
* `s104_fiber`: the configurations with given `S, C, B, P', R'` are determined by `(D', E')`;
* `s104_sum_TA`, `s104_sum_TB`: the sums of the pair bound over the two kinds;
* `s104_same_le`: the whole same-seed sum `s104Same` is at most
  `|Cfg| (q^α e₀^{n-t} + q^{2α} 2^{k²+ck+cb} e₀^{2(n-t-r-e)} (Z_A + Z_B))` with
  `Z_A = 2^{mr} (1 + δ_A/e₀²)^n C(r,d) Σ_E(d - m₀ - 1)` and
  `Z_B = (1 + δ_B/e₀²)^n C(b,m) Σ_R C(r,d) Σ_E(j₀)`,
  where `Σ_E(a) = ∑_j C(e,j) (n-e)^{e-j}/(e-j)! 2^{aj}` (`s077bSigD`) and
  `Σ_R = ∑_{h < j₀} C(r,h) (n-r)^{r-h}/(r-h)! 2^{mh}` (`s104SigR`).
-/

namespace Modal.S104

open Finset Modal Modal.Random Modal.S045 Modal.GenSM

variable {n : ℕ} {k c m b d r e m₀ j₀ : ℕ} {ω ω' : Fin 7 → Finset (Fin n)}

/-- Far choices of `D'` with the same `S, C, P, R`. -/
def s104TA (m₀ : ℕ) (ω ω' : Fin 7 → Finset (Fin n)) : Prop :=
  ω' 0 = ω 0 ∧ ω' 1 = ω 1 ∧ ω' 2 ∪ ω' 3 = ω 2 ∪ ω 3 ∧ ω' 2 = ω 2 ∧ ω' 4 ∪ ω' 5 = ω 4 ∪ ω 5 ∧
    m₀ < (ω 4 \ ω' 4).card

/-- Far choices of `P'` with the same `S, C, B`, whose `R'` meets `R` in fewer than `j₀`
points. -/
def s104TB (m₀ j₀ : ℕ) (ω ω' : Fin 7 → Finset (Fin n)) : Prop :=
  ω' 0 = ω 0 ∧ ω' 1 = ω 1 ∧ ω' 2 ∪ ω' 3 = ω 2 ∪ ω 3 ∧ m₀ < (ω 2 \ ω' 2).card ∧
    ((ω 4 ∪ ω 5) ∩ (ω' 4 ∪ ω' 5)).card < j₀

lemma s104_ne_card {X Y : Finset (Fin n)} (h : X.card = Y.card) (hne : X ≠ Y) :
    1 ≤ (X \ Y).card := by
  by_contra h'
  have h0 : X \ Y = ∅ := card_eq_zero.1 (by omega)
  exact hne (eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.1 h0) h.ge)

lemma s104_ite_nonneg (P : Prop) [Decidable P] {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ if P then y else 0 := by split_ifs <;> simp [hy]

open Classical in
/-- **The split of a same-seed pair.** -/
theorem s104_same_split (hω : ω ∈ s062Cfg n (s104sz k c m b d r e))
    (hω' : ω' ∈ s062Cfg n (s104sz k c m b d r e)) (h0 : ω' 0 = ω 0) :
    pr (1 / 2) (fun x => s104Good m₀ j₀ ω x ∧ s104Good m₀ j₀ ω' x) ≤
      (if ω' = ω then pr (1 / 2) (s104G ω) else 0) +
      (if s104TA m₀ ω ω' then pr (1 / 2) (fun x => s104G ω x ∧ s104G ω' x) else 0) +
      (if s104TB m₀ j₀ ω ω' then pr (1 / 2) (fun x => s104G ω x ∧ s104G ω' x) else 0) := by
  have hp := fun (P : (Fin n × Fin n → Bool) → Prop) =>
    pr_nonneg (p := 1 / 2) (by norm_num) (by norm_num) P
  by_cases hE : ω' = ω
  · subst hE
    rw [ite_eq_left rfl]
    have h1 : pr (1 / 2) (fun x => s104Good m₀ j₀ ω' x ∧ s104Good m₀ j₀ ω' x) ≤
        pr (1 / 2) (s104G ω') := pr_mono (by norm_num) (by norm_num) fun x h => h.1.1
    have := s104_ite_nonneg (s104TA m₀ ω' ω') (hp fun x => s104G ω' x ∧ s104G ω' x)
    have := s104_ite_nonneg (s104TB m₀ j₀ ω' ω') (hp fun x => s104G ω' x ∧ s104G ω' x)
    linarith
  have hmono : pr (1 / 2) (fun x => s104Good m₀ j₀ ω x ∧ s104Good m₀ j₀ ω' x) ≤
      pr (1 / 2) (fun x => s104G ω x ∧ s104G ω' x) :=
    pr_mono (by norm_num) (by norm_num) fun x h => ⟨h.1.1, h.2.1⟩
  have hz1 := s104_ite_nonneg (ω' = ω) (hp (s104G ω))
  have hz2 := s104_ite_nonneg (s104TA m₀ ω ω') (hp fun x => s104G ω x ∧ s104G ω' x)
  have hz3 := s104_ite_nonneg (s104TB m₀ j₀ ω ω') (hp fun x => s104G ω x ∧ s104G ω' x)
  by_cases hA : s104TA m₀ ω ω'
  · rw [ite_eq_left hA]; linarith
  by_cases hB : s104TB m₀ j₀ ω ω'
  · rw [ite_eq_left hB]; linarith
  refine le_trans ?_ (by linarith : (0 : ℝ) ≤ _)
  refine (pr_mono (by norm_num) (by norm_num) (B := fun _ => False) fun x ⟨g, g'⟩ => ?_).trans
    (le_of_eq (by unfold pr; simp))
  obtain ⟨eC, eB⟩ := s104_same_CB hω hω' g.1 g'.1 h0.symm
  have hc := s104_card hω
  have hc' := s104_card hω'
  by_cases hP : ω 2 = ω' 2
  · have eR := s104_same_R hω hω' g.1 g'.1 h0.symm hP
    by_cases hD : ω 4 = ω' 4
    · exact hE (s104_same_eq hω hω' g.1 g'.1 h0.symm hP hD).symm
    · have h1 := s104_ne_card (by rw [hc, hc']) hD
      have h3 : m₀ < (ω 4 \ ω' 4).card := by
        by_contra h'
        exact s104_N3_pair hω hω' g g' h0.symm hP h1 (by omega)
      exact hA ⟨h0, eC.symm, eB.symm, hP.symm, eR.symm, h3⟩
  · have h1 := s104_ne_card (by rw [hc, hc']) hP
    have h3 : m₀ < (ω 2 \ ω' 2).card := by
      by_contra h'
      exact s104_N2_pair hω hω' g g' h0.symm h1 (by omega)
    have h4 : ((ω 4 ∪ ω 5) ∩ (ω' 4 ∪ ω' 5)).card < j₀ := by
      by_contra h'
      exact s104_N4_pair hω hω' g g' h0.symm h3 (by omega)
    exact hB ⟨h0, eC.symm, eB.symm, h3, h4⟩

/-- `Σ_E(a) = ∑_j C(e,j) (n-e)^{e-j}/(e-j)! 2^{aj}`. -/
noncomputable def s104SigE (n e a : ℕ) : ℝ :=
  ∑ j ∈ range (e + 1), (e.choose j : ℝ) * (((n - e : ℕ) : ℝ) ^ (e - j) / (e - j).factorial) *
    2 ^ (a * j)

/-- `Σ_R = ∑_{h < j₀} C(r,h) (n-r)^{r-h}/(r-h)! 2^{mh}`. -/
noncomputable def s104SigR (n m r j₀ : ℕ) : ℝ :=
  ∑ h ∈ range j₀, (r.choose h : ℝ) * (((n - r : ℕ) : ℝ) ^ (r - h) / (r - h).factorial) *
    2 ^ (m * h)

lemma s104_SigE_le {n e a : ℕ} (hen : e < n) :
    s104SigE n e a ≤ (n.choose e : ℝ) * (1 + e * 2 ^ a / ((n - e : ℕ) : ℝ)) ^ e := by
  have h := s077b_SigD_le (m := a + 1) (m₀ := 0) hen
  have ha : a + 1 - (0 + 1) = a := by omega
  rw [ha] at h
  exact h

/-- The sum over the `R'` meeting `R` in fewer than `j₀` points. -/
lemma s104_sum_R (R : Finset (Fin n)) (hR : R.card = r) (m j₀ : ℕ) :
    ∑ R' ∈ (powersetCard r (univ : Finset (Fin n))).filter (fun R' => (R ∩ R').card < j₀),
      (2 : ℝ) ^ (m * (R ∩ R').card) ≤ s104SigR n m r j₀ := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun R' => (R ∩ R').card) (t := range j₀)
    (fun R' hR' => mem_range.2 (mem_filter.1 hR').2)]
  refine Finset.sum_le_sum fun h _ => ?_
  have hm := s062_sum_meet_le (i := h) R hR (fun _ => (1 : ℝ)) (fun _ => zero_le_one)
  simp only [prod_const_one, sum_const, nsmul_eq_mul, mul_one] at hm
  have hc : ((univ \ R).card : ℝ) = ((n - r : ℕ) : ℝ) := by
    rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hR]
  rw [hc] at hm
  have hsub : ((powersetCard r univ).filter (fun R' => (R ∩ R').card < j₀)).filter
      (fun R' => (R ∩ R').card = h) ⊆
      (powersetCard r (univ : Finset (Fin n))).filter (fun R' => (R ∩ R').card = h) :=
    fun R' hR' => mem_filter.2 ⟨(mem_filter.1 (mem_filter.1 hR').1).1, (mem_filter.1 hR').2⟩
  calc ∑ R' ∈ ((powersetCard r univ).filter (fun R' => (R ∩ R').card < j₀)).filter
        (fun R' => (R ∩ R').card = h), (2 : ℝ) ^ (m * (R ∩ R').card)
      = ∑ R' ∈ ((powersetCard r univ).filter (fun R' => (R ∩ R').card < j₀)).filter
        (fun R' => (R ∩ R').card = h), (2 : ℝ) ^ (m * h) :=
        Finset.sum_congr rfl fun R' hR' => by rw [(mem_filter.1 hR').2]
    _ ≤ ∑ R' ∈ (powersetCard r (univ : Finset (Fin n))).filter (fun R' => (R ∩ R').card = h),
        (2 : ℝ) ^ (m * h) := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = ((powersetCard r univ).filter fun R' => (R ∩ R').card = h).card *
        (2 : ℝ) ^ (m * h) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hm (by positivity)

/-- **The configurations with given `S, C, B, P', R'` are determined by `(D', E')`.** -/
theorem s104_fiber (P' R' : Finset (Fin n)) (Q : Finset (Fin n) → Prop) [DecidablePred Q]
    (F : Finset (Fin n) → Finset (Fin n) → ℝ) (hF : ∀ D E, 0 ≤ F D E) :
    ∑ ω' ∈ (s062Cfg n (s104sz k c m b d r e)).filter (fun ω' => ω' 0 = ω 0 ∧ ω' 1 = ω 1 ∧
        ω' 2 ∪ ω' 3 = ω 2 ∪ ω 3 ∧ ω' 2 = P' ∧ ω' 4 ∪ ω' 5 = R' ∧ Q (ω' 4)),
        F (ω' 4) (ω' 6) ≤
      ∑ D' ∈ (powersetCard d R').filter Q, ∑ E' ∈ powersetCard e (univ : Finset (Fin n)),
        F D' E' := by
  set T := (s062Cfg n (s104sz k c m b d r e)).filter (fun ω' => ω' 0 = ω 0 ∧ ω' 1 = ω 1 ∧
    ω' 2 ∪ ω' 3 = ω 2 ∪ ω 3 ∧ ω' 2 = P' ∧ ω' 4 ∪ ω' 5 = R' ∧ Q (ω' 4))
  rw [← Finset.sum_product' (f := F)]
  have hinj : Set.InjOn (fun ω' : Fin 7 → Finset (Fin n) => (ω' 4, ω' 6)) T := by
    intro x hx y hy hxy
    have hx' := mem_filter.1 (Finset.mem_coe.1 hx)
    have hy' := mem_filter.1 (Finset.mem_coe.1 hy)
    obtain ⟨x0, x1, xB, x2, xR, -⟩ := hx'.2
    obtain ⟨y0, y1, yB, y2, yR, -⟩ := hy'.2
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨e4, e6⟩ := hxy
    funext a
    fin_cases a
    · exact x0.trans y0.symm
    · exact x1.trans y1.symm
    · exact x2.trans y2.symm
    · show x 3 = y 3
      calc x 3 = (x 2 ∪ x 3) \ x 2 := s104_sdiff hx'.1 (show (2 : Fin 7) ≠ 3 by decide)
        _ = (y 2 ∪ y 3) \ y 2 := by rw [xB, yB, x2, y2]
        _ = y 3 := (s104_sdiff hy'.1 (show (2 : Fin 7) ≠ 3 by decide)).symm
    · exact e4
    · show x 5 = y 5
      calc x 5 = (x 4 ∪ x 5) \ x 4 := s104_sdiff hx'.1 (show (4 : Fin 7) ≠ 5 by decide)
        _ = (y 4 ∪ y 5) \ y 4 := by rw [xR, yR, e4]
        _ = y 5 := (s104_sdiff hy'.1 (show (4 : Fin 7) ≠ 5 by decide)).symm
    · exact e6
  have himg := Finset.sum_image (f := fun p : Finset (Fin n) × Finset (Fin n) => F p.1 p.2) hinj
  simp only at himg
  rw [← himg]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => hF p.1 p.2)
  intro p hp
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hp
  have hx' := mem_filter.1 hx
  obtain ⟨-, -, -, -, xR, xQ⟩ := hx'.2
  have hc := s104_card hx'.1
  refine mem_product.2 ⟨mem_filter.2 ⟨mem_powersetCard.2 ⟨?_, ?_⟩, xQ⟩,
    mem_powersetCard.2 ⟨subset_univ _, ?_⟩⟩
  · exact subset_union_left.trans xR.le
  · rw [hc]; rfl
  · rw [hc]; rfl

lemma s104_card_R (hdr : d ≤ r) (hω : ω ∈ s062Cfg n (s104sz k c m b d r e)) :
    (ω 4 ∪ ω 5).card = r := by
  rw [card_union_of_disjoint ((s062_mem_cfg.1 hω).2 4 5 (by decide)), s104_card hω,
    s104_card hω]
  simp [s104sz]; omega

lemma s104_card_B (hmb : m ≤ b) (hω : ω ∈ s062Cfg n (s104sz k c m b d r e)) :
    (ω 2 ∪ ω 3).card = b := by
  rw [card_union_of_disjoint ((s062_mem_cfg.1 hω).2 2 3 (by decide)), s104_card hω,
    s104_card hω]
  simp [s104sz]; omega

open Classical in
/-- **The pairs of kind `TA`**: `P' = P`, `R' = R`, `|D \ D'| > m₀`. -/
theorem s104_sum_TA (hmb : m ≤ b) (hdr : d ≤ r) (hω : ω ∈ s062Cfg n (s104sz k c m b d r e))
    {ε δ : ℝ} (hε : ∀ j, (1 - 1 / 2 : ℝ) ^ s104sz k c m b d r e (s104rq j).1 ≤ ε)
    (hδ : (1 - 1 / 2 : ℝ) ^ k + 2 * (1 - 1 / 2) ^ c + 2 * (1 - 1 / 2) ^ m +
        2 * (1 - 1 / 2) ^ (d + m₀ + 1) + 3 * (1 - 1 / 2) ^ e + 64 * ε ^ 2 ≤ δ)
    (he0 : 0 < s062e0 (1 - 1 / 2) (s104sz k c m b d r e) s104rq) :
    ∑ ω' ∈ (s062Cfg n (s104sz k c m b d r e)).filter (fun ω' => ω' 0 = ω 0),
        (if s104TA m₀ ω ω' then pr (1 / 2) (fun x => s104G ω x ∧ s104G ω' x) else 0) ≤
      (1 - 1 / 2 : ℝ) ^ (2 * (k * k + c * k + c * b + m * r + d * e)) *
        2 ^ (k * k + c * k + c * b) *
        (s062e0 (1 - 1 / 2) (s104sz k c m b d r e) s104rq ^
            (2 * (n - (k + c + b + r + e) - (r + e))) *
          (2 ^ (m * r) * (1 + δ / s062e0 (1 - 1 / 2) (s104sz k c m b d r e) s104rq ^ 2) ^ n)) *
        ((r.choose d : ℝ) * s104SigE n e (d - (m₀ + 1))) := by
  set e0 := s062e0 (1 - 1 / 2) (s104sz k c m b d r e) s104rq
  set K := (1 - 1 / 2 : ℝ) ^ (2 * (k * k + c * k + c * b + m * r + d * e)) *
    2 ^ (k * k + c * k + c * b) * (e0 ^ (2 * (n - (k + c + b + r + e) - (r + e))) *
      (2 ^ (m * r) * (1 + δ / e0 ^ 2) ^ n))
  have hK : 0 ≤ K := by
    have : 0 ≤ δ := le_trans (by positivity) hδ
    positivity
  have hc := s104_card hω
  have hR := s104_card_R hdr hω
  set T := (s062Cfg n (s104sz k c m b d r e)).filter (fun ω' => ω' 0 = ω 0 ∧ ω' 1 = ω 1 ∧
    ω' 2 ∪ ω' 3 = ω 2 ∪ ω 3 ∧ ω' 2 = ω 2 ∧ ω' 4 ∪ ω' 5 = ω 4 ∪ ω 5 ∧
      m₀ < (ω 4 \ ω' 4).card)
  rw [← sum_filter, filter_filter]
  -- the pair bound for each term
  have hterm : ∀ ω' ∈ (s062Cfg n (s104sz k c m b d r e)).filter
      (fun ω' => ω' 0 = ω 0 ∧ s104TA m₀ ω ω'),
      pr (1 / 2) (fun x => s104G ω x ∧ s104G ω' x) ≤
        K * 2 ^ ((ω 4 ∩ ω' 4).card * (ω 6 ∩ ω' 6).card) := by
    intro ω' hω'
    obtain ⟨hω', -, a0, a1, aB, a2, aR, aD⟩ := (mem_filter.1 hω')
    have hc' := s104_card hω'
    have hδ' : (1 - 1 / 2 : ℝ) ^ k + 2 * (1 - 1 / 2) ^ c + 2 * (1 - 1 / 2) ^ (ω 2 ∪ ω' 2).card +
        2 * (1 - 1 / 2) ^ (ω 4 ∪ ω' 4).card + 3 * (1 - 1 / 2) ^ e + 64 * ε ^ 2 ≤ δ := by
      have e2 : (ω 2 ∪ ω' 2).card = m := by rw [a2, union_self, hc]; rfl
      have e4 : (1 - 1 / 2 : ℝ) ^ (ω 4 ∪ ω' 4).card ≤ (1 - 1 / 2) ^ (d + m₀ + 1) := by
        refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
        have h1 := card_sdiff_add_card (ω 4) (ω' 4)
        have h2 : (ω' 4).card = d := by rw [hc']; rfl
        omega
      rw [e2]; linarith
    refine (s104_same_PB hω hω' a0.symm a1.symm aB.symm hmb hdr hε hδ' he0).trans
      (le_of_eq ?_)
    rw [a2, aR, inter_self, inter_self, hR, hc 2]
    simp only [K, pow_add]
    show _ = _ * (2 : ℝ) ^ ((ω 4 ∩ ω' 4).card * (ω 6 ∩ ω' 6).card)
    have : s104sz k c m b d r e 2 = m := rfl
    rw [this]; ring
  have hsub : (s062Cfg n (s104sz k c m b d r e)).filter
      (fun ω' => ω' 0 = ω 0 ∧ s104TA m₀ ω ω') ⊆ T := by
    intro ω' hω'
    obtain ⟨hω', -, hA⟩ := mem_filter.1 hω'
    exact mem_filter.2 ⟨hω', hA⟩
  have hfib := s104_fiber (k := k) (c := c) (m := m) (b := b) (d := d) (r := r) (e := e)
    (ω := ω) (ω 2) (ω 4 ∪ ω 5) (fun D' => m₀ < (ω 4 \ D').card)
    (fun D' E' => (2 : ℝ) ^ ((ω 4 ∩ D').card * (ω 6 ∩ E').card)) (fun _ _ => by positivity)
  have hfin : ∑ D' ∈ (powersetCard d (ω 4 ∪ ω 5)).filter (fun D' => m₀ < (ω 4 \ D').card),
      ∑ E' ∈ powersetCard e (univ : Finset (Fin n)),
        (2 : ℝ) ^ ((ω 4 ∩ D').card * (ω 6 ∩ E').card) ≤
      (r.choose d : ℝ) * s104SigE n e (d - (m₀ + 1)) := by
    calc _ ≤ ∑ D' ∈ powersetCard d (ω 4 ∪ ω 5), ∑ E' ∈ powersetCard e (univ : Finset (Fin n)),
          (2 : ℝ) ^ ((d - (m₀ + 1)) * (ω 6 ∩ E').card) := by
          refine (sum_le_sum fun D' hD' => sum_le_sum fun E' _ => ?_).trans
            (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity)
          obtain ⟨-, hD⟩ := mem_filter.1 hD'
          refine pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ ?_)
          have h1 := card_sdiff_add_card_inter (ω 4) D'
          have h2 : (ω 4).card = d := by rw [hc]; rfl
          omega
      _ ≤ ∑ D' ∈ powersetCard d (ω 4 ∪ ω 5), s104SigE n e (d - (m₀ + 1)) :=
          sum_le_sum fun D' _ => s077b_sum_D (ω 6) (by rw [hc]; rfl) _
      _ = _ := by rw [sum_const, card_powersetCard, hR, nsmul_eq_mul]
  calc ∑ ω' ∈ (s062Cfg n (s104sz k c m b d r e)).filter
        (fun ω' => ω' 0 = ω 0 ∧ s104TA m₀ ω ω'), pr (1 / 2) (fun x => s104G ω x ∧ s104G ω' x)
      ≤ ∑ ω' ∈ (s062Cfg n (s104sz k c m b d r e)).filter
        (fun ω' => ω' 0 = ω 0 ∧ s104TA m₀ ω ω'),
          K * 2 ^ ((ω 4 ∩ ω' 4).card * (ω 6 ∩ ω' 6).card) := sum_le_sum hterm
    _ ≤ ∑ ω' ∈ T, K * 2 ^ ((ω 4 ∩ ω' 4).card * (ω 6 ∩ ω' 6).card) :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = K * ∑ ω' ∈ T, (2 : ℝ) ^ ((ω 4 ∩ ω' 4).card * (ω 6 ∩ ω' 6).card) := by rw [mul_sum]
    _ ≤ K * ((r.choose d : ℝ) * s104SigE n e (d - (m₀ + 1))) :=
        mul_le_mul_of_nonneg_left (hfib.trans hfin) hK

open Classical in
/-- **The pairs of kind `TB`**: `|P \ P'| > m₀`, `|R ∩ R'| < j₀`. -/
theorem s104_sum_TB (hmb : m ≤ b) (hdr : d ≤ r) (hω : ω ∈ s062Cfg n (s104sz k c m b d r e))
    {ε δ : ℝ} (hε : ∀ j, (1 - 1 / 2 : ℝ) ^ s104sz k c m b d r e (s104rq j).1 ≤ ε)
    (hδ : (1 - 1 / 2 : ℝ) ^ k + 2 * (1 - 1 / 2) ^ c + 2 * (1 - 1 / 2) ^ (m + m₀ + 1) +
        2 * (1 - 1 / 2) ^ (2 * d - j₀) + 3 * (1 - 1 / 2) ^ e + 64 * ε ^ 2 ≤ δ)
    (he0 : 0 < s062e0 (1 - 1 / 2) (s104sz k c m b d r e) s104rq) :
    ∑ ω' ∈ (s062Cfg n (s104sz k c m b d r e)).filter (fun ω' => ω' 0 = ω 0),
        (if s104TB m₀ j₀ ω ω' then pr (1 / 2) (fun x => s104G ω x ∧ s104G ω' x) else 0) ≤
      (1 - 1 / 2 : ℝ) ^ (2 * (k * k + c * k + c * b + m * r + d * e)) *
        2 ^ (k * k + c * k + c * b) *
        (s062e0 (1 - 1 / 2) (s104sz k c m b d r e) s104rq ^
            (2 * (n - (k + c + b + r + e) - (r + e))) *
          (1 + δ / s062e0 (1 - 1 / 2) (s104sz k c m b d r e) s104rq ^ 2) ^ n) *
        ((b.choose m : ℝ) * s104SigR n m r j₀ * ((r.choose d : ℝ) * s104SigE n e j₀)) := by
  set e0 := s062e0 (1 - 1 / 2) (s104sz k c m b d r e) s104rq
  set K := (1 - 1 / 2 : ℝ) ^ (2 * (k * k + c * k + c * b + m * r + d * e)) *
    2 ^ (k * k + c * k + c * b) * (e0 ^ (2 * (n - (k + c + b + r + e) - (r + e))) *
      (1 + δ / e0 ^ 2) ^ n)
  have hK : 0 ≤ K := by
    have : 0 ≤ δ := le_trans (by positivity) hδ
    positivity
  have hc := s104_card hω
  have hR := s104_card_R hdr hω
  have hBc := s104_card_B hmb hω
  set R := ω 4 ∪ ω 5
  set f : (Fin 7 → Finset (Fin n)) → ℝ := fun ω' =>
    (2 : ℝ) ^ (m * (R ∩ (ω' 4 ∪ ω' 5)).card) * 2 ^ (j₀ * (ω 6 ∩ ω' 6).card)
  set S := (s062Cfg n (s104sz k c m b d r e)).filter (fun ω' => ω' 0 = ω 0 ∧ s104TB m₀ j₀ ω ω')
  rw [← sum_filter, filter_filter]
  -- the pair bound for each term
  have hterm : ∀ ω' ∈ S, pr (1 / 2) (fun x => s104G ω x ∧ s104G ω' x) ≤ K * f ω' := by
    intro ω' hω'
    obtain ⟨hω', -, a0, a1, aB, aP, aJ⟩ := (mem_filter.1 hω')
    have hc' := s104_card hω'
    have hDJ : (ω 4 ∩ ω' 4).card < j₀ :=
      lt_of_le_of_lt (card_le_card (inter_subset_inter subset_union_left subset_union_left)) aJ
    have hδ' : (1 - 1 / 2 : ℝ) ^ k + 2 * (1 - 1 / 2) ^ c + 2 * (1 - 1 / 2) ^ (ω 2 ∪ ω' 2).card +
        2 * (1 - 1 / 2) ^ (ω 4 ∪ ω' 4).card + 3 * (1 - 1 / 2) ^ e + 64 * ε ^ 2 ≤ δ := by
      have e2 : (1 - 1 / 2 : ℝ) ^ (ω 2 ∪ ω' 2).card ≤ (1 - 1 / 2) ^ (m + m₀ + 1) := by
        refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
        have h1 := card_sdiff_add_card (ω 2) (ω' 2)
        have h2 : (ω' 2).card = m := by rw [hc']; rfl
        omega
      have e4 : (1 - 1 / 2 : ℝ) ^ (ω 4 ∪ ω' 4).card ≤ (1 - 1 / 2) ^ (2 * d - j₀) := by
        refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
        have h1 := card_union_add_card_inter (ω 4) (ω' 4)
        have h2 : (ω' 4).card = d := by rw [hc']; rfl
        have h3 : (ω 4).card = d := by rw [hc]; rfl
        omega
      linarith
    refine (s104_same_PB hω hω' a0.symm a1.symm aB.symm hmb hdr hε hδ' he0).trans ?_
    have hP : (ω 2 ∩ ω' 2).card ≤ m := by
      refine (card_le_card inter_subset_left).trans ?_
      rw [hc]; rfl
    have hexp : k * k + c * k + c * b + (ω 2 ∩ ω' 2).card * (R ∩ (ω' 4 ∪ ω' 5)).card +
        (ω 4 ∩ ω' 4).card * (ω 6 ∩ ω' 6).card ≤ k * k + c * k + c * b +
          (m * (R ∩ (ω' 4 ∪ ω' 5)).card + j₀ * (ω 6 ∩ ω' 6).card) := by
      have := Nat.mul_le_mul_right (R ∩ (ω' 4 ∪ ω' 5)).card hP
      have := Nat.mul_le_mul_right (ω 6 ∩ ω' 6).card hDJ.le
      omega
    have h2 := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hexp
    simp only [K, f]
    rw [pow_add (2 : ℝ) (k * k + c * k + c * b), pow_add (2 : ℝ) (m * _)] at h2
    have e0p : 0 ≤ e0 ^ (2 * (n - (k + c + b + r + e) - (r + e))) * (1 + δ / e0 ^ 2) ^ n := by
      have : 0 ≤ δ := le_trans (by positivity) hδ
      positivity
    calc _ ≤ (1 - 1 / 2 : ℝ) ^ (2 * (k * k + c * k + c * b + m * r + d * e)) *
          (2 ^ (k * k + c * k + c * b) * (2 ^ (m * (R ∩ (ω' 4 ∪ ω' 5)).card) *
            2 ^ (j₀ * (ω 6 ∩ ω' 6).card))) *
          (e0 ^ (2 * (n - (k + c + b + r + e) - (r + e))) * (1 + δ / e0 ^ 2) ^ n) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) e0p
      _ = _ := by ring
  -- the fibres over `(P', R')`
  set t := powersetCard m (ω 2 ∪ ω 3) ×ˢ
    (powersetCard r (univ : Finset (Fin n))).filter (fun R' => (R ∩ R').card < j₀)
  have hmaps : ∀ ω' ∈ S, (ω' 2, ω' 4 ∪ ω' 5) ∈ t := by
    intro ω' hω'
    obtain ⟨hω', -, -, -, aB, -, aJ⟩ := (mem_filter.1 hω')
    have hc' := s104_card hω'
    refine mem_product.2 ⟨mem_powersetCard.2 ⟨subset_union_left.trans aB.le, ?_⟩,
      mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, s104_card_R hdr hω'⟩, aJ⟩⟩
    rw [hc']; rfl
  have hfib : ∀ y ∈ t, ∑ ω' ∈ S with (ω' 2, ω' 4 ∪ ω' 5) = y, f ω' ≤
      (2 : ℝ) ^ (m * (R ∩ y.2).card) * ((r.choose d : ℝ) * s104SigE n e j₀) := by
    rintro ⟨P', R'⟩ hy
    obtain ⟨-, hR'⟩ := mem_product.1 hy
    have hR'c : R'.card = r := by
      have := (mem_powersetCard.1 (mem_filter.1 hR').1).2; exact this
    have e1 : ∑ ω' ∈ S with (ω' 2, ω' 4 ∪ ω' 5) = (P', R'), f ω' =
        (2 : ℝ) ^ (m * (R ∩ R').card) * ∑ ω' ∈ S with (ω' 2, ω' 4 ∪ ω' 5) = (P', R'),
          (2 : ℝ) ^ (j₀ * (ω 6 ∩ ω' 6).card) := by
      rw [mul_sum]
      refine sum_congr rfl fun ω' hω' => ?_
      have := (mem_filter.1 hω').2
      simp only [Prod.mk.injEq] at this
      simp only [f, this.2]
    rw [e1]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsub : S.filter (fun ω' => (ω' 2, ω' 4 ∪ ω' 5) = (P', R')) ⊆
        (s062Cfg n (s104sz k c m b d r e)).filter (fun ω' => ω' 0 = ω 0 ∧ ω' 1 = ω 1 ∧
          ω' 2 ∪ ω' 3 = ω 2 ∪ ω 3 ∧ ω' 2 = P' ∧ ω' 4 ∪ ω' 5 = R' ∧ (fun _ => True) (ω' 4)) := by
      intro ω' hω'
      obtain ⟨hS, hy'⟩ := mem_filter.1 hω'
      obtain ⟨hω', -, a0, a1, aB, -, -⟩ := mem_filter.1 hS
      simp only [Prod.mk.injEq] at hy'
      exact mem_filter.2 ⟨hω', a0, a1, aB, hy'.1, hy'.2, trivial⟩
    refine (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
    refine (s104_fiber (k := k) (c := c) (m := m) (b := b) (d := d) (r := r) (e := e) (ω := ω)
      P' R' (fun _ => True) (fun _ E' => (2 : ℝ) ^ (j₀ * (ω 6 ∩ E').card))
      (fun _ _ => by positivity)).trans ?_
    rw [filter_true_of_mem (fun _ _ => trivial)]
    calc ∑ D' ∈ powersetCard d R', ∑ E' ∈ powersetCard e (univ : Finset (Fin n)),
          (2 : ℝ) ^ (j₀ * (ω 6 ∩ E').card)
        ≤ ∑ D' ∈ powersetCard d R', s104SigE n e j₀ :=
          sum_le_sum fun D' _ => s077b_sum_D (ω 6) (by rw [hc]; rfl) _
      _ = _ := by rw [sum_const, card_powersetCard, hR'c, nsmul_eq_mul]
  have hsumR := s104_sum_R R hR m j₀
  calc ∑ ω' ∈ S, pr (1 / 2) (fun x => s104G ω x ∧ s104G ω' x)
      ≤ ∑ ω' ∈ S, K * f ω' := sum_le_sum hterm
    _ = K * ∑ y ∈ t, ∑ ω' ∈ S with (ω' 2, ω' 4 ∪ ω' 5) = y, f ω' := by
        rw [← mul_sum, sum_fiberwise_of_maps_to hmaps]
    _ ≤ K * ∑ y ∈ t, (2 : ℝ) ^ (m * (R ∩ y.2).card) * ((r.choose d : ℝ) * s104SigE n e j₀) :=
        mul_le_mul_of_nonneg_left (sum_le_sum hfib) hK
    _ = K * ((b.choose m : ℝ) * (∑ R' ∈ (powersetCard r (univ : Finset (Fin n))).filter
          (fun R' => (R ∩ R').card < j₀), (2 : ℝ) ^ (m * (R ∩ R').card)) *
          ((r.choose d : ℝ) * s104SigE n e j₀)) := by
        rw [sum_product]
        simp only [← sum_mul, sum_const, card_powersetCard, hBc, nsmul_eq_mul]
    _ ≤ K * ((b.choose m : ℝ) * s104SigR n m r j₀ * ((r.choose d : ℝ) * s104SigE n e j₀)) := by
        refine mul_le_mul_of_nonneg_left ?_ hK
        have : 0 ≤ s104SigE n e j₀ := by unfold s104SigE; positivity
        gcongr

/-- **The same-seed sum.** -/
theorem s104_same_le (hmb : m ≤ b) (hdr : d ≤ r) {ε δA δB : ℝ}
    (hε : ∀ j, (1 - 1 / 2 : ℝ) ^ s104sz k c m b d r e (s104rq j).1 ≤ ε)
    (hδA : (1 - 1 / 2 : ℝ) ^ k + 2 * (1 - 1 / 2) ^ c + 2 * (1 - 1 / 2) ^ m +
        2 * (1 - 1 / 2) ^ (d + m₀ + 1) + 3 * (1 - 1 / 2) ^ e + 64 * ε ^ 2 ≤ δA)
    (hδB : (1 - 1 / 2 : ℝ) ^ k + 2 * (1 - 1 / 2) ^ c + 2 * (1 - 1 / 2) ^ (m + m₀ + 1) +
        2 * (1 - 1 / 2) ^ (2 * d - j₀) + 3 * (1 - 1 / 2) ^ e + 64 * ε ^ 2 ≤ δB)
    (he0 : 0 < s062e0 (1 - 1 / 2) (s104sz k c m b d r e) s104rq) :
    s104Same (1 / 2) (s104Data n k c m b d r e m₀ j₀) ≤
      ((s062Cfg n (s104sz k c m b d r e)).card : ℝ) *
        ((1 - 1 / 2 : ℝ) ^ (k * k + c * k + c * b + m * r + d * e) *
            s062e0 (1 - 1 / 2) (s104sz k c m b d r e) s104rq ^ (n - (k + c + b + r + e)) +
          ((1 - 1 / 2 : ℝ) ^ (2 * (k * k + c * k + c * b + m * r + d * e)) *
            2 ^ (k * k + c * k + c * b) *
            (s062e0 (1 - 1 / 2) (s104sz k c m b d r e) s104rq ^
                (2 * (n - (k + c + b + r + e) - (r + e))) *
              (2 ^ (m * r) * (1 + δA / s062e0 (1 - 1 / 2) (s104sz k c m b d r e) s104rq ^ 2) ^
                n)) *
            ((r.choose d : ℝ) * s104SigE n e (d - (m₀ + 1))) +
          (1 - 1 / 2 : ℝ) ^ (2 * (k * k + c * k + c * b + m * r + d * e)) *
            2 ^ (k * k + c * k + c * b) *
            (s062e0 (1 - 1 / 2) (s104sz k c m b d r e) s104rq ^
                (2 * (n - (k + c + b + r + e) - (r + e))) *
              (1 + δB / s062e0 (1 - 1 / 2) (s104sz k c m b d r e) s104rq ^ 2) ^ n) *
            ((b.choose m : ℝ) * s104SigR n m r j₀ * ((r.choose d : ℝ) * s104SigE n e j₀)))) := by
  classical
  unfold s104Same
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun ω hω => ?_
  show ∑ ω' ∈ (s062Cfg n (s104sz k c m b d r e)).filter (fun ω' => ω' 0 = ω 0),
    pr (1 / 2) (fun x => s104Good m₀ j₀ ω x ∧ s104Good m₀ j₀ ω' x) ≤ _
  have hsplit : ∀ ω' ∈ (s062Cfg n (s104sz k c m b d r e)).filter (fun ω' => ω' 0 = ω 0),
      pr (1 / 2) (fun x => s104Good m₀ j₀ ω x ∧ s104Good m₀ j₀ ω' x) ≤
        (if ω' = ω then pr (1 / 2) (s104G ω) else 0) +
        (if s104TA m₀ ω ω' then pr (1 / 2) (fun x => s104G ω x ∧ s104G ω' x) else 0) +
        (if s104TB m₀ j₀ ω ω' then pr (1 / 2) (fun x => s104G ω x ∧ s104G ω' x) else 0) :=
    fun ω' hω' => s104_same_split hω (mem_filter.1 hω').1 (mem_filter.1 hω').2
  refine (sum_le_sum hsplit).trans ?_
  rw [sum_add_distrib, sum_add_distrib]
  have hA := s104_sum_TA (m₀ := m₀) hmb hdr hω hε hδA he0
  have hB := s104_sum_TB (m₀ := m₀) (j₀ := j₀) hmb hdr hω hε hδB he0
  have hE : ∑ ω' ∈ (s062Cfg n (s104sz k c m b d r e)).filter (fun ω' => ω' 0 = ω 0),
      (if ω' = ω then pr (1 / 2) (s104G ω) else 0) ≤
      (1 - 1 / 2 : ℝ) ^ (k * k + c * k + c * b + m * r + d * e) *
        s062e0 (1 - 1 / 2) (s104sz k c m b d r e) s104rq ^ (n - (k + c + b + r + e)) := by
    rw [sum_ite_eq']
    have h1 : pr (1 / 2) (s104G ω) ≤ pr (1 / 2) (s104Spec ω).Core :=
      pr_mono (by norm_num) (by norm_num) fun x h => Spec.holds_core h
    rw [s104_pr_core hmb hdr hω] at h1
    split_ifs
    · exact h1
    · exact le_trans (pr_nonneg (by norm_num) (by norm_num) _) h1
  linarith

end Modal.S104
