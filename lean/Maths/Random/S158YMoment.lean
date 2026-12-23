import Maths.Random.S158YSum
import Maths.Random.S213Lam

/-!
# S158, stage 2 (Lemma 157), part 3: the second moment at a fixed `n`

Lemma 157 of the book at a fixed `n`, for one core `(S, C, R)` with `O = s158O S C R`:

* `s158y_unique`: `T` determines the completion on `H_τ` (`B = {v ∉ C : v ↛ T}`,
  `V = {w ∈ O \ B : B ↛ w}`), so for a fixed `T'` the events `H_{(T',B',V')}` exclude each
  other (the book's "T determines the completion").
* `s158y_pr_HK`: `Pr(H_τ ∧ K_τ) = Pr(H_τ) Pr(K_τ)` (`H_τ` uses only arrows that start outside
  `C`, `K_τ` only arrows that start in `C`), and `s158y_pr_K`: `Pr(K_τ) ≥ 1 - |C|(2^{-a} + 2^{-m})`
  (the book: stage 2 of Theorem 158 treats `K` there).
* `s158y_close`: the close pairs (`|T \ T'| < D`) contribute at most `(D |R|^D)² Pr(H_τ)`.
* `s158y_far`: the far pairs contribute at most `π₀² e₂^{-2(y+a+m)} |Comp| Φ`.
* `s158y_fixed`: Paley–Zygmund for `Y_K = Σ_τ 1[H_τ ∧ K_τ]`:
  `Pr(Q) ≥ (1 - κ)² / (Mc/E_low + e₂^{-2(y+a+m)} Φ / (1 - η)²)` for any `0 < E_low ≤
  |Comp| π₀ (1 - η)`.
-/

namespace Modal.Random

open Finset Modal.S045 Modal.GenSM

variable {n : ℕ}

section Det

variable {C O T B V : Finset (Fin n)} {x : Fin n × Fin n → Bool}

/-- What `H_τ` says, explicitly. -/
lemma s158y_holds_facts (h : (s158σ C O T B V).Holds x) :
    (∀ b ∈ B, ∀ t ∈ T, x (b, t) = false) ∧ (∀ b ∈ B, ∀ w ∈ V, x (b, w) = false) ∧
    (∀ v, v ∉ C → v ∉ B → ∃ t ∈ T, x (v, t) = true) ∧
    (∀ v ∈ O, v ∉ B → v ∉ V → ∃ b ∈ B, x (b, v) = true) := by
  obtain ⟨⟨-, hneg⟩, hE⟩ := h
  refine ⟨fun b hb t ht => hneg (b, t) (mem_union_left _ (mem_product.2 ⟨hb, ht⟩)),
    fun b hb w hw => hneg (b, w) (mem_union_right _ (mem_product.2 ⟨hb, hw⟩)), ?_, ?_⟩
  · intro v hvC hvB
    obtain ⟨i, hi, hx⟩ := hE v (0 : Fin 4) (mem_filter.2 ⟨mem_univ _,
      show v ∉ (s158req C O T B V 0).O by rw [s158y_req0]; simp [hvC, hvB]⟩)
    change i ∈ (if true then {v} ×ˢ T else T ×ˢ {v}) at hi
    simp only [↓reduceIte, mem_product, mem_singleton] at hi
    exact ⟨i.2, hi.2, by rw [← hi.1]; exact hx⟩
  · intro v hvO hvB hvV
    obtain ⟨i, hi, hx⟩ := hE v (2 : Fin 4) (mem_filter.2 ⟨mem_univ _,
      show v ∉ (s158req C O T B V 2).O by rw [s158y_req2]; simp [hvO, hvB, hvV]⟩)
    change i ∈ (if false then {v} ×ˢ B else B ×ˢ {v}) at hi
    simp only [Bool.false_eq_true, ↓reduceIte, mem_product, mem_singleton] at hi
    exact ⟨i.1, hi.1, by rw [← hi.2]; exact hx⟩

/-- **`T` determines the completion.** -/
theorem s158y_unique (hCO : Disjoint C O) {B₁ V₁ B₂ V₂ : Finset (Fin n)} (hB₁ : B₁ ⊆ O)
    (hV₁ : V₁ ⊆ O) (hBV₁ : Disjoint B₁ V₁) (hB₂ : B₂ ⊆ O) (hV₂ : V₂ ⊆ O)
    (hBV₂ : Disjoint B₂ V₂) (h₁ : (s158σ C O T B₁ V₁).Holds x)
    (h₂ : (s158σ C O T B₂ V₂).Holds x) : B₁ = B₂ ∧ V₁ = V₂ := by
  obtain ⟨n1, m1, r1, s1⟩ := s158y_holds_facts h₁
  obtain ⟨n2, m2, r2, s2⟩ := s158y_holds_facts h₂
  have hB : ∀ {B V : Finset (Fin n)}, B ⊆ O → (s158σ C O T B V).Holds x →
      ∀ v, v ∈ B ↔ v ∉ C ∧ ∀ t ∈ T, x (v, t) = false := by
    intro B V hBO h v
    obtain ⟨nn, -, rr, -⟩ := s158y_holds_facts h
    constructor
    · intro hv
      exact ⟨fun hc => Finset.disjoint_left.1 hCO hc (hBO hv), fun t ht => nn v hv t ht⟩
    · rintro ⟨hvC, hall⟩
      by_contra hvB
      obtain ⟨t, ht, hx⟩ := rr v hvC hvB
      rw [hall t ht] at hx; exact Bool.false_ne_true hx
  have eB : B₁ = B₂ := by
    ext v; rw [hB hB₁ h₁ v, hB hB₂ h₂ v]
  subst eB
  refine ⟨rfl, ?_⟩
  have hV : ∀ {V : Finset (Fin n)}, V ⊆ O → Disjoint B₁ V → (s158σ C O T B₁ V).Holds x →
      ∀ v, v ∈ V ↔ v ∈ O ∧ v ∉ B₁ ∧ ∀ b ∈ B₁, x (b, v) = false := by
    intro V hVO hBV h v
    obtain ⟨-, mm, -, ss⟩ := s158y_holds_facts h
    constructor
    · intro hv
      exact ⟨hVO hv, fun hb => Finset.disjoint_left.1 hBV hb hv, fun b hb => mm b hb v hv⟩
    · rintro ⟨hvO, hvB, hall⟩
      by_contra hvV
      obtain ⟨b, hb, hx⟩ := ss v hvO hvB hvV
      rw [hall b hb] at hx; exact Bool.false_ne_true hx
  ext v; rw [hV hV₁ hBV₁ h₁ v, hV hV₂ hBV₂ h₂ v]

/-- Every arrow that `H_τ` looks at starts outside `C`. -/
lemma s158y_dep_H (hB : B ⊆ O) (hCO : Disjoint C O) :
    DependsOn (s158σ C O T B V).Holds {i | i.1 ∉ C} := by
  have hBC : ∀ b ∈ B, b ∉ C := fun b hb hc => Finset.disjoint_left.1 hCO hc (hB hb)
  have hH : ∀ (r : Fin 4) (v : Fin n), v ∉ (s158req C O T B V r).O →
      ∀ i ∈ (s158req C O T B V r).H v, i.1 ∉ C := by
    have c0 : ∀ v, v ∉ (s158req C O T B V 0).O → ∀ i ∈ (s158req C O T B V 0).H v, i.1 ∉ C := by
      intro v hr i hi
      rw [s158y_req0] at hr hi
      simp only [Req.H, ↓reduceIte, mem_product, mem_singleton, mem_union, not_or] at hr hi
      rw [hi.1]; exact hr.1
    have c1 : ∀ v, v ∉ (s158req C O T B V 1).O → ∀ i ∈ (s158req C O T B V 1).H v, i.1 ∉ C := by
      intro v hr i hi
      rw [s158y_req1] at hr hi
      simp only [Req.H, ↓reduceIte, mem_product, mem_singleton] at hr hi
      rw [hi.1]; exact hr
    have c2 : ∀ v, v ∉ (s158req C O T B V 2).O → ∀ i ∈ (s158req C O T B V 2).H v, i.1 ∉ C := by
      intro v _ i hi
      rw [s158y_req2] at hi
      simp only [Req.H, Bool.false_eq_true, ↓reduceIte, mem_product, mem_singleton] at hi
      exact hBC _ hi.1
    have c3 : ∀ v, v ∉ (s158req C O T B V 3).O → ∀ i ∈ (s158req C O T B V 3).H v, i.1 ∉ C := by
      intro v hr i hi
      rw [s158y_req3] at hr hi
      simp only [Req.H, ↓reduceIte, mem_product, mem_singleton, mem_union, not_or] at hr hi
      rw [hi.1]; exact hr.2
    intro r
    fin_cases r
    exacts [c0, c1, c2, c3]
  have key : ∀ x y : Fin n × Fin n → Bool, (∀ i ∈ {i : Fin n × Fin n | i.1 ∉ C}, x i = y i) →
      (s158σ C O T B V).Holds x → (s158σ C O T B V).Holds y := by
    intro x y hxy ⟨⟨hpos, hneg⟩, hE⟩
    refine ⟨⟨fun i hi => by simp [s158σ] at hi, fun i hi => ?_⟩, fun v r hr => ?_⟩
    · have : i.1 ∉ C := by
        change i ∈ B ×ˢ T ∪ B ×ˢ V at hi
        simp only [mem_union, mem_product] at hi
        rcases hi with h | h <;> exact hBC _ h.1
      rw [← hxy i this]; exact hneg i hi
    · obtain ⟨i, hi, hx⟩ := hE v r hr
      have hr' : v ∉ (s158req C O T B V r).O := (mem_filter.1 hr).2
      exact ⟨i, hi, by rw [← hxy i (hH r v hr' i hi)]; exact hx⟩
  exact fun x y hxy => ⟨key x y hxy, key y x fun i hi => (hxy i hi).symm⟩

lemma s158y_dep_K : DependsOn (s158K C B V) {i | i.1 ∈ C} := by
  have key : ∀ x y : Fin n × Fin n → Bool, (∀ i ∈ {i : Fin n × Fin n | i.1 ∈ C}, x i = y i) →
      s158K C B V x → s158K C B V y := by
    intro x y hxy h u hu
    obtain ⟨⟨b, hb, h1⟩, ⟨w, hw, h2⟩⟩ := h u hu
    exact ⟨⟨b, hb, by rw [← hxy (u, b) hu]; exact h1⟩, ⟨w, hw, by rw [← hxy (u, w) hu]; exact h2⟩⟩
  exact fun x y hxy => ⟨key x y hxy, key y x fun i hi => (hxy i hi).symm⟩

theorem s158y_pr_HK (hB : B ⊆ O) (hCO : Disjoint C O) :
    pr (1 / 2) (fun x => (s158σ C O T B V).Holds x ∧ s158K C B V x) =
      pr (1 / 2) (s158σ C O T B V).Holds * pr (1 / 2) (s158K C B V) := by
  refine pr_and (s158y_dep_H hB hCO) s158y_dep_K ?_
  rw [Set.disjoint_left]
  intro i h1 h2; exact h1 h2

theorem s158y_pr_K {a m : ℕ} (hBc : B.card = a) (hVc : V.card = m) :
    1 - C.card * ((1 / 2 : ℝ) ^ a + (1 / 2 : ℝ) ^ m) ≤ pr (1 / 2) (s158K C B V) := by
  have h := pr_add_not (p := (1 / 2 : ℝ)) (s158K C B V)
  have h2 : pr (1 / 2 : ℝ) (fun x => ¬ s158K C B V x) ≤
      C.card * ((1 / 2 : ℝ) ^ a + (1 / 2 : ℝ) ^ m) := by
    calc pr (1 / 2 : ℝ) (fun x => ¬ s158K C B V x)
        ≤ pr (1 / 2 : ℝ) (fun x => ∃ u ∈ C, (∀ i ∈ {u} ×ˢ B, x i = false) ∨
            (∀ i ∈ {u} ×ˢ V, x i = false)) := by
          refine pr_mono (by norm_num) (by norm_num) fun x hx => ?_
          simp only [s158K, s055Sees, not_forall, not_and_or, not_exists] at hx
          obtain ⟨u, hu, h⟩ := hx
          refine ⟨u, hu, ?_⟩
          rcases h with h | h
          · left; rintro ⟨i, j⟩ hi
            simp only [mem_product, mem_singleton] at hi
            rw [hi.1]
            rcases h j with h' | h'
            · exact absurd hi.2 h'
            · simpa using h'
          · right; rintro ⟨i, j⟩ hi
            simp only [mem_product, mem_singleton] at hi
            rw [hi.1]
            rcases h j with h' | h'
            · exact absurd hi.2 h'
            · simpa using h'
      _ ≤ ∑ u ∈ C, pr (1 / 2 : ℝ) (fun x => (∀ i ∈ {u} ×ˢ B, x i = false) ∨
            (∀ i ∈ {u} ×ˢ V, x i = false)) := pr_exists_le (by norm_num) (by norm_num) _ _
      _ ≤ ∑ _u ∈ C, ((1 / 2 : ℝ) ^ a + (1 / 2 : ℝ) ^ m) := by
          refine sum_le_sum fun u _ => (pr_or_le (by norm_num) (by norm_num) _ _).trans ?_
          rw [pr_allFalse, pr_allFalse, card_product, card_product, card_singleton, hBc, hVc]
          norm_num
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  linarith

end Det

/-! ## Close pairs -/

lemma s158y_card_small (R : Finset (Fin n)) (D : ℕ) (hR : 1 ≤ R.card) :
    (R.powerset.filter fun A => A.card < D).card ≤ D * R.card ^ D := by
  have hsub : R.powerset.filter (fun A => A.card < D) ⊆
      (range D).biUnion fun d => R.powersetCard d := by
    intro A hA
    simp only [mem_filter, mem_powerset] at hA
    simp only [mem_biUnion, mem_range, mem_powersetCard]
    exact ⟨A.card, hA.2, hA.1, rfl⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc ∑ d ∈ range D, (R.powersetCard d).card ≤ ∑ _d ∈ range D, R.card ^ D := by
        refine sum_le_sum fun d hd => ?_
        rw [card_powersetCard]
        exact (Nat.choose_le_pow _ _).trans
          (Nat.pow_le_pow_right hR (le_of_lt (mem_range.1 hd)))
    _ = D * R.card ^ D := by rw [sum_const, card_range, smul_eq_mul]

lemma s158y_card_close {R T : Finset (Fin n)} {y D : ℕ} (hT : T.card = y) (hTR : T ⊆ R)
    (hR : 1 ≤ R.card) :
    ((R.powersetCard y).filter fun T' => (T \ T').card < D).card ≤ (D * R.card ^ D) ^ 2 := by
  set P := R.powerset.filter fun A => A.card < D
  have hmap : ∀ T' ∈ (R.powersetCard y).filter (fun T' => (T \ T').card < D),
      (T \ T', T' \ T) ∈ (T.powerset.filter fun A => A.card < D) ×ˢ P := by
    intro T' h
    simp only [mem_filter, mem_powersetCard] at h
    have e : (T' \ T).card = (T \ T').card := by
      have h1 := card_sdiff_add_card_inter T' T
      have h2 := card_sdiff_add_card_inter T T'
      rw [inter_comm] at h2
      have := h.1.2
      omega
    simp only [P, mem_product, mem_filter, mem_powerset]
    exact ⟨⟨sdiff_subset, h.2⟩, (sdiff_subset).trans h.1.1, e ▸ h.2⟩
  have hinj : Set.InjOn (fun T' => (T \ T', T' \ T))
      ((R.powersetCard y).filter fun T' => (T \ T').card < D) := by
    intro T₁ _ T₂ _ he
    simp only [Prod.mk.injEq] at he
    have r : ∀ T' : Finset (Fin n), T' = (T \ (T \ T')) ∪ (T' \ T) := fun T' => by
      ext v; simp only [mem_union, mem_sdiff]; tauto
    rw [r T₁, r T₂, he.1, he.2]
  have h1 := card_le_card_of_injOn _ hmap hinj
  rw [card_product] at h1
  have hP := s158y_card_small R D hR
  have hTR : (T.powerset.filter fun A => A.card < D).card ≤ D * R.card ^ D := by
    refine le_trans (card_le_card ?_) hP
    intro A hA
    simp only [mem_filter, mem_powerset] at hA ⊢
    exact ⟨hA.1.trans hTR, hA.2⟩
  calc _ ≤ _ := h1
    _ ≤ (D * R.card ^ D) * (D * R.card ^ D) := Nat.mul_le_mul hTR hP
    _ = _ := (sq _).symm

/-- `H_τ` for a triple. -/
abbrev s158yH (C O : Finset (Fin n)) (τ : Finset (Fin n) × Finset (Fin n) × Finset (Fin n)) :
    (Fin n × Fin n → Bool) → Prop :=
  (s158σ C O τ.1 τ.2.1 τ.2.2).Holds

/-- **The close pairs.** -/
theorem s158y_close {C O R : Finset (Fin n)} {y a m : ℕ} (hCO : Disjoint C O) (hR : 1 ≤ R.card)
    {τ : Finset (Fin n) × Finset (Fin n) × Finset (Fin n)} (hτ : τ ∈ s158Comp R O y a m)
    (D : ℕ) :
    ∑ τ' ∈ (s158Comp R O y a m).filter (fun τ' => (τ.1 \ τ'.1).card < D),
        pr (1 / 2) (fun x => s158yH C O τ x ∧ s158yH C O τ' x) ≤
      ((D * R.card ^ D) ^ 2 : ℕ) * pr (1 / 2) (s158yH C O τ) := by
  classical
  set Comp := s158Comp R O y a m
  set N := (R.powersetCard y).filter fun T' => (τ.1 \ T').card < D
  have hmem : ∀ ω ∈ Comp, ω.1 ∈ R.powersetCard y ∧ ω.2.1 ⊆ O ∧ ω.2.2 ⊆ O ∧
      Disjoint ω.2.1 ω.2.2 := by
    intro ω hω
    simp only [Comp, s158Comp, mem_filter, mem_product, mem_powersetCard] at hω
    exact ⟨mem_powersetCard.2 hω.1.1, hω.1.2.1.1, hω.1.2.2.1, hω.2⟩
  have h := gsm_close_le (p := 1 / 2) (by norm_num) (by norm_num) Comp (fun _ => (1 : ℝ))
    (s158yH C O) Prod.fst N (fun _ => ((1 : ℕ) : ℝ)) (fun _ _ => True) (s158yH C O τ)
    (Comp.filter fun τ' => (τ.1 \ τ'.1).card < D) (filter_subset _ _)
    (fun ω' hω' => by
      have h1 := mem_filter.1 hω'
      exact mem_filter.2 ⟨(hmem ω' h1.1).1, h1.2⟩)
    (fun _ _ => zero_le_one)
    (fun κ _ x => gsm_mult_of_unique Comp (s158yH C O) Prod.fst κ (fun _ => True)
      (fun _ _ _ _ _ => trivial) (fun ω hω ω' hω' x h1 h2 g1 g2 => by
        obtain ⟨-, hB1, hV1, hBV1⟩ := hmem ω hω
        obtain ⟨-, hB2, hV2, hBV2⟩ := hmem ω' hω'
        have e1 : ω = (κ, ω.2.1, ω.2.2) := by rw [← h1]
        have e2 : ω' = (κ, ω'.2.1, ω'.2.2) := by rw [← h2]
        rw [e1] at g1; rw [e2] at g2
        obtain ⟨b, v⟩ := s158y_unique hCO hB1 hV1 hBV1 hB2 hV2 hBV2 g1 g2
        rw [e1, e2, b, v]) x)
  simp only [one_mul, and_true, Nat.cast_one] at h
  refine h.trans ?_
  rw [sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (pr_nonneg (by norm_num) (by norm_num) _)
  have hT := mem_powersetCard.1 (hmem τ hτ).1
  exact_mod_cast s158y_card_close (D := D) hT.2 hT.1 hR

/-! ## Far pairs -/

/-- `Φ`: the far pairs relative to `|Comp| π₀² e₂^{-2(y+a+m)}`. -/
noncomputable def s158yΦ (n nO y a m D b0 : ℕ) (K lam : ℝ) : ℝ :=
  s158yA1 n y a m D b0 K *
      ((nO + a * (2 : ℝ) ^ (y - D) + m * s158yβ n a m K) / ((nO - a : ℕ) : ℝ)) ^ a *
      ((nO + a * s158yβ n a m K + m * ((2 : ℝ) ^ b0 * s158yβ n a m K)) /
        ((nO - a - m : ℕ) : ℝ)) ^ m +
    s158yA2 n y a m D K * (lam ^ (b0 + 1))⁻¹ *
      ((nO + a * (lam * (2 : ℝ) ^ (y - D)) + m * 1) / ((nO - a : ℕ) : ℝ)) ^ a *
      ((nO + a * 1 + m * (2 : ℝ) ^ a) / ((nO - a - m : ℕ) : ℝ)) ^ m

/-- From the sum over the completions to `|Comp| X^a Y^m`. -/
lemma s158y_ratio {R O : Finset (Fin n)} {y a m : ℕ} (ham : a + m < O.card) {A P Q : ℝ}
    (hA : 0 ≤ A) (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    A * R.card.choose y * (P ^ a / a.factorial * (Q ^ m / m.factorial)) ≤
      (s158Comp R O y a m).card * (A * (P / ((O.card - a : ℕ) : ℝ)) ^ a *
        (Q / ((O.card - a - m : ℕ) : ℝ)) ^ m) := by
  rw [s158y_card_comp]
  have h1 := Modal.S213.choose_ge O.card a (by omega)
  have h2 := Modal.S213.choose_ge (O.card - a) m (by omega)
  set N₁ : ℝ := ((O.card - a : ℕ) : ℝ)
  set N₂ : ℝ := ((O.card - a - m : ℕ) : ℝ)
  have hN1 : 0 < N₁ := Nat.cast_pos.2 (by omega)
  have hN2 : 0 < N₂ := Nat.cast_pos.2 (by omega)
  have e : A * R.card.choose y * (P ^ a / a.factorial * (Q ^ m / m.factorial)) =
      R.card.choose y * ((N₁ ^ a / a.factorial) * (N₂ ^ m / m.factorial)) *
        (A * (P / N₁) ^ a * (Q / N₂) ^ m) := by
    rw [div_pow, div_pow]
    field_simp
  rw [e]
  push_cast
  gcongr

theorem s158y_far {C O R : Finset (Fin n)} {y a m D b0 : ℕ} {lam : ℝ} (hCO : Disjoint C O)
    (hRO : Disjoint R O) (hRC : Disjoint R C) (hy : 3 ≤ y) (hya : y ≤ a) (ham : a ≤ m)
    (hlam : 1 ≤ lam) (hamO : a + m < O.card)
    {τ : Finset (Fin n) × Finset (Fin n) × Finset (Fin n)} (hτ : τ ∈ s158Comp R O y a m) :
    ∑ τ' ∈ (s158Comp R O y a m).filter (fun τ' => ¬ (τ.1 \ τ'.1).card < D),
        pr (1 / 2) (fun x => s158yH C O τ x ∧ s158yH C O τ' x) ≤
      s158yπ C O y a m ^ 2 / s158yE2 y a m ^ (2 * (y + a + m)) *
        ((s158Comp R O y a m).card *
          s158yΦ n O.card y a m D b0 (s158yE2 y a m ^ 2)⁻¹ lam) := by
  classical
  have hok := s158y_ok_of_mem hRO hRC hτ
  obtain ⟨hTO, hTC, hB, hV, hBV, hT, hBc, hVc⟩ := hok
  set K := (s158yE2 y a m ^ 2)⁻¹
  have hK : 0 ≤ K := by positivity
  set c0 := s158yπ C O y a m ^ 2 / s158yE2 y a m ^ (2 * (y + a + m))
  have hc0 : 0 ≤ c0 := by
    have := (s158y_E_pos (by omega : 1 ≤ y) (by omega : 1 ≤ a) (by omega : 1 ≤ m)).1
    positivity
  set α : ℝ := (2 : ℝ) ^ (y - D)
  set β := s158yβ n a m K
  have hβ : 0 ≤ β := (Real.exp_pos _).le
  set A1 := s158yA1 n y a m D b0 K
  set A2 := s158yA2 n y a m D K * (lam ^ (b0 + 1))⁻¹
  have hA1 : 0 ≤ A1 := (Real.exp_pos _).le
  have hA2 : 0 ≤ A2 := mul_nonneg (Real.exp_pos _).le (by positivity)
  set B := τ.2.1
  set V := τ.2.2
  set T := τ.1
  -- each far pair
  have hterm : ∀ τ' ∈ (s158Comp R O y a m).filter (fun τ' => ¬ (T \ τ'.1).card < D),
      pr (1 / 2) (fun x => s158yH C O τ x ∧ s158yH C O τ' x) ≤
        c0 * (A1 * (α ^ (B ∩ τ'.2.1).card * β ^ (V ∩ τ'.2.1).card *
          (β ^ (B ∩ τ'.2.2).card * ((2 : ℝ) ^ b0 * β) ^ (V ∩ τ'.2.2).card)) +
          A2 * ((lam * α) ^ (B ∩ τ'.2.1).card * (1 : ℝ) ^ (V ∩ τ'.2.1).card *
          ((1 : ℝ) ^ (B ∩ τ'.2.2).card * ((2 : ℝ) ^ a) ^ (V ∩ τ'.2.2).card))) := by
    intro τ' hτ'
    obtain ⟨hτ'C, hfar⟩ := mem_filter.1 hτ'
    have hok' := s158y_ok_of_mem (C := C) hRO hRC hτ'C
    obtain ⟨hT'O, hT'C, hB', hV', hB'V', hT', hBc', hVc'⟩ := hok'
    have hp := s158y_pair_le hCO (s158y_ok_of_mem hRO hRC hτ) (s158y_ok_of_mem hRO hRC hτ'C) hy
      hya (hya.trans ham)
    have hjD : (T ∩ τ'.1).card + D ≤ y := by
      have := card_sdiff_add_card_inter T τ'.1
      push Not at hfar
      omega
    have hba : (B ∩ τ'.2.1).card ≤ a := (card_le_card inter_subset_left).trans hBc.le
    have hu : (B ∩ τ'.2.2).card ≤ m := (card_le_card inter_subset_right).trans hVc'.le
    have hz : (V ∩ τ'.2.1).card ≤ m := (card_le_card inter_subset_left).trans hVc.le
    have hw : (V ∩ τ'.2.2).card ≤ m := (card_le_card inter_subset_left).trans hVc.le
    have ht := s158y_term_le (n := n) (D := D) (b0 := b0) hK hlam (by omega) ham hjD hba hu hz hw
    set Δ := s158yΔ y a m (T ∩ τ'.1).card (B ∩ τ'.2.1).card (B ∩ τ'.2.2).card
      (V ∩ τ'.2.1).card (V ∩ τ'.2.2).card
    have eK : (n : ℝ) * Δ / s158yE2 y a m ^ 2 = n * Δ * K := by rw [div_eq_mul_inv]
    rw [eK] at hp
    refine hp.trans ?_
    have e : s158yπ C O y a m ^ 2 * 2 ^ ((B ∩ τ'.2.1).card * ((T ∩ τ'.1).card +
        (V ∩ τ'.2.2).card)) * Real.exp (n * Δ * K) / s158yE2 y a m ^ (2 * (y + a + m)) =
        c0 * ((2 : ℝ) ^ ((B ∩ τ'.2.1).card * ((T ∩ τ'.1).card + (V ∩ τ'.2.2).card)) *
          Real.exp (n * Δ * K)) := by
      simp only [c0]; ring
    rw [e]
    refine mul_le_mul_of_nonneg_left (ht.trans (le_of_eq ?_)) hc0
    simp only [one_pow, mul_one, one_mul, A1, A2, α, β]
    ring
  refine (sum_le_sum hterm).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun τ' _ _ => by positivity).trans ?_
  rw [← mul_sum, sum_add_distrib]
  have s1 := s158y_sum_cfg (R := R) (y := y) (α := α) hB hV hBV hBc hVc hA1 (by positivity) hβ hβ
    (by positivity : (0 : ℝ) ≤ 2 ^ b0 * β)
  have s2 := s158y_sum_cfg (R := R) (y := y) hB hV hBV hBc hVc hA2
    (by positivity : (0 : ℝ) ≤ lam * α) zero_le_one zero_le_one
    (by positivity : (0 : ℝ) ≤ 2 ^ a)
  have r1 := s158y_ratio (R := R) (y := y) hamO hA1
    (by positivity : (0 : ℝ) ≤ O.card + a * α + m * β)
    (by positivity : (0 : ℝ) ≤ O.card + a * β + m * (2 ^ b0 * β))
  have r2 := s158y_ratio (R := R) (y := y) hamO hA2
    (by positivity : (0 : ℝ) ≤ O.card + a * (lam * α) + m * 1)
    (by positivity : (0 : ℝ) ≤ O.card + a * 1 + m * 2 ^ a)
  refine mul_le_mul_of_nonneg_left ?_ hc0
  unfold s158yΦ
  simp only [A1, A2, α, β] at s1 s2 r1 r2 ⊢
  linarith

/-! ## Paley–Zygmund -/

set_option maxHeartbeats 800000 in
-- many nonlinear real-arithmetic steps (nlinarith, positivity) in one proof
/-- **Stage 2 at a fixed `n`.** -/
theorem s158y_fixed {S C R : Finset (Fin n)} {y a m D b0 : ℕ} {lam Elow : ℝ}
    (hCR : Disjoint C R) (hy : 3 ≤ y) (hya : y ≤ a)
    (ham : a ≤ m) (hlam : 1 ≤ lam) (hamO : a + m < (s158O S C R).card) (hR : 1 ≤ R.card)
    (hD : 1 ≤ D) (hη : 4 * (y + a + m) * (1 / 2 : ℝ) ^ y < 1)
    (hκ : C.card * ((1 / 2 : ℝ) ^ a + (1 / 2 : ℝ) ^ m) ≤ 1) (hE0 : 0 < Elow)
    (hE : Elow ≤ (s158Comp R (s158O S C R) y a m).card * s158yπ C (s158O S C R) y a m *
      (1 - 4 * (y + a + m) * (1 / 2 : ℝ) ^ y)) :
    (1 - C.card * ((1 / 2 : ℝ) ^ a + (1 / 2 : ℝ) ^ m)) ^ 2 /
        (((D * R.card ^ D) ^ 2 : ℕ) / Elow +
          s158yΦ n (s158O S C R).card y a m D b0 (s158yE2 y a m ^ 2)⁻¹ lam /
            (s158yE2 y a m ^ (2 * (y + a + m)) * (1 - 4 * (y + a + m) * (1 / 2 : ℝ) ^ y) ^ 2)) ≤
      pr (1 / 2) (s158Q S C R y a m) := by
  classical
  set O := s158O S C R
  have hCO : Disjoint C O := by
    rw [Finset.disjoint_left]; intro v hv hO
    simp only [O, s158O, mem_sdiff, mem_union, not_or] at hO; exact hO.2.1.2 hv
  have hRO : Disjoint R O := by
    rw [Finset.disjoint_left]; intro v hv hO
    simp only [O, s158O, mem_sdiff, mem_union, not_or] at hO; exact hO.2.2 hv
  have hRC : Disjoint R C := disjoint_comm.1 hCR
  set Comp := s158Comp R O y a m
  set η : ℝ := 4 * (y + a + m) * (1 / 2 : ℝ) ^ y
  set κ : ℝ := C.card * ((1 / 2 : ℝ) ^ a + (1 / 2 : ℝ) ^ m)
  set π := s158yπ C O y a m
  set E2 := s158yE2 y a m
  set Φ := s158yΦ n O.card y a m D b0 (E2 ^ 2)⁻¹ lam
  set M : ℝ := (((D * R.card ^ D) ^ 2 : ℕ) : ℝ)
  have hE2 := s158y_E_pos (by omega : 1 ≤ y) (by omega : 1 ≤ a) (by omega : 1 ≤ m)
  have hη0 : 0 < 1 - η := by linarith
  have hM : 1 ≤ M := by
    have : 1 ≤ (D * R.card ^ D) ^ 2 :=
      Nat.one_le_pow _ _ (Nat.mul_pos hD (Nat.pow_pos hR))
    exact Nat.one_le_cast.2 this
  set Y := gsm_W Comp (fun _ => (1 : ℝ)) (s158yH C O)
  set YK := gsm_W Comp (fun _ => (1 : ℝ)) (fun τ x => s158yH C O τ x ∧ s158K C τ.2.1 τ.2.2 x)
  set E := ∑ τ ∈ Comp, pr (1 / 2) (s158yH C O τ)
  -- the first moments
  have hEY : ex (1 / 2) Y = E := by
    rw [gsm_ex_W]; simp only [one_mul]; rfl
  have hEK : (1 - κ) * E ≤ ex (1 / 2) YK := by
    rw [gsm_ex_W, mul_sum]
    refine sum_le_sum fun τ hτ => ?_
    obtain ⟨hTO, hTC, hB, hV, hBV, hT, hBc, hVc⟩ := s158y_ok_of_mem hRO hRC hτ
    rw [one_mul, s158y_pr_HK hB hCO, mul_comm]
    refine mul_le_mul_of_nonneg_left (s158y_pr_K hBc hVc) (pr_nonneg (by norm_num) (by norm_num) _)
  have hπE : Comp.card * π * (1 - η) ≤ E := by
    rw [mul_assoc, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun τ hτ => ?_
    exact s158y_holds_ge hCO (s158y_ok_of_mem hRO hRC hτ) (by omega) hya (hya.trans ham)
  have hEpos : 0 < E := lt_of_lt_of_le hE0 (hE.trans hπE)
  -- the second moment
  have hπ0 : 0 ≤ π := by
    unfold π s158yπ
    have hG : ∀ v, 0 ≤ s158yG C O y a m v := fun v =>
      (hE2.1.le.trans (s158y_G_bounds (by omega) (by omega) (by omega) v).1)
    have : 0 < s158yE1 y a m := by linarith [hE2.1, hE2.2.1]
    have := Finset.prod_nonneg fun v (_ : v ∈ univ) => (hG v)
    have := hE2.1
    positivity
  have hΦ0 : 0 ≤ Φ := by
    unfold Φ s158yΦ s158yA1 s158yA2
    have : 0 ≤ s158yβ n a m (E2 ^ 2)⁻¹ := (Real.exp_pos _).le
    have : 0 < lam := by linarith
    positivity
  have hY2 : ex (1 / 2) (fun x => Y x ^ 2) ≤ M * E + (Comp.card * π) ^ 2 * Φ /
      E2 ^ (2 * (y + a + m)) := by
    rw [gsm_ex_W_sq]
    have hsplit : ∀ τ ∈ Comp, ∑ τ' ∈ Comp, (1 : ℝ) * 1 *
        pr (1 / 2) (fun x => s158yH C O τ x ∧ s158yH C O τ' x) ≤
        M * pr (1 / 2) (s158yH C O τ) + π ^ 2 / E2 ^ (2 * (y + a + m)) * (Comp.card * Φ) := by
      intro τ hτ
      simp only [one_mul]
      rw [← sum_filter_add_sum_filter_not Comp (fun τ' => (τ.1 \ τ'.1).card < D)]
      exact add_le_add (s158y_close hCO hR hτ D)
        (s158y_far hCO hRO hRC hy hya ham hlam hamO hτ)
    refine (sum_le_sum hsplit).trans (le_of_eq ?_)
    rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    ring
  have hY2' : ex (1 / 2) (fun x => Y x ^ 2) ≤ M * E + E ^ 2 * (Φ /
      (E2 ^ (2 * (y + a + m)) * (1 - η) ^ 2)) := by
    refine hY2.trans (add_le_add le_rfl ?_)
    have h1 : Comp.card * π ≤ E / (1 - η) := by rw [le_div_iff₀ hη0]; exact hπE
    have h0 : 0 ≤ Comp.card * π := by positivity
    have hE2p : 0 < E2 ^ (2 * (y + a + m)) := pow_pos hE2.1 _
    calc (Comp.card * π) ^ 2 * Φ / E2 ^ (2 * (y + a + m))
        ≤ (E / (1 - η)) ^ 2 * Φ / E2 ^ (2 * (y + a + m)) := by gcongr
      _ = E ^ 2 * (Φ / (E2 ^ (2 * (y + a + m)) * (1 - η) ^ 2)) := by
          field_simp
  -- `Y_K ≤ Y`
  have hYK : ex (1 / 2) (fun x => YK x ^ 2) ≤ ex (1 / 2) (fun x => Y x ^ 2) := by
    refine ex_mono (by norm_num) (by norm_num) fun x => ?_
    have h0 : 0 ≤ YK x := gsm_W_nonneg (fun _ _ => zero_le_one) _ x
    have h1 : YK x ≤ Y x := sum_le_sum fun τ _ => by
      simp only [one_mul, ind]
      by_cases h1 : s158yH C O τ x ∧ s158K C τ.2.1 τ.2.2 x
      · simp [h1]
      · simp only [h1, ↓reduceIte]; split_ifs <;> norm_num
    exact pow_le_pow_left₀ h0 h1 2
  have hPZ := gsm_pz (p := 1 / 2) (by norm_num) (by norm_num) YK
  have hQ : pr (1 / 2) (fun x => YK x ≠ 0) ≤ pr (1 / 2) (s158Q S C R y a m) :=
    pr_mono (by norm_num) (by norm_num) fun x hx => by
      obtain ⟨τ, hτ, h⟩ := gsm_W_ne_zero hx
      exact ⟨τ, hτ, h⟩
  have hQ0 : 0 ≤ pr (1 / 2) (fun x => YK x ≠ 0) := pr_nonneg (by norm_num) (by norm_num) _
  set Φ' := Φ / (E2 ^ (2 * (y + a + m)) * (1 - η) ^ 2)
  have hΦ'0 : 0 ≤ Φ' := div_nonneg hΦ0 (mul_nonneg (pow_nonneg hE2.1.le _) (sq_nonneg _))
  have hκ0 : 0 ≤ 1 - κ := by linarith
  -- assembly
  have key : ((1 - κ) * E) ^ 2 ≤ (M * E + E ^ 2 * Φ') * pr (1 / 2) (s158Q S C R y a m) := by
    calc ((1 - κ) * E) ^ 2 ≤ ex (1 / 2) YK ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hκ0 hEpos.le) hEK 2
      _ ≤ ex (1 / 2) (fun x => YK x ^ 2) * pr (1 / 2) (fun x => YK x ≠ 0) := hPZ
      _ ≤ (M * E + E ^ 2 * Φ') * pr (1 / 2) (s158Q S C R y a m) := by
          refine mul_le_mul (hYK.trans hY2') hQ hQ0 ?_
          positivity
  have hden : 0 < M * E + E ^ 2 * Φ' := by positivity
  have hden' : 0 < M / Elow + Φ' := by positivity
  calc (1 - κ) ^ 2 / (M / Elow + Φ') ≤ (1 - κ) ^ 2 / (M / E + Φ') := by
        gcongr
        exact hE.trans hπE
    _ = ((1 - κ) * E) ^ 2 / (M * E + E ^ 2 * Φ') := by
        field_simp
    _ ≤ pr (1 / 2) (s158Q S C R y a m) := by
        rw [div_le_iff₀ hden]
        calc _ = ((1 - κ) * E) ^ 2 := by ring
          _ ≤ _ := key
          _ = _ := by ring

end Modal.Random
