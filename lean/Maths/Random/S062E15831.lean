import Maths.Random.S062F15831

/-!
# S062, frame 15831: the event `s059E15831` has probability tending to `1`

`s059E15831 y m`: for every `y`-set `T` and every point `u`, `u` has more than `m` successors in
`Z(T)` and more than `m` outside `Z(T)`. For fixed `T` and `u`, the points `v ∉ T ∪ {u}` with
`v ∈ Z(T)` and `u → v` are independent events of probability `q^y p`; at most `m` of them occur
only if all fail on a set of `N - m` points (`s062_pr_few_le`). A union bound over `T` and `u`
gives `Pr(¬E) ≤ 2 n^{y+1} C(n,m) (1 - p min(q^y, 1 - q^y))^{n-y-1-m}` (`s062_pr_notE_le`).
-/

namespace Modal.Random

open Finset Modal.S045

variable {n : ℕ} {p : ℝ}

open Classical in
/-- **At most `m` of independent events occur**: probability at most `C(N, N-m) ρ^{N-m}`. -/
theorem s062_pr_few_le (hp : 0 ≤ p) (hp1 : p ≤ 1) (V : Finset (Fin n))
    (B : Fin n → (Fin n × Fin n → Bool) → Prop) (K : Fin n → Set (Fin n × Fin n))
    (hdep : ∀ v ∈ V, DependsOn (B v) (K v))
    (hdisj : ∀ v ∈ V, ∀ w ∈ V, v ≠ w → Disjoint (K v) (K w)) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ∀ v ∈ V, pr p (fun x => ¬ B v x) ≤ ρ) (m : ℕ) :
    pr p (fun x => (V.filter fun v => B v x).card ≤ m) ≤
      (V.card.choose (V.card - m) : ℝ) * ρ ^ (V.card - m) := by
  classical
  calc pr p (fun x => (V.filter fun v => B v x).card ≤ m)
      ≤ pr p (fun x => ∃ W ∈ powersetCard (V.card - m) V, ∀ v ∈ W, ¬ B v x) := by
        refine pr_mono hp hp1 fun x hx => ?_
        have hF : V.card - m ≤ (V.filter fun v => ¬ B v x).card := by
          have := card_filter_add_card_filter_not (s := V) (fun v => B v x)
          omega
        obtain ⟨W, hWF, hW⟩ := exists_subset_card_eq hF
        refine ⟨W, mem_powersetCard.2 ⟨hWF.trans (filter_subset _ _), hW⟩, fun v hv => ?_⟩
        exact (mem_filter.1 (hWF hv)).2
    _ ≤ ∑ W ∈ powersetCard (V.card - m) V, pr p (fun x => ∀ v ∈ W, ¬ B v x) :=
        pr_exists_le hp hp1 _ _
    _ ≤ ∑ _W ∈ powersetCard (V.card - m) V, ρ ^ (V.card - m) := by
        refine Finset.sum_le_sum fun W hW => ?_
        obtain ⟨hWV, hWc⟩ := mem_powersetCard.1 hW
        rw [pr_forall_finset W (fun v x => ¬ B v x) K (fun v hv => (hdep v (hWV hv)).not)
          (fun v hv w hw h => hdisj v (hWV hv) w (hWV hw) h), ← hWc]
        calc ∏ v ∈ W, pr p (fun x => ¬ B v x) ≤ ∏ _v ∈ W, ρ :=
              Finset.prod_le_prod₀ (fun v _ => pr_nonneg hp hp1 _) fun v hv => hρ v (hWV hv)
          _ = ρ ^ W.card := prod_const _
    _ = _ := by rw [sum_const, card_powersetCard, nsmul_eq_mul]

/-- One point. -/
lemma s062_one_succ (hp : 0 ≤ p) (hp1 : p ≤ 1) (T : Finset (Fin n)) (u : Fin n) (b : Bool)
    (v : Fin n) (hvT : v ∉ T) :
    pr p (fun x : Fin n × Fin n → Bool =>
      ¬ (((∀ w ∈ T, x (v, w) = false) ↔ b = true) ∧ x (u, v) = true)) ≤
      1 - p * (if b then (1 - p) ^ T.card else 1 - (1 - p) ^ T.card) := by
  have hNT : pr p (fun x => ∀ w ∈ T, x (v, w) = false) = (1 - p) ^ T.card := by
    have := pr_allFalse (p := p) ({v} ×ˢ T)
    rw [card_product, card_singleton, one_mul] at this
    rw [← this]
    exact pr_congr fun x => by simp
  have hdepN : DependsOn (fun x : Fin n × Fin n → Bool => (∀ w ∈ T, x (v, w) = false) ↔ b = true)
      ↑({v} ×ˢ T) := fun x x' h => by
    dsimp only
    have : (∀ w ∈ T, x (v, w) = false) ↔ (∀ w ∈ T, x' (v, w) = false) :=
      forall₂_congr fun w hw => by rw [h (v, w) (by simp [hw])]
    rw [this]
  have hdepX : DependsOn (fun x : Fin n × Fin n → Bool => x (u, v) = true)
      ↑({(u, v)} : Finset (Fin n × Fin n)) := fun x x' h => by
    dsimp only; rw [h (u, v) (by simp)]
  have hd : Disjoint (↑({v} ×ˢ T) : Set (Fin n × Fin n)) ↑({(u, v)} : Finset (Fin n × Fin n)) := by
    rw [Finset.disjoint_coe, Finset.disjoint_left]
    rintro ⟨a, b'⟩ h1 h2
    simp only [mem_product, mem_singleton, Prod.mk.injEq] at h1 h2
    exact hvT (h2.2 ▸ h1.2)
  have hand := pr_and (p := p) hdepN hdepX hd
  have hX : pr p (fun x : Fin n × Fin n → Bool => x (u, v) = true) = p := by
    have := pr_someTrue (p := p) ({(u, v)} : Finset (Fin n × Fin n))
    rw [card_singleton, pow_one] at this
    have e : pr p (fun x : Fin n × Fin n → Bool => x (u, v) = true) =
        pr p (fun x : Fin n × Fin n → Bool => ∃ i ∈ ({(u, v)} : Finset (Fin n × Fin n)),
          x i = true) := pr_congr fun x => by simp
    rw [e, this]; ring
  have hN : pr p (fun x : Fin n × Fin n → Bool => (∀ w ∈ T, x (v, w) = false) ↔ b = true) =
      if b then (1 - p) ^ T.card else 1 - (1 - p) ^ T.card := by
    cases b
    · have h := pr_add_not (p := p) (fun x : Fin n × Fin n → Bool => ∀ w ∈ T, x (v, w) = false)
      simp only [Bool.false_eq_true, iff_false, ite_false]
      linarith
    · simpa using hNT
  have hnot := pr_add_not (p := p) (fun x : Fin n × Fin n → Bool =>
    ((∀ w ∈ T, x (v, w) = false) ↔ b = true) ∧ x (u, v) = true)
  rw [hand, hX, hN] at hnot
  have : pr p (fun x : Fin n × Fin n → Bool =>
      ¬ (((∀ w ∈ T, x (v, w) = false) ↔ b = true) ∧ x (u, v) = true)) =
      1 - p * (if b then (1 - p) ^ T.card else 1 - (1 - p) ^ T.card) := by linarith
  exact this.le


/-- The successors of `u` in `Z(T)` (resp. outside) among the points outside `T ∪ {u}`. -/
lemma s062_pr_succ_le (hp : 0 ≤ p) (hp1 : p ≤ 1) (T : Finset (Fin n)) (u : Fin n) (b : Bool)
    (m : ℕ) :
    pr p (fun x => ((univ \ (T ∪ {u})).filter fun v =>
        ((∀ w ∈ T, x (v, w) = false) ↔ b = true) ∧ x (u, v) = true).card ≤ m) ≤
      ((univ \ (T ∪ {u})).card.choose ((univ \ (T ∪ {u})).card - m) : ℝ) *
        (1 - p * (if b then (1 - p) ^ T.card else 1 - (1 - p) ^ T.card)) ^
          ((univ \ (T ∪ {u})).card - m) := by
  classical
  set V := univ \ (T ∪ {u})
  have hV : ∀ v ∈ V, v ∉ T ∧ v ≠ u := fun v hv => by
    simp only [V, mem_sdiff, mem_univ, true_and, mem_union, mem_singleton, not_or] at hv
    exact hv
  set K : Fin n → Set (Fin n × Fin n) := fun v => ↑({v} ×ˢ T ∪ {(u, v)})
  have hdep : ∀ v ∈ V, DependsOn (fun x => ((∀ w ∈ T, x (v, w) = false) ↔ b = true) ∧
      x (u, v) = true) (K v) := by
    intro v _ x x' h
    dsimp only
    have h1 : (∀ w ∈ T, x (v, w) = false) ↔ (∀ w ∈ T, x' (v, w) = false) :=
      forall₂_congr fun w hw => by rw [h (v, w) (by simp [K, hw])]
    rw [h1, h (u, v) (by simp [K])]
  have hdisj : ∀ v ∈ V, ∀ w ∈ V, v ≠ w → Disjoint (K v) (K w) := by
    intro v hv w hw hvw
    rw [Finset.disjoint_coe, Finset.disjoint_left]
    rintro ⟨a, b'⟩ h1 h2
    simp only [mem_union, mem_product, mem_singleton, Prod.mk.injEq] at h1 h2
    rcases h1 with ⟨e1, h1⟩ | ⟨e1, e1'⟩ <;> rcases h2 with ⟨e2, h2⟩ | ⟨e2, e2'⟩
    · exact hvw (e1.symm.trans e2)
    · exact (hV w hw).1 (e2' ▸ h1)
    · exact (hV v hv).1 (e1' ▸ h2)
    · exact hvw (e1'.symm.trans e2')
  have hρ0 : 0 ≤ 1 - p * (if b then (1 - p) ^ T.card else 1 - (1 - p) ^ T.card) := by
    have : 0 ≤ (1 - p) ^ T.card := pow_nonneg (by linarith) _
    have : (1 - p) ^ T.card ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> nlinarith
  have hρ : ∀ v ∈ V, pr p (fun x : Fin n × Fin n → Bool =>
      ¬ (((∀ w ∈ T, x (v, w) = false) ↔ b = true) ∧ x (u, v) = true)) ≤
      1 - p * (if b then (1 - p) ^ T.card else 1 - (1 - p) ^ T.card) := by
    intro v hv
    exact s062_one_succ hp hp1 T u b v (hV v hv).1
  convert s062_pr_few_le hp hp1 V _ K hdep hdisj hρ0 hρ m using 7

/-- One `T`, one `u`, one side. -/
lemma s062_one_T {y m : ℕ} (hy : 1 ≤ y) (hm : m + y + 1 ≤ n) {T : Finset (Fin n)}
    (hT : T ∈ powersetCard y (univ : Finset (Fin n))) (u : Fin n) (b : Bool) :
    pr (1 / 2) (fun x => ((univ \ (T ∪ {u})).filter fun v =>
      ((∀ w ∈ T, x (v, w) = false) ↔ b = true) ∧ x (u, v) = true).card ≤ m) ≤
      (n : ℝ) ^ m * (1 - (1 / 2 : ℝ) ^ (y + 1)) ^ (n - y - 1 - m) := by
  classical
  set ρ := 1 - (1 / 2 : ℝ) ^ (y + 1) with hρ
  have hρ0 : 0 ≤ ρ := by
    have : (1 / 2 : ℝ) ^ (y + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hρ1 : ρ ≤ 1 := by
    have : 0 ≤ (1 / 2 : ℝ) ^ (y + 1) := by positivity
    linarith
  have hTc := (mem_powersetCard.1 hT).2
  refine (s062_pr_succ_le (by norm_num) (by norm_num) T u b m).trans ?_
  set N := (univ \ (T ∪ {u})).card with hN
  have hNn : N ≤ n := by
    calc N ≤ (univ : Finset (Fin n)).card := card_le_card (sdiff_subset)
      _ = n := by simp
  have hNy : n - y - 1 ≤ N := by
    have : (T ∪ {u}).card ≤ y + 1 := by
      have := card_union_le T {u}; rw [card_singleton, hTc] at this; exact this
    rw [hN, card_sdiff, inter_univ, card_univ, Fintype.card_fin]; omega
  have hmN : m ≤ N := by omega
  have hb : 1 - 1 / 2 * (if b then (1 - 1 / 2 : ℝ) ^ T.card else 1 - (1 - 1 / 2) ^ T.card) ≤ ρ := by
    rw [hρ, hTc, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
    have h2 : (1 / 2 : ℝ) ^ y ≤ 1 / 2 := by
      calc (1 / 2 : ℝ) ^ y ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hy
        _ = 1 / 2 := by norm_num
    rw [pow_succ]
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> nlinarith
  have hb0 : 0 ≤ 1 - 1 / 2 * (if b then (1 - 1 / 2 : ℝ) ^ T.card else
      1 - (1 - 1 / 2) ^ T.card) := by
    have : (1 / 2 : ℝ) ^ T.card ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have : 0 ≤ (1 / 2 : ℝ) ^ T.card := by positivity
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> nlinarith
  calc (N.choose (N - m) : ℝ) * (1 - 1 / 2 * (if b then (1 - 1 / 2 : ℝ) ^ T.card else
        1 - (1 - 1 / 2) ^ T.card)) ^ (N - m)
      ≤ (n : ℝ) ^ m * ρ ^ (n - y - 1 - m) := by
        refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
        · rw [Nat.choose_symm hmN]
          calc (N.choose m : ℝ) ≤ (N : ℝ) ^ m := by exact_mod_cast Nat.choose_le_pow N m
            _ ≤ (n : ℝ) ^ m := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hNn) m
        · calc (1 - 1 / 2 * (if b then (1 - 1 / 2 : ℝ) ^ T.card else
                1 - (1 - 1 / 2) ^ T.card)) ^ (N - m) ≤ ρ ^ (N - m) :=
              pow_le_pow_left₀ hb0 hb _
            _ ≤ ρ ^ (n - y - 1 - m) := pow_le_pow_of_le_one hρ0 hρ1 (by omega)

/-- **The union bound for `¬ s059E15831`** at `p = 1/2`. -/
theorem s062_pr_notE_le {y m : ℕ} (hy : 1 ≤ y) (hm : m + y + 1 ≤ n) :
    pr (1 / 2) (fun x : Fin n × Fin n → Bool => ¬ s059E15831 y m x) ≤
      2 * (n : ℝ) ^ (y + 1 + m) * (1 - (1 / 2 : ℝ) ^ (y + 1)) ^ (n - y - 1 - m) := by
  classical
  set ρ := 1 - (1 / 2 : ℝ) ^ (y + 1) with hρ
  have hρ0 : 0 ≤ ρ := by
    have : (1 / 2 : ℝ) ^ (y + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hρ1 : ρ ≤ 1 := by
    have : 0 ≤ (1 / 2 : ℝ) ^ (y + 1) := by positivity
    linarith
  have hone : ∀ T ∈ powersetCard y (univ : Finset (Fin n)), ∀ (u : Fin n) (b : Bool),
      pr (1 / 2) (fun x => ((univ \ (T ∪ {u})).filter fun v =>
        ((∀ w ∈ T, x (v, w) = false) ↔ b = true) ∧ x (u, v) = true).card ≤ m) ≤
      (n : ℝ) ^ m * ρ ^ (n - y - 1 - m) := fun T hT u b => s062_one_T hy hm hT u b
  -- the union bound
  have hsub : ∀ x : Fin n × Fin n → Bool, ¬ s059E15831 y m x →
      ∃ T ∈ powersetCard y (univ : Finset (Fin n)), ∃ u ∈ (univ : Finset (Fin n)),
        ∃ b ∈ (univ : Finset Bool), ((univ \ (T ∪ {u})).filter fun v =>
          ((∀ w ∈ T, x (v, w) = false) ↔ b = true) ∧ x (u, v) = true).card ≤ m := by
    intro x hx
    simp only [s059E15831, not_forall, not_and_or, not_lt] at hx
    obtain ⟨T, hT, u, h⟩ := hx
    refine ⟨T, mem_powersetCard.2 ⟨subset_univ _, hT⟩, u, mem_univ _, ?_⟩
    rcases h with h | h
    · refine ⟨true, mem_univ _, le_trans (card_le_card fun v hv => ?_) h⟩
      simp only [mem_filter, mem_sdiff, mem_univ, true_and, iff_true] at hv ⊢
      exact ⟨s055_mem_Z.2 hv.2.1, hv.2.2⟩
    · refine ⟨false, mem_univ _, le_trans (card_le_card fun v hv => ?_) h⟩
      simp only [mem_filter, mem_sdiff, mem_univ, true_and, Bool.false_eq_true, iff_false,
        mem_compl] at hv ⊢
      exact ⟨fun h' => hv.2.1 (s055_mem_Z.1 h'), hv.2.2⟩
  calc pr (1 / 2) (fun x : Fin n × Fin n → Bool => ¬ s059E15831 y m x)
      ≤ ∑ T ∈ powersetCard y (univ : Finset (Fin n)), ∑ u : Fin n, ∑ b : Bool,
          pr (1 / 2) (fun x => ((univ \ (T ∪ {u})).filter fun v =>
            ((∀ w ∈ T, x (v, w) = false) ↔ b = true) ∧ x (u, v) = true).card ≤ m) := by
        refine (pr_mono (by norm_num) (by norm_num) hsub).trans ?_
        refine (pr_exists_le (by norm_num) (by norm_num) _ _).trans
          (Finset.sum_le_sum fun T _ => ?_)
        refine (pr_exists_le (by norm_num) (by norm_num) _ _).trans
          (Finset.sum_le_sum fun u _ => ?_)
        exact pr_exists_le (by norm_num) (by norm_num) _ _
    _ ≤ ∑ _T ∈ powersetCard y (univ : Finset (Fin n)), ∑ _u : Fin n, ∑ _b : Bool,
          (n : ℝ) ^ m * ρ ^ (n - y - 1 - m) :=
        Finset.sum_le_sum fun T hT => Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun b _ =>
          hone T hT u b
    _ = (n.choose y : ℝ) * (n * (2 * ((n : ℝ) ^ m * ρ ^ (n - y - 1 - m)))) := by
        simp [card_powersetCard]
    _ ≤ (n : ℝ) ^ y * (n * (2 * ((n : ℝ) ^ m * ρ ^ (n - y - 1 - m)))) := by
        gcongr; exact_mod_cast Nat.choose_le_pow n y
    _ = _ := by ring

end Modal.Random
