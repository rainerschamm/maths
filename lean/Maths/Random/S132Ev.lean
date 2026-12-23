import Maths.Random.S132Frame

/-!
# S132, part 3: the event of step 3 has probability tending to `1`

`s132Ev m w y M`: for every `y`-set `T`, point `u`, block `j ≤ m` and bits `(a, b)` (with
`u ∉ T` if `b = false`), `u` has more than `M` successors `v ∈ W_j \ T` with `s132Ok x T a b v`.
For fixed `T, u, j, a, b`, the events "`v` is such a successor" for `v ∈ W_j \ (T ∪ {u})` depend
on the disjoint sets of arrows `{(u,v)} ∪ {v} × T ∪ T × {v}` and have probability at least
`2^{-(2y+1)}` at `p = 1/2` (`s132_one_ge`). So at most `M` of them occur with probability at
most `C(N, M) (1 - 2^{-(2y+1)})^{N-M}` (`s062_pr_few_le`), and a union bound over `T, u, j, a, b`
gives `Pr(¬ Ev) ≤ 4 (m+1) n^{y+1+M} (1 - 2^{-(2y+1)})^{w-y-1-M}` (`s132_pr_notEv_le`). With
`w = ⌊n/(m+1)⌋`, `y = ⌈2 log₂ L⌉` and `M = k + c + y` of frame 15831 this tends to `0`
(`s132_notEv_tendsto`). This replaces the book's Chernoff bound for the pools (which conditions
on `G_ω`): the event is about `x` alone, for all `y`-sets `T` at once.
-/

namespace Modal.Random

open Finset Filter Topology Modal.S045

variable {n : ℕ}

/-- `Pr(v ∉ T sends no arrow into T) = 2^{-|T|}` and its complement. -/
lemma s132_pr_A2 (T : Finset (Fin n)) (v : Fin n) (a : Bool) :
    (1 / 2 : ℝ) ^ T.card * (if a then 2 ^ T.card - 1 else 1) =
      pr (1 / 2) (fun x : Fin n × Fin n → Bool => (∀ w ∈ T, x (v, w) = false) ↔ a = false) := by
  have hNT : pr (1 / 2) (fun x : Fin n × Fin n → Bool => ∀ w ∈ T, x (v, w) = false) =
      (1 / 2 : ℝ) ^ T.card := by
    have := pr_allFalse (p := 1 / 2) ({v} ×ˢ T)
    rw [card_product, card_singleton, one_mul, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
      at this
    rw [← this]
    exact pr_congr fun x => by simp
  cases a
  · simp only [Bool.false_eq_true, ite_false, mul_one, iff_true]; exact hNT.symm
  · simp only [ite_true, Bool.true_eq_false, iff_false]
    have h := pr_add_not (p := 1 / 2) (fun x : Fin n × Fin n → Bool => ∀ w ∈ T, x (v, w) = false)
    rw [hNT] at h
    rw [mul_sub, mul_one, ← mul_pow, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_pow]
    linarith

lemma s132_dep_A2 (T : Finset (Fin n)) (v : Fin n) (a : Bool) :
    DependsOn (fun x : Fin n × Fin n → Bool => (∀ w ∈ T, x (v, w) = false) ↔ a = false)
      ↑({v} ×ˢ T) := fun x x' h => by
  dsimp only
  have : (∀ w ∈ T, x (v, w) = false) ↔ (∀ w ∈ T, x' (v, w) = false) :=
    forall₂_congr fun w hw => by rw [h (v, w) (by simp [hw])]
  rw [this]

/-- **One successor**: probability at least `2^{-(2y+1)}`. -/
lemma s132_one_ge {T : Finset (Fin n)} {y : ℕ} (hT : T.card = y) (hy : 1 ≤ y) (u v : Fin n)
    (hvT : v ∉ T) (hvu : v ≠ u) (a b : Bool) (hb : b = false → u ∉ T) :
    (1 / 2 : ℝ) ^ (2 * y + 1) ≤
      pr (1 / 2) (fun x : Fin n × Fin n → Bool => s132Ok x T a b v ∧ x (u, v) = true) := by
  classical
  have hX : pr (1 / 2) (fun x : Fin n × Fin n → Bool => x (u, v) = true) = 1 / 2 := by
    have := pr_someTrue (p := 1 / 2) ({(u, v)} : Finset (Fin n × Fin n))
    rw [card_singleton, pow_one] at this
    rw [show (1 - (1 - 1 / 2) : ℝ) = 1 / 2 by norm_num] at this
    exact (pr_congr fun x => by simp).trans this
  have hdepX : DependsOn (fun x : Fin n × Fin n → Bool => x (u, v) = true)
      ↑({(u, v)} : Finset (Fin n × Fin n)) := fun x x' h => by
    dsimp only; rw [h (u, v) (by simp)]
  have hA2 : (1 / 2 : ℝ) ^ y ≤
      pr (1 / 2) (fun x : Fin n × Fin n → Bool => (∀ w ∈ T, x (v, w) = false) ↔ a = false) := by
    rw [← s132_pr_A2, hT]
    have h1 : (1 : ℝ) ≤ if a then 2 ^ y - 1 else 1 := by
      split_ifs
      · have : (2 : ℝ) ≤ 2 ^ y := by
          calc (2 : ℝ) = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ y := pow_le_pow_right₀ (by norm_num) hy
        linarith
      · exact le_refl _
    have : (0 : ℝ) ≤ (1 / 2) ^ y := by positivity
    nlinarith
  -- the three pieces
  have hd1 : Disjoint (↑({v} ×ˢ T) : Set (Fin n × Fin n))
      ↑({(u, v)} : Finset (Fin n × Fin n)) := by
    rw [Finset.disjoint_coe, Finset.disjoint_left]
    rintro ⟨a', b'⟩ h1 h2
    simp only [mem_product, mem_singleton, Prod.mk.injEq] at h1 h2
    exact hvT (h2.2 ▸ h1.2)
  cases b
  · -- `b = false`: no arrow from `T` to `v` either
    have huT := hb rfl
    have hdep3 : DependsOn (fun x : Fin n × Fin n → Bool => ∀ w ∈ T, x (w, v) = false)
        ↑(T ×ˢ {v}) := fun x x' h => by
      dsimp only
      exact forall₂_congr fun w hw => by rw [h (w, v) (by simp [hw])]
    have hp3 : pr (1 / 2) (fun x : Fin n × Fin n → Bool => ∀ w ∈ T, x (w, v) = false) =
        (1 / 2 : ℝ) ^ y := by
      have := pr_allFalse (p := 1 / 2) (T ×ˢ {v})
      rw [card_product, card_singleton, mul_one, hT,
        show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at this
      rw [← this]
      exact pr_congr fun x => by simp
    have hd2 : Disjoint (↑({v} ×ˢ T ∪ T ×ˢ {v}) : Set (Fin n × Fin n))
        ↑({(u, v)} : Finset (Fin n × Fin n)) := by
      rw [Finset.disjoint_coe, Finset.disjoint_left]
      rintro ⟨a', b'⟩ h1 h2
      simp only [mem_union, mem_product, mem_singleton, Prod.mk.injEq] at h1 h2
      obtain ⟨rfl, rfl⟩ := h2
      rcases h1 with ⟨h, -⟩ | ⟨h, -⟩
      · exact hvu.symm h
      · exact huT h
    have hd3 : Disjoint (↑({v} ×ˢ T) : Set (Fin n × Fin n)) ↑(T ×ˢ {v}) := by
      rw [Finset.disjoint_coe, Finset.disjoint_left]
      rintro ⟨a', b'⟩ h1 h2
      simp only [mem_product, mem_singleton] at h1 h2
      exact hvT (h1.1 ▸ h2.1)
    have e23 := pr_and (p := 1 / 2) (s132_dep_A2 T v a) hdep3 hd3
    have hdep23 := (s132_dep_A2 T v a).and hdep3
    have e := pr_and (p := 1 / 2) hdep23 hdepX (by
      rw [← Finset.coe_union]; exact hd2)
    have hcongr : pr (1 / 2) (fun x : Fin n × Fin n → Bool => s132Ok x T a false v ∧
        x (u, v) = true) = pr (1 / 2) (fun x => (((∀ w ∈ T, x (v, w) = false) ↔ a = false) ∧
          ∀ w ∈ T, x (w, v) = false) ∧ x (u, v) = true) :=
      pr_congr fun x => by simp [s132Ok]
    rw [hcongr, e, e23, hX, hp3, pow_succ, two_mul, pow_add]
    have : (0 : ℝ) ≤ (1 / 2) ^ y := by positivity
    nlinarith
  · -- `b = true`
    have e := pr_and (p := 1 / 2) (s132_dep_A2 T v a) hdepX hd1
    have hcongr : pr (1 / 2) (fun x : Fin n × Fin n → Bool => s132Ok x T a true v ∧
        x (u, v) = true) = pr (1 / 2) (fun x => ((∀ w ∈ T, x (v, w) = false) ↔ a = false) ∧
          x (u, v) = true) :=
      pr_congr fun x => by simp [s132Ok]
    rw [hcongr, e, hX, pow_succ, two_mul, pow_add]
    have h0 : (0 : ℝ) ≤ (1 / 2) ^ y := by positivity
    have h1 : (1 / 2 : ℝ) ^ y ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have := mul_le_mul_of_nonneg_left h1 h0
    nlinarith

/-- `|W_j| = w` when `(j+1) w ≤ n`. -/
lemma s132_card_W {w j : ℕ} (h : (j + 1) * w ≤ n) : (s132W (n := n) w j).card = w := by
  have e : (s132W (n := n) w j).map Fin.valEmbedding = Finset.Ico (j * w) ((j + 1) * w) := by
    ext k
    simp only [Finset.mem_map, s132_mem_W, Fin.valEmbedding_apply, mem_Ico]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hk; exact ⟨⟨k, by omega⟩, hk, rfl⟩
  rw [← card_map Fin.valEmbedding, e, Nat.card_Ico]
  rw [add_mul, one_mul]; omega

/-- One `T`, `u`, `j`, `a`, `b`. -/
lemma s132_one_T {y M w j : ℕ} (hy : 1 ≤ y) (hjn : (j + 1) * w ≤ n) (hM : M + y + 1 ≤ w)
    {T : Finset (Fin n)} (hT : T.card = y) (u : Fin n) (a b : Bool) (hb : b = false → u ∉ T) :
    pr (1 / 2) (fun x => ((s132W w j \ T).filter fun v =>
      s132Ok x T a b v ∧ x (u, v) = true).card ≤ M) ≤
      (n : ℝ) ^ M * (1 - (1 / 2 : ℝ) ^ (2 * y + 1)) ^ (w - y - 1 - M) := by
  classical
  set ρ := 1 - (1 / 2 : ℝ) ^ (2 * y + 1) with hρ
  have hρ0 : 0 ≤ ρ := by
    have : (1 / 2 : ℝ) ^ (2 * y + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hρ1 : ρ ≤ 1 := by
    have : 0 ≤ (1 / 2 : ℝ) ^ (2 * y + 1) := by positivity
    linarith
  set V := s132W (n := n) w j \ (T ∪ {u})
  have hV : ∀ v ∈ V, v ∉ T ∧ v ≠ u := fun v hv => by
    simp only [V, Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton, not_or] at hv
    exact hv.2
  set B : Fin n → (Fin n × Fin n → Bool) → Prop := fun v x => s132Ok x T a b v ∧ x (u, v) = true
  set K : Fin n → Set (Fin n × Fin n) := fun v => ↑({v} ×ˢ T ∪ T ×ˢ {v} ∪ {(u, v)})
  have hdep : ∀ v ∈ V, DependsOn (B v) (K v) := by
    intro v _ x x' h
    simp only [B, s132Ok]
    have h1 : (∀ w ∈ T, x (v, w) = false) ↔ (∀ w ∈ T, x' (v, w) = false) :=
      forall₂_congr fun w hw => by rw [h (v, w) (by simp [K, hw])]
    have h2 : (∀ w ∈ T, x (w, v) = false) ↔ (∀ w ∈ T, x' (w, v) = false) :=
      forall₂_congr fun w hw => by rw [h (w, v) (by simp [K, hw])]
    rw [h1, h2, h (u, v) (by simp [K])]
  have hdisj : ∀ v ∈ V, ∀ v' ∈ V, v ≠ v' → Disjoint (K v) (K v') := by
    intro v hv v' hv' hvv
    obtain ⟨hvT, hvu⟩ := hV v hv
    obtain ⟨hvT', hvu'⟩ := hV v' hv'
    rw [Finset.disjoint_coe, Finset.disjoint_left]
    rintro ⟨a', b'⟩ h1 h2
    simp only [mem_union, mem_product, mem_singleton, Prod.mk.injEq] at h1 h2
    rcases h1 with (⟨e1, f1⟩ | ⟨e1, f1⟩) | ⟨e1, f1⟩ <;>
      rcases h2 with (⟨e2, f2⟩ | ⟨e2, f2⟩) | ⟨e2, f2⟩
    all_goals first
      | exact hvv (e1.symm.trans e2)
      | exact hvv (f1.symm.trans f2)
      | exact hvT (e1 ▸ e2)
      | exact hvT' (e2 ▸ e1)
      | exact hvu' (e2.symm.trans e1)
      | exact hvu (e1.symm.trans e2)
  have hρv : ∀ v ∈ V, pr (1 / 2) (fun x => ¬ B v x) ≤ ρ := by
    intro v hv
    have h := s132_one_ge hT hy u v (hV v hv).1 (hV v hv).2 a b hb
    have h2 := pr_add_not (p := 1 / 2) (B v)
    simp only [B] at h2 ⊢
    rw [hρ]; linarith
  have hfew := s062_pr_few_le (by norm_num) (by norm_num) V B K hdep hdisj hρ0 hρv M
  set N := V.card with hN
  have hNn : N ≤ n := by
    calc N ≤ (univ : Finset (Fin n)).card := card_le_card (subset_univ _)
      _ = n := by simp
  have hNy : w - y - 1 ≤ N := by
    have h1 : (T ∪ {u}).card ≤ y + 1 := by
      have := card_union_le T {u}; rw [card_singleton, hT] at this; exact this
    have h2 := le_card_sdiff (T ∪ {u}) (s132W (n := n) w j)
    rw [s132_card_W hjn] at h2
    simp only [hN, V]; omega
  have hmN : M ≤ N := by omega
  calc pr (1 / 2) (fun x => ((s132W w j \ T).filter fun v =>
        s132Ok x T a b v ∧ x (u, v) = true).card ≤ M)
      ≤ pr (1 / 2) (fun x => (V.filter fun v => B v x).card ≤ M) := by
        refine pr_mono (by norm_num) (by norm_num) fun x hx => le_trans (card_le_card ?_) hx
        intro v hv
        simp only [Finset.mem_filter, V, B, Finset.mem_sdiff, Finset.mem_union, not_or] at hv ⊢
        exact ⟨⟨hv.1.1, hv.1.2.1⟩, hv.2⟩
    _ ≤ (N.choose (N - M) : ℝ) * ρ ^ (N - M) := by convert hfew
    _ ≤ (n : ℝ) ^ M * ρ ^ (w - y - 1 - M) := by
        refine mul_le_mul ?_ (pow_le_pow_of_le_one hρ0 hρ1 (by omega)) (by positivity)
          (by positivity)
        rw [Nat.choose_symm hmN]
        calc (N.choose M : ℝ) ≤ (N : ℝ) ^ M := by exact_mod_cast Nat.choose_le_pow N M
          _ ≤ (n : ℝ) ^ M := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hNn) M

/-- **The union bound for `¬ s132Ev`** at `p = 1/2`. -/
theorem s132_pr_notEv_le {m w y M : ℕ} (hy : 1 ≤ y) (hw : (m + 1) * w ≤ n)
    (hM : M + y + 1 ≤ w) :
    pr (1 / 2) (fun x : Fin n × Fin n → Bool => ¬ s132Ev m w y M x) ≤
      4 * (m + 1) * (n : ℝ) ^ (y + 1 + M) * (1 - (1 / 2 : ℝ) ^ (2 * y + 1)) ^ (w - y - 1 - M) := by
  classical
  set ρ := 1 - (1 / 2 : ℝ) ^ (2 * y + 1) with hρ
  have hρ0 : 0 ≤ ρ := by
    have : (1 / 2 : ℝ) ^ (2 * y + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  set Ev1 : Finset (Fin n) → Fin n → Fin (m + 1) → Bool → Bool →
      (Fin n × Fin n → Bool) → Prop := fun T u j a b x =>
    (b = false → u ∉ T) ∧ ((s132W w j.val \ T).filter fun v =>
      s132Ok x T a b v ∧ x (u, v) = true).card ≤ M
  have hone : ∀ T ∈ powersetCard y (univ : Finset (Fin n)), ∀ u j a b,
      pr (1 / 2) (Ev1 T u j a b) ≤ (n : ℝ) ^ M * ρ ^ (w - y - 1 - M) := by
    intro T hT u j a b
    have hTc := (mem_powersetCard.1 hT).2
    by_cases hb : b = false → u ∉ T
    · refine (pr_mono (by norm_num) (by norm_num) fun x hx => hx.2).trans ?_
      have hj : (j.val + 1) * w ≤ n :=
        le_trans (Nat.mul_le_mul_right _ (by omega)) hw
      exact s132_one_T hy hj hM hTc u a b hb
    · rw [pr_congr (B := fun _ => False) fun x => by simp only [Ev1]; tauto, pr_false]
      positivity
  have hsub : ∀ x : Fin n × Fin n → Bool, ¬ s132Ev m w y M x →
      ∃ T ∈ powersetCard y (univ : Finset (Fin n)), ∃ u ∈ (univ : Finset (Fin n)),
        ∃ j ∈ (univ : Finset (Fin (m + 1))), ∃ a ∈ (univ : Finset Bool),
          ∃ b ∈ (univ : Finset Bool), Ev1 T u j a b x := by
    intro x hx
    simp only [s132Ev, not_forall, not_lt] at hx
    obtain ⟨T, hT, u, j, a, b, hb, h⟩ := hx
    exact ⟨T, mem_powersetCard.2 ⟨subset_univ _, hT⟩, u, mem_univ _, j, mem_univ _, a,
      mem_univ _, b, mem_univ _, hb, h⟩
  calc pr (1 / 2) (fun x : Fin n × Fin n → Bool => ¬ s132Ev m w y M x)
      ≤ ∑ T ∈ powersetCard y (univ : Finset (Fin n)), ∑ u : Fin n, ∑ j : Fin (m + 1),
          ∑ a : Bool, ∑ b : Bool, pr (1 / 2) (Ev1 T u j a b) := by
        refine (pr_mono (by norm_num) (by norm_num) hsub).trans ?_
        refine (pr_exists_le (by norm_num) (by norm_num) _ _).trans
          (Finset.sum_le_sum fun T _ => ?_)
        refine (pr_exists_le (by norm_num) (by norm_num) _ _).trans
          (Finset.sum_le_sum fun u _ => ?_)
        refine (pr_exists_le (by norm_num) (by norm_num) _ _).trans
          (Finset.sum_le_sum fun j _ => ?_)
        refine (pr_exists_le (by norm_num) (by norm_num) _ _).trans
          (Finset.sum_le_sum fun a _ => ?_)
        exact pr_exists_le (by norm_num) (by norm_num) _ _
    _ ≤ ∑ _T ∈ powersetCard y (univ : Finset (Fin n)), ∑ _u : Fin n, ∑ _j : Fin (m + 1),
          ∑ _a : Bool, ∑ _b : Bool, (n : ℝ) ^ M * ρ ^ (w - y - 1 - M) :=
        Finset.sum_le_sum fun T hT => Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun j _ =>
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hone T hT u j a b
    _ = (n.choose y : ℝ) * (n * ((m + 1) * (2 * (2 * ((n : ℝ) ^ M * ρ ^ (w - y - 1 - M)))))) := by
        simp [card_powersetCard]
    _ ≤ (n : ℝ) ^ y * (n * ((m + 1) * (2 * (2 * ((n : ℝ) ^ M * ρ ^ (w - y - 1 - M)))))) := by
        gcongr; exact_mod_cast Nat.choose_le_pow n y
    _ = _ := by ring

/-- **`Pr(¬ s132Ev) → 0`** for `w = ⌊n/(m+1)⌋` and the sizes of frame 15831,
`M = k + c + y`. -/
theorem s132_notEv_tendsto (m : ℕ) : Tendsto (fun n => pr (1 / 2)
    (fun x : Fin n × Fin n → Bool => ¬ s132Ev m (n / (m + 1)) (s062y15831 n)
      (s062k15831 n + s062c15831 n + s062y15831 n) x)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => 4 * (m + 1) * Real.exp (-(s059L n ^ 2))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun L : ℝ => -(L ^ 2)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop two_ne_zero)
    have := ((Real.tendsto_exp_atBot.comp h1).comp s059_tendsto_L).const_mul (4 * ((m : ℝ) + 1))
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => pr_nonneg (by norm_num) (by norm_num) _) ?_
  have e1 := s062_ev_small 6 (b := 1) one_pos (160 * (m + 1)) (c := 1) one_pos
  filter_upwards [s062_sizes15831, s059_tendsto_L.eventually_ge_atTop 16,
    s059_tendsto_L.eventually_ge_atTop (Real.exp 1), e1, eventually_ge_atTop 1]
    with n hs hL16 hLe h1 hn
  obtain ⟨k1, k2, k3, k4, k5, c1, c2, c3, c4, c5, y1, y3, y2, y4⟩ := hs
  set L := s059L n with hL
  set k := s062k15831 n
  set c := s062c15831 n
  set y := s062y15831 n
  set w := n / (m + 1) with hw
  have h1' : 160 * (m + 1) * (L ^ 6 * (2 : ℝ) ^ (-L)) ≤ 1 := by simpa using h1
  have hL0 : 0 < L := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnL : (n : ℝ) = (2 : ℝ) ^ L := (s059_two_pow_L hn).symm
  have hinv : ((n : ℝ))⁻¹ = (2 : ℝ) ^ (-L) := s062_inv_n hn
  have hlog1 : 1 ≤ Real.log L := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hLe
  have hyL : (y : ℝ) + 1 ≤ L := by
    have h8 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < L / 8)
    rw [Real.log_div hL0.ne' (by norm_num)] at h8
    have : Real.log 8 ≤ 3 := by
      have : Real.log 8 = 3 * Real.log 2 := by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
      have := Real.log_two_lt_d9; linarith
    linarith
  have hm1 : (1 : ℝ) ≤ m + 1 := by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith
  have hL6 : 160 * (m + 1) * L ^ 6 ≤ n := by
    have e : 160 * (m + 1) * L ^ 6 = 160 * (m + 1) * (L ^ 6 * (2 : ℝ) ^ (-L)) * n := by
      rw [← hinv]; field_simp
    rw [e]; nlinarith
  -- the sizes
  have hmR : ((y + 1 + (k + c + y) : ℕ) : ℝ) ≤ 4 * L := by push_cast; linarith
  have hLL : L ≤ L ^ 6 := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
  -- `w ≥ n/(m+1) - 1`
  have hwR : (n : ℝ) / (m + 1) - 1 ≤ w := by
    have h := Nat.lt_div_mul_add (a := n) (b := m + 1) (by omega)
    have : (n : ℝ) < (w : ℝ) * (m + 1) + (m + 1) := by
      have : ((n : ℕ) : ℝ) < ((n / (m + 1) * (m + 1) + (m + 1) : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at this; exact this
    rw [div_sub_one (by positivity), div_le_iff₀ (by positivity)]
    linarith
  have hn8 : 160 * L ^ 6 ≤ (n : ℝ) / (m + 1) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hwN : (n : ℝ) / (2 * (m + 1)) ≤ ((w - y - 1 - (k + c + y) : ℕ) : ℝ) := by
    have hle : ((y + 1 + (k + c + y) : ℕ) : ℝ) + (n : ℝ) / (2 * (m + 1)) ≤ w := by
      have : (n : ℝ) / (2 * (m + 1)) = (n : ℝ) / (m + 1) / 2 := by field_simp
      rw [this]; nlinarith
    have hle' : y + 1 + (k + c + y) ≤ w := by
      have : ((y + 1 + (k + c + y) : ℕ) : ℝ) ≤ w := by
        have : (0 : ℝ) ≤ (n : ℝ) / (2 * (m + 1)) := by positivity
        linarith
      exact_mod_cast this
    rw [show w - y - 1 - (k + c + y) = w - (y + 1 + (k + c + y)) by omega, Nat.cast_sub hle']
    linarith
  have hMw : (k + c + y) + y + 1 ≤ w := by
    have : ((y + 1 + (k + c + y) : ℕ) : ℝ) ≤ w := by
      have : (0 : ℝ) ≤ (n : ℝ) / (2 * (m + 1)) := by positivity
      have : (0 : ℝ) ≤ ((w - y - 1 - (k + c + y) : ℕ) : ℝ) := Nat.cast_nonneg _
      have h' : (y + 1 + (k + c + y) : ℕ) ≤ w ∨ w < y + 1 + (k + c + y) := le_or_gt _ _
      rcases h' with h' | h'
      · exact_mod_cast h'
      · exfalso
        have : w - y - 1 - (k + c + y) = 0 := by omega
        rw [this] at hwN; simp at hwN
        have : (0 : ℝ) < (n : ℝ) / (2 * (m + 1)) := by positivity
        linarith
    have : y + 1 + (k + c + y) ≤ w := by exact_mod_cast this
    omega
  have hwn : (m + 1) * w ≤ n := by rw [hw, mul_comm]; exact Nat.div_mul_le_self n (m + 1)
  refine (s132_pr_notEv_le y1 hwn hMw).trans ?_
  -- `2^{-(2y+1)} ≥ 1/(8 L⁴)`
  have hy2 : (y : ℝ) < 2 * Real.logb 2 L + 1 := Nat.ceil_lt_add_one (by
    have : 0 ≤ Real.logb 2 L := Real.logb_nonneg (by norm_num) (by linarith)
    linarith)
  have hxq : 1 / (8 * L ^ 4) ≤ (1 / 2 : ℝ) ^ (2 * y + 1) := by
    rw [s059_half_pow]
    have e2 : (2 : ℝ) ^ (Real.logb 2 L * 4 + 3) = 8 * L ^ 4 := by
      rw [Real.rpow_add (by norm_num), Real.rpow_mul (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) hL0]
      norm_num; ring
    have e : 1 / (8 * L ^ 4) = (2 : ℝ) ^ (-(Real.logb 2 L * 4 + 3)) := by
      rw [Real.rpow_neg (by norm_num), e2, one_div]
    rw [e]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    push_cast; linarith
  have hx1 : (1 / 2 : ℝ) ^ (2 * y + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hpow : (1 - (1 / 2 : ℝ) ^ (2 * y + 1)) ^ (w - y - 1 - (k + c + y)) ≤
      Real.exp (-(n / (16 * (m + 1) * L ^ 4))) := by
    calc (1 - (1 / 2 : ℝ) ^ (2 * y + 1)) ^ (w - y - 1 - (k + c + y))
        ≤ Real.exp (-(1 / 2 : ℝ) ^ (2 * y + 1)) ^ (w - y - 1 - (k + c + y)) := by
          refine pow_le_pow_left₀ (by linarith) ?_ _
          have := Real.add_one_le_exp (-(1 / 2 : ℝ) ^ (2 * y + 1)); linarith
      _ = Real.exp (-((w - y - 1 - (k + c + y) : ℕ) * (1 / 2 : ℝ) ^ (2 * y + 1))) := by
          rw [← Real.exp_natCast_mul]; ring_nf
      _ ≤ Real.exp (-(n / (16 * (m + 1) * L ^ 4))) := by
          refine Real.exp_le_exp.2 ?_
          have : (n : ℝ) / (16 * (m + 1) * L ^ 4) =
              ((n : ℝ) / (2 * (m + 1))) * (1 / (8 * L ^ 4)) := by field_simp; ring
          rw [this, neg_le_neg_iff]
          exact mul_le_mul hwN hxq (by positivity) (by positivity)
  have hnpow : (n : ℝ) ^ (y + 1 + (k + c + y)) ≤ Real.exp (4 * Real.log 2 * L ^ 2) := by
    rw [hnL, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      Real.rpow_def_of_pos (by norm_num)]
    refine Real.exp_le_exp.2 ?_
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have : L * ((y + 1 + (k + c + y) : ℕ) : ℝ) ≤ L * (4 * L) :=
      mul_le_mul_of_nonneg_left hmR hL0.le
    nlinarith
  have hfin : 4 * Real.log 2 * L ^ 2 - n / (16 * (m + 1) * L ^ 4) ≤ -(L ^ 2) := by
    have hl2 : Real.log 2 < 7 / 10 := by have := Real.log_two_lt_d9; linarith
    have : 10 * L ^ 2 ≤ n / (16 * (m + 1) * L ^ 4) := by
      rw [le_div_iff₀ (by positivity)]
      have e : 10 * L ^ 2 * (16 * (m + 1) * L ^ 4) = 160 * (m + 1) * L ^ 6 := by ring
      linarith only [hL6, e]
    have h7 : Real.log 2 * L ^ 2 ≤ 7 / 10 * L ^ 2 :=
      mul_le_mul_of_nonneg_right hl2.le (sq_nonneg L)
    linarith only [this, h7, sq_nonneg L]
  calc 4 * (m + 1) * (n : ℝ) ^ (y + 1 + (k + c + y)) *
        (1 - (1 / 2 : ℝ) ^ (2 * y + 1)) ^ (w - y - 1 - (k + c + y))
      ≤ 4 * (m + 1) * Real.exp (4 * Real.log 2 * L ^ 2) *
          Real.exp (-(n / (16 * (m + 1) * L ^ 4))) := by
        gcongr
    _ = 4 * (m + 1) * Real.exp (4 * Real.log 2 * L ^ 2 - n / (16 * (m + 1) * L ^ 4)) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ 4 * (m + 1) * Real.exp (-(L ^ 2)) := by gcongr

end Modal.Random
