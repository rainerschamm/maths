import Maths.Random.S104Pr

/-!
# S104, part 6: the probability of the good event of the count, from below

At `p = 1/2`, notation of `S104Pr.lean` (`q = 1/2`, `t = k + c + b + r + e`, `α = |A|`,
`e₀ = s062e0 q s rq`). **`s104_pr_good_ge`**: for every configuration `ω`,
`Pr(s104Good m₀ j₀ ω) ≥ q^α e₀^{n-t} ι` with
`ι = 1 - 8tε - K₁ - K₂ - K₃ - K₄` (`s104Iota`), where
* `K₁ = ∑_{k-4 ≤ i < k} C(k,i) ((t q^i + n q^{2i})/e₀)^{k-i}/(k-i)!` (exclusion `N1`, independent
  `k`-sets meeting `S` in `k-4` to `k-1` points; the close bound `s062_close_sum`);
* `K₂ = m₀ b^{2m₀} (1 - q^m/2)^{n-t}` (`N2`: at most `b^{2j}` sets `P'` with `|P \ P'| = j`, each
  costing `(1 - q^m (1 - q^j))^{n-t}`, `s104_pr_kill_out`);
* `K₃ = m₀ r^{2m₀} (1 - q^d/2)^{n-t}` (`N3`, the same for `D'`);
* `K₄ = ∑_{m₀ < j ≤ m} b^{2j} r^{j₀} q^{j j₀}` (`N4`: the arrows from `P' \ P` into `J` absent,
  `s104_pr_kill_abs`).
-/

namespace Modal.S104

open Finset Modal Modal.Random Modal.S045 Modal.GenSM

variable {n : ℕ} {k c m b d r e : ℕ} {ω : Fin 7 → Finset (Fin n)}

/-- The data with the event `G_ω` alone (for the close bound). -/
def s104Data0 (n k c m b d r e : ℕ) : S062Data n 7 8 where
  s := s104sz k c m b d r e
  a0 := 0
  rq := s104rq
  A := s104A
  Good := s104G

theorem s104_val0 (hmb : m ≤ b) (hdr : d ≤ r) :
    S143Val (s104Data0 n k c m b d r e) (b.choose m * r.choose d) where
  rq_inj := s104_rq_inj
  A_sub ω _ := (s104_valid ω).neg_sub
  ind_sub ω _ := fun i hi => by
    obtain ⟨u, v⟩ := i
    simp only [mem_product] at hi
    exact s104_mem_A.2 (Or.inl hi)
  good_A ω _ x h i hi := by obtain ⟨u, v⟩ := i; exact s104_neg h hi
  good_E ω _ x h v hv := s104_good_E h hv
  mult S x T hT := s104_mult hmb hdr S x T (fun ω hω => (hT ω hω).1)
    (fun ω hω => ⟨(hT ω hω).2.1, (hT ω hω).2.2⟩)
  close ω hω u hu w hw := by
    have hwu : (w, u) ∉ s104A ω := by
      intro h
      rcases s104_mem_A.1 h with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact hu h
      · exact s104_dj hω (show (0 : Fin 7) ≠ 1 by decide) hw h
      · exact s104_dj hω (show (0 : Fin 7) ≠ 1 by decide) hw h
      · exact s104_dj hω (show (0 : Fin 7) ≠ 2 by decide) hw h
      · exact s104_dj hω (show (0 : Fin 7) ≠ 4 by decide) hw h
    refine ⟨fun huU => ⟨fun h => ?_, hwu⟩, Or.inr hwu⟩
    rcases s104_mem_A.1 h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;>
      exact huU (s062_sub_U ω _ h)

/-- The sets `P' ⊆ B` with `|P'| = |P|` and `|P \ P'| = j`: at most `b^{2j}`. -/
lemma s104_count_near {P B : Finset (Fin n)} (hPB : P ⊆ B) (j : ℕ) :
    (((powersetCard P.card B).filter fun P' => (P \ P').card = j).card : ℝ) ≤
      (B.card : ℝ) ^ (2 * j) := by
  classical
  set T := (powersetCard P.card B).filter fun P' => (P \ P').card = j
  have hmaps : ∀ P' ∈ T, (P \ P', P' \ P) ∈ powersetCard j P ×ˢ powersetCard j B := by
    intro P' hP'
    obtain ⟨h1, h2⟩ := mem_filter.1 hP'
    obtain ⟨h3, h4⟩ := mem_powersetCard.1 h1
    refine mem_product.2 ⟨mem_powersetCard.2 ⟨sdiff_subset, h2⟩,
      mem_powersetCard.2 ⟨sdiff_subset.trans h3, ?_⟩⟩
    show (P' \ P).card = j
    have e1 := card_sdiff_add_card_inter P' P
    have e2 := card_sdiff_add_card_inter P P'
    rw [inter_comm P P'] at e2
    omega
  have hinj : Set.InjOn (fun P' : Finset (Fin n) => (P \ P', P' \ P)) ↑T := by
    intro A hA A' hA' h
    simp only [Prod.mk.injEq] at h
    have hA1 := (mem_powersetCard.1 (mem_filter.1 hA).1).1
    rw [← sdiff_union_inter A P, ← sdiff_union_inter A' P, h.2]
    congr 1
    rw [inter_comm, inter_comm A' P, ← sdiff_sdiff_right_self, ← sdiff_sdiff_right_self, h.1]
  have hc := card_le_card_of_injOn _ hmaps hinj
  rw [card_product, card_powersetCard, card_powersetCard] at hc
  have h1 : P.card.choose j ≤ B.card ^ j :=
    (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (card_le_card hPB) _)
  have h2 := Nat.choose_le_pow B.card j
  have : T.card ≤ B.card ^ (2 * j) := by
    calc T.card ≤ P.card.choose j * B.card.choose j := hc
      _ ≤ B.card ^ j * B.card ^ j := Nat.mul_le_mul h1 h2
      _ = B.card ^ (2 * j) := by ring
  exact_mod_cast this

/-- The terms `K₁, …, K₄` and `ι`. -/
noncomputable def s104K1 (n k t : ℕ) (e0 : ℝ) : ℝ :=
  ∑ i ∈ Ico (k - 4) k, (k.choose i : ℝ) *
    ((((t : ℝ) * (1 - 1 / 2 : ℝ) ^ i + n * (1 - 1 / 2 : ℝ) ^ (2 * i)) / e0) ^ (k - i) /
      (k - i).factorial)

noncomputable def s104K2 (N b m m₀ : ℕ) : ℝ :=
  m₀ * (b : ℝ) ^ (2 * m₀) * (1 - (1 - 1 / 2 : ℝ) ^ m / 2) ^ N

noncomputable def s104K4 (b m r m₀ j₀ : ℕ) : ℝ :=
  ∑ j ∈ Ioc m₀ m, (b : ℝ) ^ (2 * j) * (r : ℝ) ^ j₀ * (1 - 1 / 2 : ℝ) ^ (j * j₀)

noncomputable def s104Iota (n k c m b d r e m₀ j₀ : ℕ) (ε : ℝ) : ℝ :=
  1 - 8 * (k + c + b + r + e : ℕ) * ε -
    s104K1 n k (k + c + b + r + e) (s062e0 (1 - 1 / 2) (s104sz k c m b d r e) s104rq) -
    s104K2 (n - (k + c + b + r + e)) b m m₀ - s104K2 (n - (k + c + b + r + e)) r d m₀ -
    s104K4 b m r m₀ j₀

/-- `∑_{1 ≤ j ≤ m₀} b^{2j} ≤ m₀ b^{2m₀}`. -/
lemma s104_sum_pow_le (b m₀ : ℕ) (hb : 1 ≤ b) :
    ∑ j ∈ Icc 1 m₀, (b : ℝ) ^ (2 * j) ≤ m₀ * (b : ℝ) ^ (2 * m₀) := by
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  calc ∑ j ∈ Icc 1 m₀, (b : ℝ) ^ (2 * j) ≤ ∑ j ∈ Icc 1 m₀, (b : ℝ) ^ (2 * m₀) :=
        Finset.sum_le_sum fun j hj => pow_le_pow_right₀ hb1 (by
          have := (mem_Icc.1 hj).2; omega)
    _ = _ := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp

/-- The number of near sets: `|{P' : 1 ≤ |P \ P'| ≤ m₀}| ≤ m₀ |B|^{2 m₀}`. -/
lemma s104_count_near_le {P B : Finset (Fin n)} (hPB : P ⊆ B) (hB : 1 ≤ B.card) (m₀ : ℕ) :
    (((powersetCard P.card B).filter fun P' => 1 ≤ (P \ P').card ∧ (P \ P').card ≤ m₀).card
      : ℝ) ≤ m₀ * (B.card : ℝ) ^ (2 * m₀) := by
  classical
  set T := (powersetCard P.card B).filter fun P' => 1 ≤ (P \ P').card ∧ (P \ P').card ≤ m₀
  have h := Finset.card_eq_sum_card_fiberwise (f := fun P' => (P \ P').card) (t := Icc 1 m₀)
    (s := T) fun P' hP' => by
      have := (mem_filter.1 hP').2
      exact mem_Icc.2 this
  have h2 : (T.card : ℝ) ≤ ∑ j ∈ Icc 1 m₀, (B.card : ℝ) ^ (2 * j) := by
    rw [h, Nat.cast_sum]
    refine Finset.sum_le_sum fun j _ => le_trans ?_ (s104_count_near hPB j)
    exact_mod_cast card_le_card fun P' hP' => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hP'
      exact mem_filter.2 ⟨(mem_filter.1 h1).1, h2⟩
  exact h2.trans (s104_sum_pow_le _ _ hB)

/-- **The exclusions `N2`, `N3`**: a near set `Y` for an outward class `X = ω a`. -/
theorem s104_kill_near (hmb : m ≤ b) (hdr : d ≤ r)
    (hω : ω ∈ s062Cfg n (s104sz k c m b d r e)) {a a' : Fin 7} {rX : Fin 8}
    (hrX : s104rq rX = (a, true)) (haa' : a ≠ a')
    (hY : ∀ rr, rr ≠ rX → (s104rq rr).2 = true → (s104rq rr).1 ≠ a ∧ (s104rq rr).1 ≠ a')
    (hB : 1 ≤ (ω a ∪ ω a').card) (m₀ : ℕ) :
    pr (1 / 2) (fun x => s104G ω x ∧ ∃ Y ∈ (powersetCard (ω a).card (ω a ∪ ω a')).filter
        (fun Y => 1 ≤ (ω a \ Y).card ∧ (ω a \ Y).card ≤ m₀),
        ∀ v ∉ s062U ω, ∃ w ∈ Y, x (v, w) = true) ≤
      (1 - 1 / 2) ^ (k * k + c * k + c * b + m * r + d * e) *
        s062e0 (1 - 1 / 2) (s104sz k c m b d r e) s104rq ^ (n - (k + c + b + r + e)) *
        (m₀ * ((ω a ∪ ω a').card : ℝ) ^ (2 * m₀) *
          (1 - (1 - 1 / 2 : ℝ) ^ (ω a).card / 2) ^ (n - (k + c + b + r + e))) := by
  classical
  set T := (powersetCard (ω a).card (ω a ∪ ω a')).filter
    (fun Y => 1 ≤ (ω a \ Y).card ∧ (ω a \ Y).card ≤ m₀)
  set N := n - (k + c + b + r + e)
  set e0 := s062e0 (1 - 1 / 2 : ℝ) (s104sz k c m b d r e) s104rq
  have he0 : 0 ≤ e0 := s062e0_nonneg (by norm_num) (by norm_num) _ _
  have hq : (0 : ℝ) ≤ (1 - 1 / 2 : ℝ) ^ (k * k + c * k + c * b + m * r + d * e) := by positivity
  have hp0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hdisj : Disjoint (ω a) (ω a') := (s062_mem_cfg.1 hω).2 a a' haa'
  have hterm : ∀ Y ∈ T, pr (1 / 2) (fun x => s104G ω x ∧ ∀ v ∉ s062U ω, ∃ w ∈ Y,
      x (v, w) = true) ≤ (1 - 1 / 2) ^ (k * k + c * k + c * b + m * r + d * e) * e0 ^ N *
        (1 - (1 - 1 / 2 : ℝ) ^ (ω a).card / 2) ^ N := by
    intro Y hYT
    obtain ⟨hY1, hY2, hY3⟩ : Y ⊆ ω a ∪ ω a' ∧ Y.card = (ω a).card ∧ 1 ≤ (ω a \ Y).card := by
      obtain ⟨h1, h2⟩ := mem_filter.1 hYT
      exact ⟨(mem_powersetCard.1 h1).1, (mem_powersetCard.1 h1).2, h2.1⟩
    have hYU : Y ⊆ s062U ω := hY1.trans (union_subset (s062_sub_U ω a) (s062_sub_U ω a'))
    have hYd : ∀ rr, rr ≠ rX → (s104rq rr).2 = true → Disjoint (ω (s104rq rr).1) Y :=
      fun rr hr ho => by
        obtain ⟨h1, h2⟩ := hY rr hr ho
        exact (disjoint_union_right.2 ⟨(s062_mem_cfg.1 hω).2 _ _ h1,
          (s062_mem_cfg.1 hω).2 _ _ h2⟩).mono_right hY1
    have hj : 1 ≤ (Y \ ω a).card := by
      have e1 := card_sdiff_add_card_inter Y (ω a)
      have e2 := card_sdiff_add_card_inter (ω a) Y
      rw [inter_comm (ω a) Y] at e2
      omega
    have h := s104_pr_kill_out hp0 hp1 hmb hdr hω hrX hYU hY2 hYd
    refine h.trans ?_
    rw [mul_assoc, mul_pow]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ _)
      (pow_nonneg he0 _)) hq
    · have h1 : (1 - 1 / 2 : ℝ) ^ (ω a).card ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h2 : 0 ≤ (1 - 1 / 2 : ℝ) ^ (Y \ ω a).card := by positivity
      have h3 : 0 ≤ (1 - 1 / 2 : ℝ) ^ (ω a).card := by positivity
      nlinarith
    · have h2 : (1 - 1 / 2 : ℝ) ^ (Y \ ω a).card ≤ 1 / 2 := by
        calc (1 - 1 / 2 : ℝ) ^ (Y \ ω a).card ≤ (1 - 1 / 2) ^ 1 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
          _ = 1 / 2 := by norm_num
      have h3 : 0 ≤ (1 - 1 / 2 : ℝ) ^ (ω a).card := by positivity
      nlinarith
  calc pr (1 / 2) (fun x => s104G ω x ∧ ∃ Y ∈ T, ∀ v ∉ s062U ω, ∃ w ∈ Y, x (v, w) = true)
      ≤ pr (1 / 2) (fun x => ∃ Y ∈ T, s104G ω x ∧ ∀ v ∉ s062U ω, ∃ w ∈ Y, x (v, w) = true) :=
        pr_mono hp0 hp1 fun x ⟨hg, Y, hY, h⟩ => ⟨Y, hY, hg, h⟩
    _ ≤ ∑ Y ∈ T, pr (1 / 2) (fun x => s104G ω x ∧ ∀ v ∉ s062U ω, ∃ w ∈ Y, x (v, w) = true) :=
        pr_exists_le hp0 hp1 _ _
    _ ≤ ∑ Y ∈ T, (1 - 1 / 2) ^ (k * k + c * k + c * b + m * r + d * e) * e0 ^ N *
        (1 - (1 - 1 / 2 : ℝ) ^ (ω a).card / 2) ^ N := Finset.sum_le_sum hterm
    _ = (T.card : ℝ) * ((1 - 1 / 2) ^ (k * k + c * k + c * b + m * r + d * e) * e0 ^ N *
        (1 - (1 - 1 / 2 : ℝ) ^ (ω a).card / 2) ^ N) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (m₀ * ((ω a ∪ ω a').card : ℝ) ^ (2 * m₀)) *
        ((1 - 1 / 2) ^ (k * k + c * k + c * b + m * r + d * e) * e0 ^ N *
        (1 - (1 - 1 / 2 : ℝ) ^ (ω a).card / 2) ^ N) := by
        refine mul_le_mul_of_nonneg_right (s104_count_near_le subset_union_left hB m₀) ?_
        have : 0 ≤ 1 - (1 - 1 / 2 : ℝ) ^ (ω a).card / 2 := by
          have h1 : (1 - 1 / 2 : ℝ) ^ (ω a).card ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          linarith
        positivity
    _ = _ := by ring

/-- **The exclusion `N4`**: far sets `P'` with a `j₀`-set `J ⊆ R` receiving no arrow from `P'`. -/
theorem s104_kill_far (hmb : m ≤ b) (hdr : d ≤ r)
    (hω : ω ∈ s062Cfg n (s104sz k c m b d r e)) (m₀ j₀ : ℕ) :
    pr (1 / 2) (fun x => s104G ω x ∧ ∃ P' ∈ (powersetCard (ω 2).card (ω 2 ∪ ω 3)).filter
        (fun P' => m₀ < (ω 2 \ P').card), ∃ J ∈ powersetCard j₀ (ω 4 ∪ ω 5),
        ∀ w ∈ P', ∀ u ∈ J, x (w, u) = false) ≤
      (1 - 1 / 2) ^ (k * k + c * k + c * b + m * r + d * e) *
        s062e0 (1 - 1 / 2) (s104sz k c m b d r e) s104rq ^ (n - (k + c + b + r + e)) *
        s104K4 b m r m₀ j₀ := by
  classical
  set T := (powersetCard (ω 2).card (ω 2 ∪ ω 3)).filter (fun P' => m₀ < (ω 2 \ P').card)
  set C0 := (1 - 1 / 2 : ℝ) ^ (k * k + c * k + c * b + m * r + d * e) *
    s062e0 (1 - 1 / 2) (s104sz k c m b d r e) s104rq ^ (n - (k + c + b + r + e))
  have hC0 : 0 ≤ C0 := mul_nonneg (by positivity)
    (pow_nonneg (s062e0_nonneg (by norm_num) (by norm_num) _ _) _)
  have hp0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hc := s104_card hω
  have hB : (ω 2 ∪ ω 3).card = b := by
    rw [card_union_of_disjoint ((s062_mem_cfg.1 hω).2 2 3 (by decide)), hc, hc]
    simp [s104sz]; omega
  have hR : (ω 4 ∪ ω 5).card = r := by
    rw [card_union_of_disjoint ((s062_mem_cfg.1 hω).2 4 5 (by decide)), hc, hc]
    simp [s104sz]; omega
  have hm : (ω 2).card = m := hc 2
  -- one pair
  have hterm : ∀ P' ∈ T, ∀ J ∈ powersetCard j₀ (ω 4 ∪ ω 5),
      pr (1 / 2) (fun x => s104G ω x ∧ ∀ w ∈ P', ∀ u ∈ J, x (w, u) = false) ≤
        C0 * (1 - 1 / 2 : ℝ) ^ ((ω 2 \ P').card * j₀) := by
    intro P' hP' J hJ
    obtain ⟨h1, -⟩ := mem_filter.1 hP'
    obtain ⟨hP'B, hP'c⟩ := mem_powersetCard.1 h1
    obtain ⟨hJR, hJc⟩ := mem_powersetCard.1 hJ
    have hsub : P' \ ω 2 ⊆ ω 3 := fun w hw => by
      obtain ⟨hw1, hw2⟩ := mem_sdiff.1 hw
      rcases mem_union.1 (hP'B hw1) with h | h
      · exact absurd h hw2
      · exact h
    have hK : (P' \ ω 2) ×ˢ J ⊆ s062U ω ×ˢ s062U ω := product_subset_product
      (hsub.trans (s062_sub_U ω 3)) (hJR.trans (union_subset (s062_sub_U ω 4) (s062_sub_U ω 5)))
    have hKA : Disjoint ((P' \ ω 2) ×ˢ J) (s104A ω) := by
      rw [Finset.disjoint_left]
      rintro ⟨u, w⟩ h hA
      have hu : u ∈ ω 3 := hsub (mem_product.1 h).1
      rcases s104_mem_A.1 hA with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
      · exact s104_dj hω (show (3 : Fin 7) ≠ 0 by decide) hu h1
      · exact s104_dj hω (show (3 : Fin 7) ≠ 1 by decide) hu h1
      · exact s104_dj hω (show (3 : Fin 7) ≠ 1 by decide) hu h1
      · exact s104_dj hω (show (3 : Fin 7) ≠ 2 by decide) hu h1
      · exact s104_dj hω (show (3 : Fin 7) ≠ 4 by decide) hu h1
    have hcard : ((P' \ ω 2) ×ˢ J).card = (ω 2 \ P').card * j₀ := by
      rw [card_product, hJc]
      have e1 := card_sdiff_add_card_inter P' (ω 2)
      have e2 := card_sdiff_add_card_inter (ω 2) P'
      rw [inter_comm (ω 2) P'] at e2
      congr 1
      omega
    have h := s104_pr_kill_abs hp0 hp1 hmb hdr hω hK hKA
    rw [hcard] at h
    refine le_trans (pr_mono hp0 hp1 fun x ⟨hg, hx⟩ => ⟨hg, fun i hi => ?_⟩) h
    obtain ⟨u, w⟩ := i
    obtain ⟨hu, hw⟩ := mem_product.1 hi
    exact hx u (mem_sdiff.1 hu).1 w hw
  -- the sum
  have hF : ∀ j, 0 ≤ C0 * (1 - 1 / 2 : ℝ) ^ (j * j₀) := fun j => by positivity
  calc _ ≤ pr (1 / 2) (fun x => ∃ P' ∈ T, ∃ J ∈ powersetCard j₀ (ω 4 ∪ ω 5),
          s104G ω x ∧ ∀ w ∈ P', ∀ u ∈ J, x (w, u) = false) :=
        pr_mono hp0 hp1 fun x ⟨hg, P', hP', J, hJ, h⟩ => ⟨P', hP', J, hJ, hg, h⟩
    _ ≤ ∑ P' ∈ T, ∑ J ∈ powersetCard j₀ (ω 4 ∪ ω 5),
          pr (1 / 2) (fun x => s104G ω x ∧ ∀ w ∈ P', ∀ u ∈ J, x (w, u) = false) :=
        (pr_exists_le hp0 hp1 _ _).trans (Finset.sum_le_sum fun P' _ => pr_exists_le hp0 hp1 _ _)
    _ ≤ ∑ P' ∈ T, ∑ J ∈ powersetCard j₀ (ω 4 ∪ ω 5),
          C0 * (1 - 1 / 2 : ℝ) ^ ((ω 2 \ P').card * j₀) :=
        Finset.sum_le_sum fun P' hP' => Finset.sum_le_sum fun J hJ => hterm P' hP' J hJ
    _ = ∑ P' ∈ T, (r.choose j₀ : ℝ) * (C0 * (1 - 1 / 2 : ℝ) ^ ((ω 2 \ P').card * j₀)) := by
        refine Finset.sum_congr rfl fun P' _ => ?_
        rw [sum_const, card_powersetCard, hR, nsmul_eq_mul]
    _ = ∑ j ∈ Ioc m₀ m, ∑ P' ∈ T.filter (fun P' => (ω 2 \ P').card = j),
          (r.choose j₀ : ℝ) * (C0 * (1 - 1 / 2 : ℝ) ^ (j * j₀)) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun P' => (ω 2 \ P').card)
          (t := Ioc m₀ m)]
        · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun P' hP' => ?_
          rw [(mem_filter.1 hP').2]
        · intro P' hP'
          refine mem_Ioc.2 ⟨(mem_filter.1 hP').2, ?_⟩
          rw [← hm]; exact card_le_card sdiff_subset
    _ ≤ ∑ j ∈ Ioc m₀ m, (b : ℝ) ^ (2 * j) *
          ((r.choose j₀ : ℝ) * (C0 * (1 - 1 / 2 : ℝ) ^ (j * j₀))) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by positivity) (hF j))
        have hcn := s104_count_near (P := ω 2) (B := ω 2 ∪ ω 3) subset_union_left j
        rw [hB] at hcn
        refine le_trans ?_ hcn
        exact_mod_cast card_le_card fun P' hP' => by
          obtain ⟨h1, h2⟩ := mem_filter.1 hP'
          exact mem_filter.2 ⟨(mem_filter.1 h1).1, h2⟩
    _ ≤ ∑ j ∈ Ioc m₀ m, (b : ℝ) ^ (2 * j) *
          ((r : ℝ) ^ j₀ * (C0 * (1 - 1 / 2 : ℝ) ^ (j * j₀))) := by
        refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right ?_ (hF j)) (by positivity)
        exact_mod_cast Nat.choose_le_pow r j₀
    _ = C0 * s104K4 b m r m₀ j₀ := by
        rw [s104K4, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring

/-- **The exclusion `N1`**: independent `k`-sets meeting `S` in `k - 4` to `k - 1` points. -/
theorem s104_kill_N1 (hmb : m ≤ b) (hdr : d ≤ r)
    (hω : ω ∈ s062Cfg n (s104sz k c m b d r e))
    (he0 : 0 < s062e0 (1 - 1 / 2) (s104sz k c m b d r e) s104rq)
    (htn : 2 * (k + c + b + r + e) ≤ n) :
    pr (1 / 2) (fun x => s104G ω x ∧ ¬ s104N1 4 (ω 0) x) ≤
      (1 - 1 / 2) ^ (k * k + c * k + c * b + m * r + d * e) *
        s062e0 (1 - 1 / 2) (s104sz k c m b d r e) s104rq ^ (n - (k + c + b + r + e)) *
        s104K1 n k (k + c + b + r + e) (s062e0 (1 - 1 / 2) (s104sz k c m b d r e) s104rq) := by
  classical
  have hp0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set D := s143Restr (s104Data0 n k c m b d r e) ω ω
  have hD : D.Valid := s143_restr_valid (s104_val0 hmb hdr) (Or.inr rfl)
  have hDs : D.s = s104sz k c m b d r e := rfl
  have hDa : D.a0 = 0 := rfl
  have hk : (ω 0).card = k := s104_card hω 0
  have hsum := s104_sum_sz (k := k) (c := c) (e := e) hmb hdr
  have hclose : ∀ i, ∑ S' ∈ (powersetCard k (univ : Finset (Fin n))).filter
      (fun S' => (ω 0 ∩ S').card = i), pr (1 / 2) (fun x => s104G ω x ∧ Ind S' x) ≤
      (1 - 1 / 2) ^ (k * k + c * k + c * b + m * r + d * e) *
        s062e0 (1 - 1 / 2) (s104sz k c m b d r e) s104rq ^ (n - (k + c + b + r + e)) *
        ((k.choose i : ℝ) * (((((k + c + b + r + e : ℕ) : ℝ) * (1 - 1 / 2) ^ i +
          n * (1 - 1 / 2) ^ (2 * i)) / s062e0 (1 - 1 / 2) (s104sz k c m b d r e) s104rq) ^
            (k - i) / (k - i).factorial)) := by
    intro i
    have h := s062_close_sum (p := 1 / 2) D hD (by norm_num) (by norm_num) (ω := ω) hω
      (s104_card_A hmb hdr hω) he0 (by rw [hDs, hsum]; exact htn) i
    rw [Finset.sum_congr rfl fun S' _ => s143_pr_restr1 _ ω S'] at h
    rw [hDs, hDa, hsum] at h
    exact h
  have hp0' : (0 : ℝ) ≤ 1 / 2 := hp0
  calc pr (1 / 2) (fun x => s104G ω x ∧ ¬ s104N1 4 (ω 0) x)
      ≤ pr (1 / 2) (fun x => ∃ i ∈ Ico (k - 4) k, ∃ S' ∈ (powersetCard k
          (univ : Finset (Fin n))).filter (fun S' => (ω 0 ∩ S').card = i),
          s104G ω x ∧ Ind S' x) := by
        refine pr_mono hp0 hp1 fun x ⟨hg, hn⟩ => ?_
        simp only [s104N1, not_forall, not_not, exists_prop] at hn
        obtain ⟨S', hS', h1, h2, h3⟩ := hn
        rw [hk] at hS' h1 h2
        exact ⟨_, mem_Ico.2 ⟨h1, h2⟩, S', mem_filter.2 ⟨hS', rfl⟩, hg, h3⟩
    _ ≤ ∑ i ∈ Ico (k - 4) k, ∑ S' ∈ (powersetCard k (univ : Finset (Fin n))).filter
          (fun S' => (ω 0 ∩ S').card = i), pr (1 / 2) (fun x => s104G ω x ∧ Ind S' x) :=
        (pr_exists_le hp0 hp1 _ _).trans (Finset.sum_le_sum fun i _ => pr_exists_le hp0 hp1 _ _)
    _ ≤ _ := by
        refine (Finset.sum_le_sum fun i _ => hclose i).trans_eq ?_
        rw [s104K1, Finset.mul_sum]

/-- A union bound with five events. -/
lemma s104_union5 (G A0 A1 A2 A3 A4 : (Fin n × Fin n → Bool) → Prop)
    (h : ∀ x, G x → A0 x ∨ A1 x ∨ A2 x ∨ A3 x ∨ A4 x) :
    pr (1 / 2) G ≤ pr (1 / 2) A0 + pr (1 / 2) A1 + pr (1 / 2) A2 + pr (1 / 2) A3 +
      pr (1 / 2) A4 := by
  have hp0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have h0 := pr_mono hp0 hp1 h
  have e1 := pr_or_le hp0 hp1 A0 (fun x => A1 x ∨ A2 x ∨ A3 x ∨ A4 x)
  have e2 := pr_or_le hp0 hp1 A1 (fun x => A2 x ∨ A3 x ∨ A4 x)
  have e3 := pr_or_le hp0 hp1 A2 (fun x => A3 x ∨ A4 x)
  have e4 := pr_or_le hp0 hp1 A3 A4
  linarith

/-- **The good event of one configuration from below**: `Pr(Good_ω) ≥ q^α e₀^{n-t} ι`. -/
theorem s104_pr_good_ge (hmb : m ≤ b) (hdr : d ≤ r)
    (hω : ω ∈ s062Cfg n (s104sz k c m b d r e))
    (he0 : 0 < s062e0 (1 - 1 / 2) (s104sz k c m b d r e) s104rq)
    (htn : 2 * (k + c + b + r + e) ≤ n) (hb : 1 ≤ b) (hr : 1 ≤ r) {ε : ℝ}
    (hε : ∀ rr, (1 - 1 / 2 : ℝ) ^ s104sz k c m b d r e (s104rq rr).1 ≤ ε) (m₀ j₀ : ℕ) :
    (1 - 1 / 2) ^ (k * k + c * k + c * b + m * r + d * e) *
        s062e0 (1 - 1 / 2) (s104sz k c m b d r e) s104rq ^ (n - (k + c + b + r + e)) *
        s104Iota n k c m b d r e m₀ j₀ ε ≤ pr (1 / 2) (s104Good m₀ j₀ ω) := by
  classical
  have hp0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hc := s104_card hω
  have hB : (ω 2 ∪ ω 3).card = b := by
    rw [card_union_of_disjoint ((s062_mem_cfg.1 hω).2 2 3 (by decide)), hc, hc]
    simp [s104sz]; omega
  have hR : (ω 4 ∪ ω 5).card = r := by
    rw [card_union_of_disjoint ((s062_mem_cfg.1 hω).2 4 5 (by decide)), hc, hc]
    simp [s104sz]; omega
  have hm : (ω 2).card = m := hc 2
  have hd : (ω 4).card = d := hc 4
  -- the four exclusions
  have h1 := s104_kill_N1 hmb hdr hω he0 htn
  have h2 := s104_kill_near hmb hdr hω (a := 2) (a' := 3) (rX := 3) rfl (by decide) (by decide)
    (by rw [hB]; exact hb) m₀
  have h3 := s104_kill_near hmb hdr hω (a := 4) (a' := 5) (rX := 5) rfl (by decide) (by decide)
    (by rw [hR]; exact hr) m₀
  have h4 := s104_kill_far hmb hdr hω m₀ j₀
  replace h2 := h2.trans_eq (by rw [hB, hm])
  replace h3 := h3.trans_eq (by rw [hR, hd])
  have hG := s104_pr_G_ge hp0 hp1 hmb hdr hω hε
  set C0 := (1 - 1 / 2 : ℝ) ^ (k * k + c * k + c * b + m * r + d * e) *
    s062e0 (1 - 1 / 2) (s104sz k c m b d r e) s104rq ^ (n - (k + c + b + r + e))
  -- the union
  have hU : pr (1 / 2) (s104G ω) ≤ pr (1 / 2) (s104Good m₀ j₀ ω) +
      pr (1 / 2) (fun x => s104G ω x ∧ ¬ s104N1 4 (ω 0) x) +
      pr (1 / 2) (fun x => s104G ω x ∧ ∃ Y ∈ (powersetCard (ω 2).card (ω 2 ∪ ω 3)).filter
        (fun Y => 1 ≤ (ω 2 \ Y).card ∧ (ω 2 \ Y).card ≤ m₀),
        ∀ v ∉ s062U ω, ∃ w ∈ Y, x (v, w) = true) +
      pr (1 / 2) (fun x => s104G ω x ∧ ∃ Y ∈ (powersetCard (ω 4).card (ω 4 ∪ ω 5)).filter
        (fun Y => 1 ≤ (ω 4 \ Y).card ∧ (ω 4 \ Y).card ≤ m₀),
        ∀ v ∉ s062U ω, ∃ w ∈ Y, x (v, w) = true) +
      pr (1 / 2) (fun x => s104G ω x ∧ ∃ P' ∈ (powersetCard (ω 2).card (ω 2 ∪ ω 3)).filter
        (fun P' => m₀ < (ω 2 \ P').card), ∃ J ∈ powersetCard j₀ (ω 4 ∪ ω 5),
        ∀ w ∈ P', ∀ u ∈ J, x (w, u) = false) := by
    refine s104_union5 _ _ _ _ _ _ fun x hg => ?_
    by_cases n1 : s104N1 4 (ω 0) x
    swap; · exact Or.inr (Or.inl ⟨hg, n1⟩)
    by_cases n2 : s104N2 m₀ ω x
    swap
    · refine Or.inr (Or.inr (Or.inl ⟨hg, ?_⟩))
      simp only [s104N2, not_forall, exists_prop] at n2
      obtain ⟨Y, hY, h1, h2, h3⟩ := n2
      refine ⟨Y, mem_filter.2 ⟨hY, h1, h2⟩, fun v hv => ?_⟩
      by_contra hc'
      push Not at hc'
      exact h3 ⟨v, hv, fun w hw => by simpa using hc' w hw⟩
    by_cases n3 : s104N3 m₀ ω x
    swap
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hg, ?_⟩)))
      simp only [s104N3, not_forall, exists_prop] at n3
      obtain ⟨Y, hY, h1, h2, h3⟩ := n3
      refine ⟨Y, mem_filter.2 ⟨hY, h1, h2⟩, fun v hv => ?_⟩
      by_contra hc'
      push Not at hc'
      exact h3 ⟨v, hv, fun w hw => by simpa using hc' w hw⟩
    by_cases n4 : s104N4 m₀ j₀ ω x
    · exact Or.inl ⟨hg, n1, n2, n3, n4⟩
    · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨hg, ?_⟩)))
      simp only [s104N4, not_forall, exists_prop] at n4
      obtain ⟨P', hP', h1, J, hJ, h3⟩ := n4
      refine ⟨P', mem_filter.2 ⟨hP', h1⟩, J, hJ, fun w hw u hu => ?_⟩
      by_contra hc'
      exact h3 (Or.inr ⟨w, hw, u, hu, by simpa using hc'⟩)
  have hI : C0 * s104Iota n k c m b d r e m₀ j₀ ε = C0 * (1 - 8 * (k + c + b + r + e : ℕ) * ε) -
      C0 * s104K1 n k (k + c + b + r + e) (s062e0 (1 - 1 / 2) (s104sz k c m b d r e) s104rq) -
      C0 * s104K2 (n - (k + c + b + r + e)) b m m₀ -
      C0 * s104K2 (n - (k + c + b + r + e)) r d m₀ - C0 * s104K4 b m r m₀ j₀ := by
    unfold s104Iota; ring
  have e2 : C0 * s104K2 (n - (k + c + b + r + e)) b m m₀ = C0 * (m₀ * (b : ℝ) ^ (2 * m₀) *
      (1 - (1 - 1 / 2 : ℝ) ^ m / 2) ^ (n - (k + c + b + r + e))) := rfl
  have e3 : C0 * s104K2 (n - (k + c + b + r + e)) r d m₀ = C0 * (m₀ * (r : ℝ) ^ (2 * m₀) *
      (1 - (1 - 1 / 2 : ℝ) ^ d / 2) ^ (n - (k + c + b + r + e))) := rfl
  linarith

end Modal.S104
