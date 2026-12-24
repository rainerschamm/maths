import Maths.Random.S132Ev
import Maths.Random.S141Size

/-!
# S141, part 3: the event of step 3

`s141Ev q s M x`: for all disjoint sets `Q, S` of sizes `q, s`, every point `u` and every
pattern `(a₁, a₂) ≠ (false, false)`, `u` has more than `M` successors `v ∉ Q ∪ S` that send an
arrow into `Q` iff `a₁` and one into `S` iff `a₂`. With `M = |R|` one of them lies outside the
configuration: a point of `P₁` (pattern `(false, true)`: no arrow into `Q`), of `P₂`
(`(true, false)`) or of `A` (`(true, true)`).

For fixed `Q, S, u, a₁, a₂` the events for different `v` read the disjoint sets of arrows
`{v} × (Q ∪ S) ∪ {(u, v)}` and have probability at least `2^{-(s+2)}` when `1 ≤ q ≤ s`
(`s141_one_ge`), so the union bound (`s141_pr_notEv_le`) gives
`Pr(¬ Ev) ≤ 4 n^{q+s+1+M} (1 - 2^{-(s+2)})^{n-q-s-M}`, which tends to `0` for the sizes of
Theorem 141 (`s141_notEv_tendsto`), as `n 2^{-s} ≥ n^{0.4}/2`. This replaces the book's Chernoff
bound given `G_ω`; the event is about `x` alone.
-/

namespace Modal.Random

open Finset Filter Topology Modal.S045

variable {n : ℕ}

/-- The pattern of `v`: an arrow into `Q` iff `a₁`, one into `S` iff `a₂`. -/
def s141Ok (x : Fin n × Fin n → Bool) (Q S : Finset (Fin n)) (a₁ a₂ : Bool) (v : Fin n) : Prop :=
  ((∀ w ∈ Q, x (v, w) = false) ↔ a₁ = false) ∧ ((∀ w ∈ S, x (v, w) = false) ↔ a₂ = false)

instance (x : Fin n × Fin n → Bool) (Q S : Finset (Fin n)) (a₁ a₂ : Bool) :
    DecidablePred (s141Ok x Q S a₁ a₂) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- The event of step 3. -/
def s141Ev (q s M : ℕ) (x : Fin n × Fin n → Bool) : Prop :=
  ∀ Q S : Finset (Fin n), Q.card = q → S.card = s → Disjoint Q S → ∀ u : Fin n,
    ∀ a₁ a₂ : Bool, (a₁ || a₂) = true →
      M < ((univ \ (Q ∪ S)).filter fun v => s141Ok x Q S a₁ a₂ v ∧ x (u, v) = true).card

/-- `Pr(the pattern bit of one set) ≥ 2^{-k}`, and `≥ 1/2` for `a = true`. -/
lemma s141_pr_bit {T : Finset (Fin n)} {k : ℕ} (hT : T.card = k) (hk : 1 ≤ k) (v : Fin n)
    (a : Bool) :
    (if a then 1 / 2 else (1 / 2 : ℝ) ^ k) ≤
      pr (1 / 2) (fun x : Fin n × Fin n → Bool => (∀ w ∈ T, x (v, w) = false) ↔ a = false) := by
  rw [← s132_pr_A2, hT]
  cases a
  · simp
  · simp only [ite_true]
    have h2 : (2 : ℝ) ≤ 2 ^ k := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
    rw [mul_sub, mul_one, ← mul_pow, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_pow]
    have : (1 / 2 : ℝ) ^ k ≤ 1 / 2 := by
      calc (1 / 2 : ℝ) ^ k ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
        _ = 1 / 2 := by norm_num
    linarith

/-- **One successor**: probability at least `2^{-(s+2)}`. -/
lemma s141_one_ge {Q S : Finset (Fin n)} {q s : ℕ} (hQ : Q.card = q) (hS : S.card = s)
    (hd : Disjoint Q S) (hq : 1 ≤ q) (hqs : q ≤ s) (u v : Fin n) (hv : v ∉ Q ∪ S)
    (a₁ a₂ : Bool) (ha : (a₁ || a₂) = true) :
    (1 / 2 : ℝ) ^ (s + 2) ≤
      pr (1 / 2) (fun x : Fin n × Fin n → Bool => s141Ok x Q S a₁ a₂ v ∧ x (u, v) = true) := by
  classical
  have hs : 1 ≤ s := hq.trans hqs
  have hX : pr (1 / 2) (fun x : Fin n × Fin n → Bool => x (u, v) = true) = 1 / 2 := by
    have := pr_someTrue (p := 1 / 2) ({(u, v)} : Finset (Fin n × Fin n))
    rw [card_singleton, pow_one] at this
    rw [show (1 - (1 - 1 / 2) : ℝ) = 1 / 2 by norm_num] at this
    exact (pr_congr fun x => by simp).trans this
  have hdepX : DependsOn (fun x : Fin n × Fin n → Bool => x (u, v) = true)
      ↑({(u, v)} : Finset (Fin n × Fin n)) := fun x x' h => by
    dsimp only; rw [h (u, v) (by simp)]
  have hdQS : Disjoint (↑({v} ×ˢ Q) : Set (Fin n × Fin n)) ↑({v} ×ˢ S) := by
    rw [Finset.disjoint_coe, Finset.disjoint_left]
    rintro ⟨a', b'⟩ h1 h2
    simp only [mem_product, mem_singleton] at h1 h2
    exact Finset.disjoint_left.1 hd h1.2 h2.2
  have hd2 : Disjoint (↑({v} ×ˢ Q ∪ {v} ×ˢ S) : Set (Fin n × Fin n))
      ↑({(u, v)} : Finset (Fin n × Fin n)) := by
    rw [Finset.disjoint_coe, Finset.disjoint_left]
    rintro ⟨a', b'⟩ h1 h2
    simp only [mem_union, mem_product, mem_singleton, Prod.mk.injEq] at h1 h2
    obtain ⟨rfl, rfl⟩ := h2
    rcases h1 with ⟨-, h⟩ | ⟨-, h⟩
    · exact hv (mem_union_left _ h)
    · exact hv (mem_union_right _ h)
  have e12 := pr_and (p := 1 / 2) (s132_dep_A2 Q v a₁) (s132_dep_A2 S v a₂) hdQS
  have hdep12 := (s132_dep_A2 Q v a₁).and (s132_dep_A2 S v a₂)
  have e := pr_and (p := 1 / 2) hdep12 hdepX (by rw [← Finset.coe_union]; exact hd2)
  have hcongr : pr (1 / 2) (fun x : Fin n × Fin n → Bool => s141Ok x Q S a₁ a₂ v ∧
      x (u, v) = true) = pr (1 / 2) (fun x => (((∀ w ∈ Q, x (v, w) = false) ↔ a₁ = false) ∧
        ((∀ w ∈ S, x (v, w) = false) ↔ a₂ = false)) ∧ x (u, v) = true) :=
    pr_congr fun x => Iff.rfl
  rw [hcongr, e, e12, hX]
  have b1 := s141_pr_bit hQ hq v a₁
  have b2 := s141_pr_bit hS hs v a₂
  have hq0 : (0 : ℝ) ≤ (1 / 2) ^ q := by positivity
  have hs0 : (0 : ℝ) ≤ (1 / 2) ^ s := by positivity
  have hqs' : (1 / 2 : ℝ) ^ s ≤ (1 / 2) ^ q := pow_le_pow_of_le_one (by norm_num) (by norm_num) hqs
  have hs1 : (1 / 2 : ℝ) ^ s ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ s ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hs
      _ = 1 / 2 := by norm_num
  have e2 : (1 / 2 : ℝ) ^ (s + 2) = (1 / 2) ^ s * (1 / 4) := by rw [pow_add]; norm_num
  rw [e2]
  have p1 := pr_nonneg (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    (fun x : Fin n × Fin n → Bool => (∀ w ∈ Q, x (v, w) = false) ↔ a₁ = false)
  have p2 := pr_nonneg (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    (fun x : Fin n × Fin n → Bool => (∀ w ∈ S, x (v, w) = false) ↔ a₂ = false)
  cases a₁ <;> cases a₂ <;> simp only [Bool.or_false, Bool.or_true,
    ite_true, ite_false, Bool.false_eq_true] at ha b1 b2 ⊢
  · nlinarith
  · nlinarith
  · nlinarith

/-- One `Q, S, u, a₁, a₂`. -/
lemma s141_one_T {q s M : ℕ} (hq : 1 ≤ q) (hqs : q ≤ s) (hM : M + q + s ≤ n)
    {Q S : Finset (Fin n)} (hQ : Q.card = q) (hS : S.card = s) (hd : Disjoint Q S) (u : Fin n)
    (a₁ a₂ : Bool) (ha : (a₁ || a₂) = true) :
    pr (1 / 2) (fun x => ((univ \ (Q ∪ S)).filter fun v =>
      s141Ok x Q S a₁ a₂ v ∧ x (u, v) = true).card ≤ M) ≤
      (n : ℝ) ^ M * (1 - (1 / 2 : ℝ) ^ (s + 2)) ^ (n - q - s - M) := by
  classical
  set ρ := 1 - (1 / 2 : ℝ) ^ (s + 2) with hρ
  have hρ0 : 0 ≤ ρ := by
    have : (1 / 2 : ℝ) ^ (s + 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hρ1 : ρ ≤ 1 := by
    have : 0 ≤ (1 / 2 : ℝ) ^ (s + 2) := by positivity
    linarith
  set V := univ \ (Q ∪ S)
  have hV : ∀ v ∈ V, v ∉ Q ∪ S := fun v hv => (mem_sdiff.1 hv).2
  set B : Fin n → (Fin n × Fin n → Bool) → Prop :=
    fun v x => s141Ok x Q S a₁ a₂ v ∧ x (u, v) = true
  set K : Fin n → Set (Fin n × Fin n) := fun v => ↑({v} ×ˢ (Q ∪ S) ∪ {(u, v)})
  have hdep : ∀ v ∈ V, DependsOn (B v) (K v) := by
    intro v _ x x' h
    simp only [B, s141Ok]
    have h1 : (∀ w ∈ Q, x (v, w) = false) ↔ (∀ w ∈ Q, x' (v, w) = false) :=
      forall₂_congr fun w hw => by rw [h (v, w) (by simp [K, hw])]
    have h2 : (∀ w ∈ S, x (v, w) = false) ↔ (∀ w ∈ S, x' (v, w) = false) :=
      forall₂_congr fun w hw => by rw [h (v, w) (by simp [K, hw])]
    rw [h1, h2, h (u, v) (by simp [K])]
  have hdisj : ∀ v ∈ V, ∀ v' ∈ V, v ≠ v' → Disjoint (K v) (K v') := by
    intro v hv v' hv' hvv
    have hv1 := hV v hv
    have hv1' := hV v' hv'
    rw [Finset.disjoint_coe, Finset.disjoint_left]
    rintro ⟨a', b'⟩ h1 h2
    simp only [mem_union, mem_product, mem_singleton, Prod.mk.injEq] at h1 h2
    rcases h1 with ⟨e1, f1⟩ | ⟨e1, f1⟩ <;> rcases h2 with ⟨e2, f2⟩ | ⟨e2, f2⟩
    · exact hvv (e1.symm.trans e2)
    · exact hv1' (f2 ▸ mem_union.2 f1)
    · exact hv1 (f1 ▸ mem_union.2 f2)
    · exact hvv (f1.symm.trans f2)
  have hρv : ∀ v ∈ V, pr (1 / 2) (fun x => ¬ B v x) ≤ ρ := by
    intro v hv
    have h := s141_one_ge hQ hS hd hq hqs u v (hV v hv) a₁ a₂ ha
    have h2 := pr_add_not (p := 1 / 2) (B v)
    simp only [B] at h2 ⊢
    rw [hρ]; linarith
  have hfew := s062_pr_few_le (by norm_num) (by norm_num) V B K hdep hdisj hρ0 hρv M
  set N := V.card with hN
  have hNn : N ≤ n := by
    calc N ≤ (univ : Finset (Fin n)).card := card_le_card (subset_univ _)
      _ = n := by simp
  have hNq : n - q - s ≤ N := by
    have h1 : (Q ∪ S).card ≤ q + s := by
      have := card_union_le Q S; rw [hQ, hS] at this; exact this
    have h2 := le_card_sdiff (Q ∪ S) (univ : Finset (Fin n))
    rw [card_univ, Fintype.card_fin] at h2
    simp only [hN, V]; omega
  have hmN : M ≤ N := by omega
  calc pr (1 / 2) (fun x => ((univ \ (Q ∪ S)).filter fun v =>
        s141Ok x Q S a₁ a₂ v ∧ x (u, v) = true).card ≤ M)
      = pr (1 / 2) (fun x => (V.filter fun v => B v x).card ≤ M) := rfl
    _ ≤ (N.choose (N - M) : ℝ) * ρ ^ (N - M) := by convert hfew
    _ ≤ (n : ℝ) ^ M * ρ ^ (n - q - s - M) := by
        refine mul_le_mul ?_ (pow_le_pow_of_le_one hρ0 hρ1 (by omega)) (by positivity)
          (by positivity)
        rw [Nat.choose_symm hmN]
        calc (N.choose M : ℝ) ≤ (N : ℝ) ^ M := by exact_mod_cast Nat.choose_le_pow N M
          _ ≤ (n : ℝ) ^ M := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hNn) M

/-- **The union bound for `¬ s141Ev`** at `p = 1/2`. -/
theorem s141_pr_notEv_le {q s M : ℕ} (hq : 1 ≤ q) (hqs : q ≤ s) (hM : M + q + s ≤ n) :
    pr (1 / 2) (fun x : Fin n × Fin n → Bool => ¬ s141Ev q s M x) ≤
      4 * (n : ℝ) ^ (q + s + 1 + M) * (1 - (1 / 2 : ℝ) ^ (s + 2)) ^ (n - q - s - M) := by
  classical
  set ρ := 1 - (1 / 2 : ℝ) ^ (s + 2) with hρ
  have hρ0 : 0 ≤ ρ := by
    have : (1 / 2 : ℝ) ^ (s + 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  set Ev1 : Finset (Fin n) → Finset (Fin n) → Fin n → Bool → Bool →
      (Fin n × Fin n → Bool) → Prop := fun Q S u a₁ a₂ x =>
    Disjoint Q S ∧ (a₁ || a₂) = true ∧ ((univ \ (Q ∪ S)).filter fun v =>
      s141Ok x Q S a₁ a₂ v ∧ x (u, v) = true).card ≤ M
  have hone : ∀ Q ∈ powersetCard q (univ : Finset (Fin n)),
      ∀ S ∈ powersetCard s (univ : Finset (Fin n)), ∀ u a₁ a₂,
      pr (1 / 2) (Ev1 Q S u a₁ a₂) ≤ (n : ℝ) ^ M * ρ ^ (n - q - s - M) := by
    intro Q hQ S hS u a₁ a₂
    have hQc := (mem_powersetCard.1 hQ).2
    have hSc := (mem_powersetCard.1 hS).2
    by_cases hc : Disjoint Q S ∧ (a₁ || a₂) = true
    · refine (pr_mono (by norm_num) (by norm_num) fun x hx => hx.2.2).trans ?_
      exact s141_one_T hq hqs hM hQc hSc hc.1 u a₁ a₂ hc.2
    · rw [pr_congr (B := fun _ => False) fun x => by simp only [Ev1]; tauto, pr_false]
      positivity
  have hsub : ∀ x : Fin n × Fin n → Bool, ¬ s141Ev q s M x →
      ∃ Q ∈ powersetCard q (univ : Finset (Fin n)), ∃ S ∈ powersetCard s (univ : Finset (Fin n)),
        ∃ u ∈ (univ : Finset (Fin n)), ∃ a₁ ∈ (univ : Finset Bool),
          ∃ a₂ ∈ (univ : Finset Bool), Ev1 Q S u a₁ a₂ x := by
    intro x hx
    simp only [s141Ev, not_forall, not_lt] at hx
    obtain ⟨Q, S, hQ, hS, hd, u, a₁, a₂, ha, h⟩ := hx
    exact ⟨Q, mem_powersetCard.2 ⟨subset_univ _, hQ⟩, S, mem_powersetCard.2 ⟨subset_univ _, hS⟩,
      u, mem_univ _, a₁, mem_univ _, a₂, mem_univ _, hd, ha, h⟩
  calc pr (1 / 2) (fun x : Fin n × Fin n → Bool => ¬ s141Ev q s M x)
      ≤ ∑ Q ∈ powersetCard q (univ : Finset (Fin n)), ∑ S ∈ powersetCard s (univ : Finset (Fin n)),
          ∑ u : Fin n, ∑ a₁ : Bool, ∑ a₂ : Bool, pr (1 / 2) (Ev1 Q S u a₁ a₂) := by
        refine (pr_mono (by norm_num) (by norm_num) hsub).trans ?_
        refine (pr_exists_le (by norm_num) (by norm_num) _ _).trans
          (Finset.sum_le_sum fun Q _ => ?_)
        refine (pr_exists_le (by norm_num) (by norm_num) _ _).trans
          (Finset.sum_le_sum fun S _ => ?_)
        refine (pr_exists_le (by norm_num) (by norm_num) _ _).trans
          (Finset.sum_le_sum fun u _ => ?_)
        refine (pr_exists_le (by norm_num) (by norm_num) _ _).trans
          (Finset.sum_le_sum fun a _ => ?_)
        exact pr_exists_le (by norm_num) (by norm_num) _ _
    _ ≤ ∑ _Q ∈ powersetCard q (univ : Finset (Fin n)),
          ∑ _S ∈ powersetCard s (univ : Finset (Fin n)), ∑ _u : Fin n, ∑ _a₁ : Bool,
            ∑ _a₂ : Bool, (n : ℝ) ^ M * ρ ^ (n - q - s - M) :=
        Finset.sum_le_sum fun Q hQ => Finset.sum_le_sum fun S hS => Finset.sum_le_sum
          fun u _ => Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hone Q hQ S hS u a b
    _ = (n.choose q : ℝ) * ((n.choose s : ℝ) * (n * (2 * (2 * ((n : ℝ) ^ M *
          ρ ^ (n - q - s - M)))))) := by
        simp [card_powersetCard]
    _ ≤ (n : ℝ) ^ q * ((n : ℝ) ^ s * (n * (2 * (2 * ((n : ℝ) ^ M *
          ρ ^ (n - q - s - M)))))) := by
        have h1 : (n.choose q : ℝ) ≤ (n : ℝ) ^ q := by exact_mod_cast Nat.choose_le_pow n q
        have h2 : (n.choose s : ℝ) ≤ (n : ℝ) ^ s := by exact_mod_cast Nat.choose_le_pow n s
        gcongr
    _ = _ := by ring

/-- **`Pr(¬ s141Ev) → 0`** for the sizes of Theorem 141 and `M = |R|`. -/
theorem s141_notEv_tendsto : Tendsto (fun n => pr (1 / 2)
    (fun x : Fin n × Fin n → Bool => ¬ s141Ev (s141q n) (s141s n) (s141r n) x))
    atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => 4 * Real.exp (-(s059L n ^ 2))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun L : ℝ => -(L ^ 2)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop two_ne_zero)
    have := ((Real.tendsto_exp_atBot.comp h1).comp s059_tendsto_L).const_mul 4
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => pr_nonneg (by norm_num) (by norm_num) _) ?_
  have e1 := s062_ev_small 2 (b := 2 / 5) (by norm_num) 64 (c := 1) one_pos
  have e2 := s062_ev_small 1 (b := 1) one_pos 8 (c := 1) one_pos
  filter_upwards [s141_sizes, s059_tendsto_L.eventually_ge_atTop 16, e1, e2,
    eventually_ge_atTop 1] with n hs hL16 h1 h2 hn
  obtain ⟨-, -, -, q1, q2, s1, s2, hq1, ht⟩ := hs
  set L := s059L n with hL
  set q := s141q n
  set s := s141s n
  set r := s141r n
  have h1' : 64 * (L ^ 2 * (2 : ℝ) ^ (-(2 / 5 * L))) ≤ 1 := h1
  have h2' : 8 * (L * (2 : ℝ) ^ (-L)) ≤ 1 := by simpa using h2
  have hL0 : 0 < L := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnL : (n : ℝ) = (2 : ℝ) ^ L := (s059_two_pow_L hn).symm
  have hinv : ((n : ℝ))⁻¹ = (2 : ℝ) ^ (-L) := s062_inv_n hn
  have htR : ((s141t n : ℕ) : ℝ) = (r : ℝ) + q + s := by
    simp only [s141t, r, q, s]; push_cast; ring
  have hqs : q ≤ s := by
    have : (q : ℝ) ≤ s := by linarith
    exact_mod_cast this
  -- `8 L ≤ n`
  have hLn : 8 * L ≤ n := by
    have e : 8 * L = 8 * (L * (2 : ℝ) ^ (-L)) * n := by rw [← hinv]; field_simp
    rw [e]; nlinarith
  have hM : r + q + s ≤ n := by
    have : ((r + q + s : ℕ) : ℝ) ≤ n := by push_cast; linarith
    exact_mod_cast this
  refine (s141_pr_notEv_le (M := r) hq1 hqs (by omega)).trans ?_
  have hwN : (n : ℝ) / 2 ≤ ((n - q - s - r : ℕ) : ℝ) := by
    have hle : r + q + s ≤ n := hM
    rw [show n - q - s - r = n - (r + q + s) by omega, Nat.cast_sub hle]
    push_cast; linarith
  -- `2^{-(s+2)} ≥ 2^{-(3L/5 + 3)}`
  have hxq : (2 : ℝ) ^ (-(3 / 5 * L + 3)) ≤ (1 / 2 : ℝ) ^ (s + 2) := by
    rw [s059_half_pow]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
  have hnq : (n : ℝ) / 2 * (2 : ℝ) ^ (-(3 / 5 * L + 3)) = (2 : ℝ) ^ (2 / 5 * L) / 16 := by
    rw [hnL, div_mul_eq_mul_div, ← Real.rpow_add (by norm_num),
      show L + -(3 / 5 * L + 3) = 2 / 5 * L + (-3 : ℝ) by ring, Real.rpow_add (by norm_num)]
    norm_num
    ring
  have hx1 : (1 / 2 : ℝ) ^ (s + 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hpow : (1 - (1 / 2 : ℝ) ^ (s + 2)) ^ (n - q - s - r) ≤
      Real.exp (-((2 : ℝ) ^ (2 / 5 * L) / 16)) := by
    calc (1 - (1 / 2 : ℝ) ^ (s + 2)) ^ (n - q - s - r)
        ≤ Real.exp (-(1 / 2 : ℝ) ^ (s + 2)) ^ (n - q - s - r) := by
          refine pow_le_pow_left₀ (by linarith) ?_ _
          have := Real.add_one_le_exp (-(1 / 2 : ℝ) ^ (s + 2)); linarith
      _ = Real.exp (-((n - q - s - r : ℕ) * (1 / 2 : ℝ) ^ (s + 2))) := by
          rw [← Real.exp_natCast_mul]; ring_nf
      _ ≤ Real.exp (-((2 : ℝ) ^ (2 / 5 * L) / 16)) := by
          refine Real.exp_le_exp.2 ?_
          rw [← hnq, neg_le_neg_iff]
          exact mul_le_mul hwN hxq (by positivity) (by positivity)
  have hnpow : (n : ℝ) ^ (q + s + 1 + r) ≤ Real.exp (3 * L ^ 2) := by
    rw [hnL, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      Real.rpow_def_of_pos (by norm_num)]
    refine Real.exp_le_exp.2 ?_
    have hl2 : Real.log 2 < 7 / 10 := by have := Real.log_two_lt_d9; linarith
    have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hsz : ((q + s + 1 + r : ℕ) : ℝ) ≤ 4 * L := by push_cast; linarith
    have : L * ((q + s + 1 + r : ℕ) : ℝ) ≤ L * (4 * L) := mul_le_mul_of_nonneg_left hsz hL0.le
    nlinarith
  have hfin : 3 * L ^ 2 - (2 : ℝ) ^ (2 / 5 * L) / 16 ≤ -(L ^ 2) := by
    have e : (2 : ℝ) ^ (-(2 / 5 * L)) * (2 : ℝ) ^ (2 / 5 * L) = 1 := by
      rw [← Real.rpow_add (by norm_num)]; simp
    have hp : 0 < (2 : ℝ) ^ (2 / 5 * L) := by positivity
    have : 64 * L ^ 2 ≤ (2 : ℝ) ^ (2 / 5 * L) := by nlinarith
    linarith
  calc 4 * (n : ℝ) ^ (q + s + 1 + r) * (1 - (1 / 2 : ℝ) ^ (s + 2)) ^ (n - q - s - r)
      ≤ 4 * Real.exp (3 * L ^ 2) * Real.exp (-((2 : ℝ) ^ (2 / 5 * L) / 16)) := by
        gcongr
    _ = 4 * Real.exp (3 * L ^ 2 - (2 : ℝ) ^ (2 / 5 * L) / 16) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ 4 * Real.exp (-(L ^ 2)) := by gcongr

end Modal.Random
