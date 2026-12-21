import Maths.Random.S234BFin
import Maths.Statements.S233
import Maths.Random.S224Thm

/-!
# S234 (monograph chapter 14, `\stno{234}`, Theorem 14.52): frames that realise `ψ₁` and `ψ₂`
and are not absent

Source: `thesis/statements/234-frames-for-the-two-types-realised-at-all-sizes.md` and the
monograph, chapter 14. `p = 1/2`; `ψ₁ = (0,{A,(0,{g₀}),(1,{g₀,e₀})})` (`psi1`),
`ψ₂ = (0,{A,(1,{g₀,e₀}),(1,{g₀})})` (`psi2`, `Maths/Random/S233Lemma1.lean`); `¬ψ̂_i` is
`phiPsi1`, `phiPsi2` (`Maths/Statements/S233.lean`).

## The frames

* **`𝓕¹`** (`Maths/Random/S234Frame.lean`). A label is `ℓ = (c, (α, β), M_D, M_E)`
  (`s234_Lab`); `s234_S1` is the set of the labels with `4 |M_D| + 9 |M_E| ≤ 31` (the book's
  admissible sets, `w(M) < 1`). `s234_F1 ρ` has the points `r̂`, `ŷ`, `D̂_i` (8), `Ê_j` (4) and
  `T̂_ℓ` (`ℓ ∈ s234_S1`) with the book's arrows, no loop at `r̂`, and `ŷ → r̂` iff `ρ`. So
  `s234_F1 ρ` **is the book's `𝓕¹_{(0,ρ)}`**; the book's frames with a loop at `r̂` (`ρ_r = 1`)
  do not occur, because the configurations of Theorem 233 in Lean have `r ↛ r`.
* **`𝓕²`** (`Maths/Random/S234BFrame.lean`). A label is `ℓ = (c, (α, β), M)` with `M` a set
  of classes (4 `D`-, 2 `E`-, 4 `K`-classes); `s234b_S2` is the set of the labels with
  `20 |M_D| + 45 |M_E| + 48 |M_K| ≤ 79` (`w(M) < 1`). `s234b_F2 ρ` has the points `r̂`, `ŷ`,
  `D̂_i`, `Ê_j`, `K̂_l` and `T̂_ℓ` (`ℓ ∈ s234b_S2`) with the book's arrows: it **is the book's
  `𝓕²_ρ`**.

The numbers of points (13,814 and 372; 1,725 and 45 admissible sets) are not verified.

## Statements

* **(a)** `S234a₁`, `S234a₂`: every `𝓕¹_{(0,ρ)}`, `𝓕²_ρ` has a central point, and `r̂` has the
  type `ψ₁`, resp. `ψ₂`, under the book's valuation.
* **(b)** `S234b₁`, `S234b₂`: along `n_k = ⌈2.4 k 2^k⌉` (`s234_n`, all `k`) the probability that
  `𝒢_n` has an `𝓕¹_{(0,ρ)}`-partition for some `ρ` tends to `1`, and so does the probability of
  an `𝓕²_ρ`-partition for some `ρ`; `S234_window₁`, `S234_window₂` give explicit lower bounds
  `s234_gb k`, `s234b_gb k`.
* **(c)** `S234c₁`, `S234c₂`: for some `ρ` the frame is not absent (the upper limits `1/4`,
  `1/2` are not stated; for `𝓕¹` the pigeonhole is over two frames, so it would be `1/2`);
  `S234₁`, `S234₂`: that frame has a central point, realises the type at `r̂` and is not absent,
  and `¬ψ̂_i ∉ Λ` (`S234_notMem_Lam₁`, `S234_notMem_Lam₂`); with Theorem 233, `¬ψ̂_i` lies in
  neither `ML^as` nor `Λ` (`S234_agree₁`, `S234_agree₂`).

## The proof, and how it differs from the book's

* **Configurations**: those of Theorem 233 in Lean (`|D| = k`; for `ψ₁`, `y` the only successor
  of `r` in `E` and `r ↛ r`, so (S1) holds by definition) with `|E| = m = ⌈9k/8⌉` *exactly*
  (the book: a window `[m_a, m_a + k^{0.6}]`).
* **Step 1** (`S234Asym.lean`, `S234Lim.lean`): the second moment of Theorem 233 at a fixed size
  (`S233_second`) is reused; its terms and the first moment are estimated again for
  `m = ⌈9k/8⌉`, `θ = 2.4`: `N π ≥ (7/4)^k/11664` (the book: `e^{0.586 k - O(log k)}`).
* **Lemma 1** (`s234_partition`, `s234b_partition`): the book's, with the conditions
  `s234_Shape`, `s234b_Shape`: the classes are non-empty; the arrows into the classes of `E`
  (and `K`); every label that occurs is admissible; for every admissible label every point but
  `r` has an arrow into its class. `ρ = [y → r]`.
* **(S2)** (`S234Key.lean`, `S234BKey.lean`, `S234BK.lean`): the sizes of the classes by
  Chebyshev, with deviation `⌊k/128⌋` for `8 |D_i|`, `4 |E_j|` (`ψ₁`), `4 |D_i|`, `2 |E_j|`,
  `5 |K_l|` (`ψ₂`) (the book: `k^{0.6}`, Hoeffding and Chernoff). Then an admissible `M` has
  `s(M) ≤ k - ⌊k/128⌋` and every other `M` with `M_D` proper has `s(M) ≥ k + ⌊k/128⌋`
  (`s234_conc_KG`, `s234b_conc_KG`): the book's margins `k/32`, `k/16`, from
  `4 |M_D| + 9 |M_E| ≠ 32`, resp. `20 |M_D| + 45 |M_E| + 48 |M_K| ∉ [69, 84]`.
* **(S3), (S4)** (`S234Cond.lean`, `S234BCond.lean`): no sizes of the classes `T_{c,α,β,M}` and
  no Chernoff bound. Given the classes, the labels of the bulk points are independent; a label
  with `s(M) ≥ k + q` occurs with probability at most `|T| 2^{-(k+q)}/g` (first moment), and for
  a label with `s(M) ≤ k - q` every point `u ≠ r` has an arrow into the class with probability
  `≥ 1 - (1 - 2^{-(k-q)-16})^{|T|}` (a product over the bulk).
* **The conditioning** is exact. `ψ₁`: on the arrows inside `U = D ∪ E ∪ {r}` (`cond_restrict`
  of Theorem 212). `ψ₂` (`S234BShape.lean`, `S234BFail.lean`): the event is split by the
  assignment of `K` (which points lie in which `K_l`; the events `kc x = a` are disjoint,
  `s234b_sum_cond`); for a fixed assignment the rows of the points of `K` and of the bulk are
  independent (`s234b_kc_iff`), and one conditions on the arrows inside `U` and the rows of the
  points of `K` (`s234b_cond_a`). This is the book's "condition on the set `E`, then on the
  classes and on `K`".
* **Step 4**: Paley–Zygmund for the number `W` of good configurations with `E[W²] ≤ E[Y²]` and
  `E[W] ≥ (1 - δ) N π`, `δ → 0` explicit (`S234Fin.lean`, `S234BFin.lean`).
* **(c)**: the pigeonhole is over the two values of `ρ`.

## Not formalised

The counts 13,814, 372, 1,725, 45; the book's window and constants (`0.586`, the ratios of
consecutive terms); the upper limits `1/4`, `1/2` in (c); the remarks.
-/

namespace Modal.S234

open Modal.S228 Modal.S233 Modal.Random Modal.S236 Modal.GenSM Modal.S224
open Filter Topology Real Finset

/-- `n_k = ⌈2.4 k 2^k⌉`. -/
noncomputable def s234_n (k : ℕ) : ℕ := ⌈(12 / 5 : ℝ) * k * 2 ^ k⌉₊

/-- `m_k = ⌈9k/8⌉`. -/
def s234_m (k : ℕ) : ℕ := (9 * k + 7) / 8

lemma s234_n_spec (k : ℕ) :
    12 * (k * 2 ^ k) ≤ 5 * s234_n k ∧ 5 * s234_n k ≤ 12 * (k * 2 ^ k) + 4 := by
  have h0 : (0 : ℝ) ≤ (12 / 5 : ℝ) * k * 2 ^ k := by positivity
  have h1 := Nat.le_ceil ((12 / 5 : ℝ) * k * 2 ^ k)
  have h2 := Nat.ceil_lt_add_one h0
  change _ ≤ ((s234_n k : ℕ) : ℝ) at h1
  change ((s234_n k : ℕ) : ℝ) < _ at h2
  constructor
  · have : ((12 * (k * 2 ^ k) : ℕ) : ℝ) ≤ ((5 * s234_n k : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · have : ((5 * s234_n k : ℕ) : ℝ) < ((12 * (k * 2 ^ k) + 5 : ℕ) : ℝ) := by
      push_cast; linarith
    have h3 : 5 * s234_n k < 12 * (k * 2 ^ k) + 5 := by exact_mod_cast this
    omega

lemma s234_n_tendsto : Tendsto s234_n atTop atTop := by
  refine tendsto_atTop_mono (fun k => ?_) tendsto_id
  have h := (s234_n_spec k).1
  have h1 : k ≤ k * 2 ^ k := Nat.le_mul_of_pos_right k (by positivity)
  change k ≤ s234_n k
  omega

/-- Eventually `k^24 ≤ 2^k`. -/
lemma s234_eventually_big : ∀ᶠ k : ℕ in atTop, k ^ 24 ≤ 2 ^ k := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 24 (by norm_num : (1 : ℝ) < 2)
  have h2 : ∀ᶠ k : ℕ in atTop, (k : ℝ) ^ 24 / 2 ^ k < 1 :=
    h.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [h2] with k hk
  rw [div_lt_iff₀ (by positivity)] at hk
  have : (k : ℝ) ^ 24 ≤ 2 ^ k := by linarith
  exact_mod_cast this

/-- Eventually `k³ ≤ 2^{⌊k/128⌋}`. -/
lemma s234_eventually_q : ∀ᶠ k : ℕ in atTop, k ^ 3 ≤ 2 ^ (k / 128) := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 3 (by norm_num : (1 : ℝ) < 2)
  have h2 : ∀ᶠ j : ℕ in atTop, (j : ℝ) ^ 3 / 2 ^ j < 1 / (128 ^ 3 * 8) :=
    h.eventually (gt_mem_nhds (by norm_num))
  have hdiv : Tendsto (fun k : ℕ => k / 128) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨128 * b, fun k hk =>
      (Nat.le_div_iff_mul_le (by norm_num)).2 (by omega)⟩
  filter_upwards [hdiv.eventually h2, hdiv.eventually (eventually_ge_atTop 1)] with k hk hj
  obtain ⟨j, hjdef⟩ : ∃ j : ℕ, j = k / 128 := ⟨_, rfl⟩
  rw [← hjdef] at hk hj ⊢
  rw [div_lt_iff₀ (by positivity)] at hk
  have h3 : k < 128 * (j + 1) := by rw [hjdef]; exact Nat.lt_mul_div_succ k (by norm_num)
  have h4 : (k : ℝ) ≤ 128 * (2 * j) := by
    have : k ≤ 128 * (2 * j) := by omega
    exact_mod_cast this
  have h5 : (k : ℝ) ^ 3 ≤ (128 * (2 * (j : ℝ))) ^ 3 := pow_le_pow_left₀ (by positivity) h4 3
  have h6 : (k : ℝ) ^ 3 ≤ 2 ^ j := by
    have e : (128 * (2 * (j : ℝ))) ^ 3 = 128 ^ 3 * 8 * (j : ℝ) ^ 3 := by ring
    have h7 : 128 ^ 3 * 8 * (j : ℝ) ^ 3 ≤ 2 ^ j := by
      have := mul_le_mul_of_nonneg_left hk.le (by norm_num : (0 : ℝ) ≤ 128 ^ 3 * 8)
      have e2 : (128 : ℝ) ^ 3 * 8 * (1 / (128 ^ 3 * 8) * 2 ^ j) = 2 ^ j := by field_simp
      linarith
    linarith
  exact_mod_cast h6

/-- The standing hypotheses hold for all large `k`. -/
lemma s234_eventually_par : ∀ᶠ k : ℕ in atTop,
    s234_Par k (Nat.log 2 k) (s234_m k) (k - 2 * Nat.log 2 k) (s234_n k) := by
  filter_upwards [eventually_ge_atTop 1024, s234_eventually_big, s234_eventually_q] with
    k hk hbig hq
  have hl10 : 10 ≤ Nat.log 2 k :=
    (Nat.le_log_iff_pow_le (by norm_num) (by omega)).2 (by norm_num; exact hk)
  have h1 := Nat.pow_log_le_self 2 (x := k) (by omega)
  have h2 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) k
  have h9 := s233_nine_sq _ hl10
  have h2l : 2 * Nat.log 2 k ≤ k := by nlinarith
  have hn := s234_n_spec k
  exact ⟨hk, hbig, hq, h1, h2, by unfold s234_m; omega, by unfold s234_m; omega, by omega,
    hn.1, hn.2⟩

/-! ## `ψ₁` -/

/-- **Theorem 234(a)** for `𝓕¹_ρ`: a central point, and `r̂` has the type `ψ₁`. -/
theorem S234a₁ (ρ : Bool) :
    (∃ x, IsCentral (s234_F1 ρ) x) ∧ tp3 (s234_F1 ρ) (s234_VF s234_S1) ⟨.r, trivial⟩ = psi1 :=
  s234_F1_a ρ

/-- **Theorem 234(b)** for `ψ₁`, with an explicit bound: for all large `k`, the random frame
with `n_k = ⌈2.4 k 2^k⌉` points has an `𝓕¹_ρ`-partition for some `ρ` with probability at least
`s234_gb k`. -/
theorem S234_window₁ : ∀ᶠ k : ℕ in atTop, s234_gb k ≤
    prob (1 / 2) (fun E : Config (s234_n k) => ∃ ρ : Bool, MapsOnto (rel E) (s234_F1 ρ)) := by
  have hδ : ∀ᶠ k : ℕ in atTop, 0 ≤ 1 - s234_d1 k - s234_d2 k := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub s234_d1_tendsto).sub s234_d2_tendsto
    simp only [sub_zero] at h
    filter_upwards [h.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with k hk
    exact hk.le
  filter_upwards [s234_eventually_par, hδ] with k P hδk
  have hk1 : 1 ≤ k := le_trans (by norm_num) P.hk
  have hm1 : 1 ≤ s234_m k := by have := P.m_ge; omega
  have hW := s234_W_ge P hδk
  rw [prob_eq_pr]
  refine hW.trans (pr_mono (by norm_num) (by norm_num) fun x hx => ?_)
  obtain ⟨ω, hω, hG⟩ := gsm_W_ne_zero hx
  exact s234_good_maps hk1 hm1 hω hG

/-- **Theorem 234(b)** for `ψ₁`: along `n_k = ⌈2.4 k 2^k⌉` the probability that `𝒢_n` has an
`𝓕¹_ρ`-partition for some `ρ` tends to `1`. -/
theorem S234b₁ : Tendsto (fun k : ℕ => prob (1 / 2) (fun E : Config (s234_n k) =>
    ∃ ρ : Bool, MapsOnto (rel E) (s234_F1 ρ))) atTop (𝓝 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' s234_gb_tendsto tendsto_const_nhds S234_window₁
    (Eventually.of_forall fun k => prob_le_one (by norm_num) (by norm_num) _)

/-- From "some frame of a pair has a partition with probability tending to `1` along a sequence
of sizes" to "one of the two is not absent". -/
lemma s234_pigeon {F : Bool → Type*} (R : ∀ ρ, F ρ → F ρ → Prop) (ν : ℕ → ℕ)
    (hν : Tendsto ν atTop atTop)
    (h : Tendsto (fun k : ℕ => prob (1 / 2) (fun E : Config (ν k) =>
      ∃ ρ : Bool, MapsOnto (rel E) (R ρ))) atTop (𝓝 1)) :
    ∃ ρ, ¬ Absent (1 / 2) (R ρ) := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  by_contra hno
  push Not at hno
  have h0 := ((hno false).comp hν).add ((hno true).comp hν)
  rw [add_zero] at h0
  have hle : ∀ k, prob (1 / 2) (fun E : Config (ν k) => ∃ ρ : Bool, MapsOnto (rel E) (R ρ)) ≤
      prob (1 / 2) (fun E : Config (ν k) => MapsOnto (rel E) (R false)) +
        prob (1 / 2) (fun E : Config (ν k) => MapsOnto (rel E) (R true)) := by
    intro k
    have := prob_exists_le (p := (1 / 2 : ℝ)) hp hp1 (univ : Finset Bool)
      (fun ρ (E : Config (ν k)) => MapsOnto (rel E) (R ρ))
    refine le_trans (prob_mono hp hp1 fun E ⟨ρ, hρ⟩ => ⟨ρ, mem_univ _, hρ⟩) (this.trans ?_)
    rw [Fintype.sum_bool, add_comm]
  have := le_of_tendsto_of_tendsto' h h0 hle
  norm_num at this

/-- **Theorem 234(c)** for `ψ₁`: for some `ρ` the frame `𝓕¹_ρ` is not absent. -/
theorem S234c₁ : ∃ ρ : Bool, ¬ Absent (1 / 2) (s234_F1 ρ) :=
  s234_pigeon (fun ρ => s234_F1 ρ) s234_n s234_n_tendsto S234b₁

set_option linter.dupNamespace false in
/-- **Theorem 234** for `ψ₁`: some `𝓕¹_ρ` has a central point, realises `ψ₁` at `r̂`, is not
absent; and `¬ψ̂₁ ∉ Λ`. -/
theorem S234₁ : ∃ ρ : Bool, (∃ x, IsCentral (s234_F1 ρ) x) ∧
    tp3 (s234_F1 ρ) (s234_VF s234_S1) ⟨.r, trivial⟩ = psi1 ∧
    ¬ Absent (1 / 2) (s234_F1 ρ) ∧ phiPsi1 ∉ s203Lam (1 / 2) ℕ := by
  obtain ⟨ρ, hA⟩ := S234c₁
  obtain ⟨hc, ht⟩ := S234a₁ ρ
  exact ⟨ρ, hc, ht, hA, notMem_Lam_of hc hA ht⟩

/-- **`¬ψ̂₁ ∉ Λ`**: `ψ₁` is not a counterexample to the finite frame property. -/
theorem S234_notMem_Lam₁ : phiPsi1 ∉ s203Lam (1 / 2) ℕ := by
  obtain ⟨ρ, -, -, -, h⟩ := S234₁
  exact h

/-- For the formula `¬ψ̂₁` the logics `ML^as` and `Λ` agree: it lies in neither. -/
theorem S234_agree₁ : phiPsi1 ∉ MLas (1 / 2) ℕ ∧ phiPsi1 ∉ s203Lam (1 / 2) ℕ :=
  ⟨S233_notMem₁.1, S234_notMem_Lam₁⟩

/-! ## `ψ₂` -/

/-- **Theorem 234(a)** for `𝓕²_ρ`: a central point, and `r̂` has the type `ψ₂`. -/
theorem S234a₂ (ρ : Bool) :
    (∃ x, IsCentral (s234b_F2 ρ) x) ∧
      tp3 (s234b_F2 ρ) (s234b_VF s234b_S2) ⟨.r, trivial⟩ = psi2 :=
  s234b_F2_a ρ

/-- **Theorem 234(b)** for `ψ₂`, with an explicit bound: for all large `k`, the random frame
with `n_k = ⌈2.4 k 2^k⌉` points has an `𝓕²_ρ`-partition for some `ρ` with probability at least
`s234b_gb k`. -/
theorem S234_window₂ : ∀ᶠ k : ℕ in atTop, s234b_gb k ≤
    prob (1 / 2) (fun E : Config (s234_n k) => ∃ ρ : Bool, MapsOnto (rel E) (s234b_F2 ρ)) := by
  have hδ : ∀ᶠ k : ℕ in atTop, 0 ≤ 1 - s234b_d k := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub s234b_d_tendsto
    simp only [sub_zero] at h
    filter_upwards [h.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with k hk
    exact hk.le
  filter_upwards [s234_eventually_par, hδ] with k P hδk
  have hk1 : 1 ≤ k := le_trans (by norm_num) P.hk
  have hm1 : 1 ≤ s234_m k := by have := P.m_ge; omega
  have hW := s234b_W_ge P hδk
  rw [prob_eq_pr]
  refine hW.trans (pr_mono (by norm_num) (by norm_num) fun x hx => ?_)
  obtain ⟨ω, hω, hG⟩ := gsm_W_ne_zero hx
  exact s234b_good_maps hk1 hm1 hω hG

/-- **Theorem 234(b)** for `ψ₂`: along `n_k = ⌈2.4 k 2^k⌉` the probability that `𝒢_n` has an
`𝓕²_ρ`-partition for some `ρ` tends to `1`. -/
theorem S234b₂ : Tendsto (fun k : ℕ => prob (1 / 2) (fun E : Config (s234_n k) =>
    ∃ ρ : Bool, MapsOnto (rel E) (s234b_F2 ρ))) atTop (𝓝 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' s234b_gb_tendsto tendsto_const_nhds S234_window₂
    (Eventually.of_forall fun k => prob_le_one (by norm_num) (by norm_num) _)

/-- **Theorem 234(c)** for `ψ₂`: for some `ρ` the frame `𝓕²_ρ` is not absent. -/
theorem S234c₂ : ∃ ρ : Bool, ¬ Absent (1 / 2) (s234b_F2 ρ) :=
  s234_pigeon (fun ρ => s234b_F2 ρ) s234_n s234_n_tendsto S234b₂

set_option linter.dupNamespace false in
/-- **Theorem 234** for `ψ₂`: some `𝓕²_ρ` has a central point, realises `ψ₂` at `r̂`, is not
absent; and `¬ψ̂₂ ∉ Λ`. -/
theorem S234₂ : ∃ ρ : Bool, (∃ x, IsCentral (s234b_F2 ρ) x) ∧
    tp3 (s234b_F2 ρ) (s234b_VF s234b_S2) ⟨.r, trivial⟩ = psi2 ∧
    ¬ Absent (1 / 2) (s234b_F2 ρ) ∧ phiPsi2 ∉ s203Lam (1 / 2) ℕ := by
  obtain ⟨ρ, hA⟩ := S234c₂
  obtain ⟨hc, ht⟩ := S234a₂ ρ
  exact ⟨ρ, hc, ht, hA, notMem_Lam_of hc hA ht⟩

/-- **`¬ψ̂₂ ∉ Λ`**: `ψ₂` is not a counterexample to the finite frame property. -/
theorem S234_notMem_Lam₂ : phiPsi2 ∉ s203Lam (1 / 2) ℕ := by
  obtain ⟨ρ, -, -, -, h⟩ := S234₂
  exact h

/-- For the formula `¬ψ̂₂` the logics `ML^as` and `Λ` agree: it lies in neither. -/
theorem S234_agree₂ : phiPsi2 ∉ MLas (1 / 2) ℕ ∧ phiPsi2 ∉ s203Lam (1 / 2) ℕ :=
  ⟨S233_notMem₂.1, S234_notMem_Lam₂⟩

end Modal.S234
