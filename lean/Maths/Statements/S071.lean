import Maths.Random.S071Lim
import Maths.Random.S071Dens
import Maths.Random.S071Seq
import Maths.Statements.S017

/-!
# S71–S74 (monograph chapter 8, section `sec:exceptional-sizes`): no limiting probability

Source: `thesis/statements/071-almost-absent.md` to `074-oscillating-at-half.md` and the
monograph, chapter 8 (`thm:almost-absent`, `cor:almost-absent-density`,
`thm:present-at-exceptional-sizes`, `cor:oscillating-at-half`); the categories are
`def:categories` of chapter 2. All at `p = 1/2`. `π_n = Pr(𝒢_n ↠ ℱ)` is
`prob (1/2) (fun E : Config n => MapsOnto (rel E) RF)` (`s071pi`).

## Definitions (`def:categories`)

* `s071AlmostAbsent p RF`: `π_n → 0` along a set of sizes of density `1` (density as in
  `Maths/Statements/S096.lean`: `|S ∩ [0,n)|/n → 0`).
* `s071Oscillating p RF`: `π_n` has no limit.

## S71 = Theorem 71 (`thm:almost-absent`) — verified, in an explicit form

**Hypotheses** (`S071Hyp RF s c y`): distinct points `s, c, y` with `N_s = {s, c, y}` (the
points with no arrow to `s`; so `s` has no loop), `N_c = ∅` and `c ↛ y`. (The book says
"non-central points"; nothing else about `ℱ` is used, and `ℱ` may be any frame, finite or not.)

**Statement** (`S071`): for every `n`,
`π_n ≤ ∑_{1 ≤ k ≤ n} T₁(n,k) + r(n)` with `r(n) → 0` (`s071_rem_tendsto`), where
`T₁(n,k) = C(n,k) 2^{-k²} 2^{-k} (n-k) 2^{-k} (1-2^{-k-1})^{n-k-1}` is the book's part `|P_y| = 1`,
and (`S071_term`)
`T₁(n,k) ≤ e^{1/2} U_k exp(k ψ(U_k/k))`, `U_k = n 2^{-k}`, `ψ(γ) = 1 + ln γ - γ/2 - ln 2`,
with `ψ(γ) ≤ -(√(γ/2) - 1)² ≤ 0`, `ψ(2) = 0` (`s071_psi_le`, `s071_psi_two`).

**Differences from the book.** The book writes the bound as `exp(L ψ_O(n) + O(log² L)) + o(1)`
with `ψ_O(n) = max_{γ ∈ Λ_n} ψ(γ)`, `Λ_n = {U_k/L}`. Here the bound is the sum over `k` of the
terms, each with `k` in place of `L` and the explicit factor `e^{1/2} U_k` in place of
`e^{O(log² L)}`; summing over the `O(log L)` relevant `k` gives the book's form, but that last
step (and the `O(·)` bookkeeping in `L`) is not formalised. The remainder `r(n)` is
`Pr(D) + ∑ (T₂ + T₃)` (the parts `|P_y| = 2` and `≥ 3`, and the event that a set of fewer than
`m₀` points receives an arrow from every point), with `m₀ = ℓ - ⌊ℓ/4⌋`, `ℓ = ⌊log₂ n⌋`, in place
of the book's `L - 2 log₂ L`; it is bounded by `7800 e³ (a+1)⁴ (81/128)^a + …`, `a = ⌊ℓ/4⌋`
(`s071_rem_le`), not by the book's `n^{-0.415+o(1)}`.

## S72 = Corollary 72 (`cor:almost-absent-density`) — verified, with a narrower exclusion

`s071Exc`: the sizes `n` with `(x_k - 1)² < 27 ln k / k` for some `k ≥ 1`, `x_k = n/(k 2^{k+1})`
(that is, `U_k/k ∈ 2(1 ± δ)` with `δ ≈ √(27 ln k/k)`). **Statement** (`S072`): `s071Exc` has
density `0`, `π_n → 0` along the other sizes, so `ℱ` is almost absent; and (`S072_MLd`)
`χ_ℱ ∈ ML^d` for every finite such `ℱ`.
The book excludes the sizes with a lattice point in `2(1 ± K L^{-1/2} log L)`; ours excludes
the sizes with some `U_k/k` within about `2·√(27 ln k/k) ~ √(108 ln L / L)` of `2`
(`k = L + O(log L)`):
asymptotically fewer sizes, as the referee of S71 anticipated ("the error term is `O(log L)`").
The book's lattice uses `U_k/L`, ours `U_k/k`; they differ by a factor `1 + O(log L/L)`.

## S73 = Theorem 73 (`thm:present-at-exceptional-sizes`) — stated here, proved in `S073.lean`

Its statement is formalised (`s073Concl`: `π_{n_i} → 1` along every increasing sequence of sizes
with `|n_i 2^{-k} - 2 log₂ n_i| ≤ K √(log₂ n_i)` for some integer `k`, every `K > 0`), and its
hypotheses (O1)–(O3) (`S073Hyp`) are checked on the four frames by `decide`. The second moment
itself is proved in `Maths/Statements/S073.lean` (`S073`).

## S74 = Corollary 74 (`cor:oscillating-at-half`) — here conditionally on S73; unconditionally
`S074_uncond`, `S074_four_oscillating`, `S074_four_frequently` in `Maths/Statements/S073.lean`

* The four frames `13111`, `14139`, `15159`, `30077` (`s017codeFrame 4`) satisfy the hypotheses of
  S71 (`S074_hyp71`, by `decide`) and of S73 (`S074_hyp73`, by `decide`).
* Unconditionally: `π_n → 0` along a set of density `1` (from S72), and the sizes `n_k`
  (`k 2^{k+1} ≤ n_k ≤ k 2^{k+2}`, `|n_k 2^{-k} - 2 log₂ n_k| < 1`) exist for `k ≥ 5` and increase
  strictly (`s074_nk`, `s074_u_strictMono`), so they satisfy the hypothesis of S73 with `K = 1`.
* `S074`: if S73's conclusion holds for the frame, then `π_{n_k} → 1`, `π_n → 0` along a set of
  density `1`, and `π_n` has no limit (`s071Oscillating`). `liminf = 0`, `limsup = 1` are
  expressed by these two sub-limits along nontrivial filters (`S074_frequently`).
-/

namespace Modal.Random

open Finset Real Filter Topology

/-- `π_n = Pr(𝒢_n ↠ ℱ)`. -/
noncomputable def s071pi (p : ℝ) {X : Type*} (RF : X → X → Prop) (n : ℕ) : ℝ :=
  prob p (fun E : Config n => MapsOnto (rel E) RF)

/-- `def:categories`, almost absent: `π_n → 0` along a set of sizes of density `1`. -/
def s071AlmostAbsent (p : ℝ) {X : Type*} (RF : X → X → Prop) : Prop :=
  ∃ B : Set ℕ, DensityOne B ∧ Tendsto (s071pi p RF) (atTop ⊓ 𝓟 B) (𝓝 0)

/-- `def:categories`, oscillating: `π_n` has no limit. -/
def s071Oscillating (p : ℝ) {X : Type*} (RF : X → X → Prop) : Prop :=
  ¬ ∃ l : ℝ, Tendsto (s071pi p RF) atTop (𝓝 l)

/-! ## Theorem 71 -/

/-- **Theorem 71** (explicit form): `π_n ≤ ∑_{1 ≤ k ≤ n} T₁(n,k) + r(n)`, `r(n) → 0`. -/
theorem S071 {X : Type*} {RF : X → X → Prop} {s c y : X} (H : S071Hyp RF s c y) (n : ℕ) :
    s071pi (1 / 2) RF n ≤
      ∑ k ∈ range (n + 1), (if 1 ≤ k then s071T1 n k else 0) + s071Rem n := by
  unfold s071pi
  refine (s071_prob_le H (s071m0 n) n).trans ?_
  have ht := s071_triple_le n (s071m0 n)
  have hsplit : ∑ k ∈ range (n + 1), (if 1 ≤ k then s071T1 n k + s071T2 n (s071m0 n) k +
      s071T3 n (s071m0 n) k else 0) = ∑ k ∈ range (n + 1), (if 1 ≤ k then s071T1 n k else 0) +
      ∑ k ∈ range (n + 1), (if 1 ≤ k then s071T2 n (s071m0 n) k + s071T3 n (s071m0 n) k
        else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp [add_assoc]
  rw [hsplit] at ht
  unfold s071Rem
  linarith

/-- The remainder of Theorem 71 tends to `0`. -/
theorem S071_rem : Tendsto s071Rem atTop (𝓝 0) := s071_rem_tendsto

/-- **The term of Theorem 71**: `T₁(n,k) ≤ e^{1/2} U_k exp(k ψ(U_k/k))`, `U_k = n 2^{-k}`, and
`ψ(γ) ≤ -(√(γ/2) - 1)²`, with `ψ(2) = 0`. -/
theorem S071_term (n k : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    s071T1 n k ≤ exp (1 / 2) * ((n : ℝ) * (1 / 2 : ℝ) ^ k) *
        exp (k * s071psi ((n : ℝ) * (1 / 2 : ℝ) ^ k / k)) ∧
      (∀ γ : ℝ, 0 < γ → s071psi γ ≤ -(√(γ / 2) - 1) ^ 2) ∧ s071psi 2 = 0 :=
  ⟨s071_T1_le_exp n k hk hn, fun _ hγ => s071_psi_le hγ, s071_psi_two⟩

/-! ## Corollary 72 -/

lemma s071_ks_tendsto : Tendsto (fun n : ℕ => (((Nat.log 2 n - 3) / 2 : ℕ) : ℝ)) atTop atTop := by
  refine tendsto_natCast_atTop_atTop.comp (tendsto_atTop_atTop.2 fun M => ⟨2 ^ (2 * M + 3),
    fun n hn => ?_⟩)
  have := Nat.le_log_of_pow_le (by norm_num : 1 < 2) hn
  omega

/-- **Corollary 72**: the exceptional sizes have density `0`, and `π_n → 0` along the others;
so `ℱ` is almost absent. -/
theorem S072 {X : Type*} {RF : X → X → Prop} {s c y : X} (H : S071Hyp RF s c y) :
    DensityZero s071Exc ∧ Tendsto (s071pi (1 / 2) RF) (atTop ⊓ 𝓟 s071Excᶜ) (𝓝 0) ∧
      s071AlmostAbsent (1 / 2) RF := by
  have hT : Tendsto (s071pi (1 / 2) RF) (atTop ⊓ 𝓟 s071Excᶜ) (𝓝 0) := by
    -- the bound `512 e^{1/2}/n + 48 e^{1/2}/k* + r(n)` tends to `0`
    have hb : Tendsto (fun n : ℕ => 512 * exp (1 / 2) / n +
        48 * exp (1 / 2) / (((Nat.log 2 n - 3) / 2 : ℕ) : ℝ) + s071Rem n) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => 512 * exp (1 / 2) / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_div_atTop_nhds_zero_nat _
      have h2 : Tendsto (fun n : ℕ => 48 * exp (1 / 2) / (((Nat.log 2 n - 3) / 2 : ℕ) : ℝ))
          atTop (𝓝 0) := s071_ks_tendsto.const_div_atTop _
      simpa using (h1.add h2).add s071_rem_tendsto
    refine squeeze_zero' (Eventually.of_forall fun n =>
      prob_nonneg (by norm_num) (by norm_num) _) ?_ (hb.mono_left inf_le_left)
    have hev : ∀ᶠ n in atTop ⊓ 𝓟 s071Excᶜ, 2 ^ 5 ≤ n ∧ n ∈ s071Excᶜ :=
      ((eventually_ge_atTop (2 ^ 5)).filter_mono inf_le_left).and
        (Eventually.filter_mono inf_le_right (mem_principal_self _))
    filter_upwards [hev] with n hn
    have hgood : s071Good n := by
      have := hn.2; simp only [Set.mem_compl_iff, s071Exc, Set.mem_ofPred_eq, not_not] at this
      exact this
    have hℓ : 5 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) hn.1
    refine (S071 H n).trans ?_
    have := s071_part1_le n hgood hℓ
    linarith
  refine ⟨s071_Exc_density, hT, s071Excᶜ, ?_, hT⟩
  unfold DensityOne
  rw [compl_compl]
  exact s071_Exc_density

/-- **Corollary 72, logic form** (part of S96(d)): for a finite frame with the hypotheses of
Theorem 71, `χ_ℱ ∈ ML^d` at `p = 1/2`. -/
theorem S072_MLd {X : Type} [Fintype X] {RF : X → X → Prop} {s c y : X}
    (H : S071Hyp RF s c y) : chi RF ∈ MLd (1 / 2) X := by
  rw [MLd_eq (by norm_num) (by norm_num)]
  refine s096_chi_mem (by norm_num) (by norm_num) densityFilter_le_atTop RF ?_
  rw [tendsto_densityFilter_iff]
  obtain ⟨_, _, B, hB, hT⟩ := S072 H
  exact ⟨B, hB, hT⟩

/-! ## Theorem 73: the statement -/

/-- The hypotheses (O1)–(O3) of Theorem 73, for a frame whose points are a central point `x`
and the non-central points `y, h, s, c`. -/
structure S073Hyp {X : Type*} (RF : X → X → Prop) (x y h s c : X) : Prop where
  points : ∀ t, t = x ∨ t = y ∨ t = h ∨ t = s ∨ t = c
  central : IsCentral RF x
  distinct : y ≠ h ∧ y ≠ s ∧ y ≠ c ∧ h ≠ s ∧ h ≠ c ∧ s ≠ c ∧ x ≠ y ∧ x ≠ h ∧ x ≠ s ∧ x ≠ c
  /-- (O1) `h` is a host for `y`. -/
  o1 : s017IsHost RF x h y
  /-- (O2) among `h, s, c` the only absent arrows are `c → s` and the loop at `s`. -/
  o2 : ∀ u v, (u = h ∨ u = s ∨ u = c) → (v = h ∨ v = s ∨ v = c) →
    (¬ RF u v ↔ (u = c ∧ v = s) ∨ (u = s ∧ v = s))
  /-- (O3) `y → c`, `y ↛ s`, `c ↛ y`. -/
  o3 : RF y c ∧ ¬ RF y s ∧ ¬ RF c y

/-- The conclusion of Theorem 73: along every increasing sequence of sizes `n_i` such that for
some integer `k`, `|n_i 2^{-k} - 2 log₂ n_i| ≤ K √(log₂ n_i)`, `π_{n_i} → 1`. -/
def s073Concl {X : Type*} (RF : X → X → Prop) : Prop :=
  ∀ K : ℝ, 0 < K → ∀ u : ℕ → ℕ, StrictMono u →
    (∀ i, ∃ k : ℕ, |(u i : ℝ) / 2 ^ k - 2 * logb 2 (u i)| ≤ K * √(logb 2 (u i))) →
    Tendsto (fun i => s071pi (1 / 2) RF (u i)) atTop (𝓝 1)

/-! ## Corollary 74 -/

/-- The hypotheses of Theorem 71 for the four frames (`s, c, y` as in the table after
`thm:almost-absent`; `some i` is `y_{i+1}`). -/
theorem S074_hyp71 :
    S071Hyp (s017codeFrame 4 13111) (some 2) (some 1) (some 3) ∧
    S071Hyp (s017codeFrame 4 14139) (some 3) (some 1) (some 2) ∧
    S071Hyp (s017codeFrame 4 15159) (some 2) (some 1) (some 3) ∧
    S071Hyp (s017codeFrame 4 30077) (some 3) (some 2) (some 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> constructor <;> decide

/-- The hypotheses (O1)–(O3) of Theorem 73 for the four frames, with `h = y₁` and `s, c, y` as
above (central point `none`). -/
theorem S074_hyp73 :
    S073Hyp (s017codeFrame 4 13111) none (some 3) (some 0) (some 2) (some 1) ∧
    S073Hyp (s017codeFrame 4 14139) none (some 2) (some 0) (some 3) (some 1) ∧
    S073Hyp (s017codeFrame 4 15159) none (some 3) (some 0) (some 2) (some 1) ∧
    S073Hyp (s017codeFrame 4 30077) none (some 1) (some 0) (some 3) (some 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> constructor <;> (try unfold s017IsHost) <;> (try unfold IsCentral)
    <;> decide

/-- The sizes `n_{k}` (`k ≥ 5`) satisfy the hypothesis of Theorem 73 with `K = 1`. -/
theorem S074_sizes : StrictMono s074u ∧ ∀ i, ∃ k : ℕ,
    |(s074u i : ℝ) / 2 ^ k - 2 * logb 2 (s074u i)| ≤ 1 * √(logb 2 (s074u i)) := by
  refine ⟨s074_u_strictMono, fun i => ⟨i + 5, ?_⟩⟩
  unfold s074u
  obtain ⟨h1, _, h3⟩ := s074n_spec (i + 5) (by omega)
  have hn : (2 : ℝ) ≤ s074n (i + 5) := by
    have : 2 ≤ (i + 5) * 2 ^ (i + 5 + 1) := by
      have : 1 ≤ 2 ^ (i + 5 + 1) := Nat.one_le_two_pow
      nlinarith
    exact_mod_cast this.trans h1
  have hL : 1 ≤ logb 2 (s074n (i + 5) : ℝ) := by
    rw [le_logb_iff_rpow_le (by norm_num) (by linarith)]; simpa using hn
  have hs : 1 ≤ √(logb 2 (s074n (i + 5) : ℝ)) := by
    rw [show (1 : ℝ) = √1 by simp]; exact sqrt_le_sqrt hL
  unfold s074phi at h3
  linarith

lemma s071_neBot_of_density {S : Set ℕ} (h : DensityZero S) : (atTop ⊓ 𝓟 Sᶜ).NeBot := by
  classical
  rw [Filter.neBot_iff]
  intro hbot
  rw [inf_principal_eq_bot, compl_compl] at hbot
  obtain ⟨N, hN⟩ := mem_atTop_sets.1 hbot
  have hU : DensityZero Set.univ := (h.union (densityZero_Iio N)).mono fun n _ => by
    by_cases hn : N ≤ n
    · exact Or.inl (hN n hn)
    · exact Or.inr (by simpa using hn)
  have h1 : ∀ n : ℕ, 1 ≤ n → densityFrac Set.univ n = 1 := fun n hn => by
    unfold densityFrac
    rw [s071_ncard_eq]
    simp only [Set.mem_univ]
    simp only [Finset.filter_true, card_range]
    have : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    field_simp
  have : Tendsto (densityFrac Set.univ) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' (by filter_upwards [eventually_ge_atTop 1] with n hn
                                  using (h1 n hn).symm)
  exact one_ne_zero (tendsto_nhds_unique this hU)

/-- **Corollary 74**, conditional on Theorem 73: for a frame with the hypotheses of Theorem 71
whose probability satisfies the conclusion of Theorem 73, `π_n → 0` along a set of sizes of
density `1`, `π_{n_k} → 1` along the sizes `n_k`, and `π_n` has no limit. -/
theorem S074 {X : Type*} {RF : X → X → Prop} {s c y : X} (H : S071Hyp RF s c y)
    (h73 : s073Concl RF) :
    Tendsto (s071pi (1 / 2) RF) (atTop ⊓ 𝓟 s071Excᶜ) (𝓝 0) ∧
      Tendsto (fun i => s071pi (1 / 2) RF (s074u i)) atTop (𝓝 1) ∧
      s071Oscillating (1 / 2) RF := by
  obtain ⟨hD, hT, -⟩ := S072 H
  have h1 := h73 1 one_pos s074u S074_sizes.1 S074_sizes.2
  refine ⟨hT, h1, ?_⟩
  rintro ⟨l, hl⟩
  have := s071_neBot_of_density hD
  have hl0 : l = 0 := tendsto_nhds_unique (hl.mono_left inf_le_left) hT
  have hl1 : l = 1 := tendsto_nhds_unique (hl.comp S074_sizes.1.tendsto_atTop) h1
  rw [hl0] at hl1
  exact zero_ne_one hl1

/-- `liminf = 0` and `limsup = 1` in the form "`π_n < ε` for infinitely many `n` and
`π_n > 1 - ε` for infinitely many `n`", conditional on Theorem 73. -/
theorem S074_frequently {X : Type*} {RF : X → X → Prop} {s c y : X} (H : S071Hyp RF s c y)
    (h73 : s073Concl RF) (ε : ℝ) (hε : 0 < ε) :
    (∃ᶠ n in atTop, s071pi (1 / 2) RF n < ε) ∧ (∃ᶠ n in atTop, 1 - ε < s071pi (1 / 2) RF n) := by
  obtain ⟨hT, h1, -⟩ := S074 H h73
  obtain ⟨hD, -, -⟩ := S072 H
  have := s071_neBot_of_density hD
  constructor
  · have hev : ∀ᶠ n in atTop ⊓ 𝓟 s071Excᶜ, s071pi (1 / 2) RF n < ε :=
      hT.eventually (gt_mem_nhds hε)
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨n, hn1, hn2⟩ := (hev.and (inf_le_left (b := 𝓟 s071Excᶜ) hU)).exists
    exact ⟨n, hn2, hn1⟩
  · have hev : ∀ᶠ i in atTop, 1 - ε < s071pi (1 / 2) RF (s074u i) :=
      h1.eventually (lt_mem_nhds (by linarith))
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨i, hi1, hi2⟩ := (hev.and (S074_sizes.1.tendsto_atTop hU)).exists
    exact ⟨s074u i, hi2, hi1⟩

/-- The four frames: almost absent and `χ_ℱ ∈ ML^d` (unconditionally). -/
theorem S074_four_almostAbsent :
    s071AlmostAbsent (1 / 2) (s017codeFrame 4 13111) ∧
    s071AlmostAbsent (1 / 2) (s017codeFrame 4 14139) ∧
    s071AlmostAbsent (1 / 2) (s017codeFrame 4 15159) ∧
    s071AlmostAbsent (1 / 2) (s017codeFrame 4 30077) := by
  obtain ⟨h1, h2, h3, h4⟩ := S074_hyp71
  exact ⟨(S072 h1).2.2, (S072 h2).2.2, (S072 h3).2.2, (S072 h4).2.2⟩

theorem S074_four_MLd :
    chi (s017codeFrame 4 13111) ∈ MLd (1 / 2) (Option (Fin 4)) ∧
    chi (s017codeFrame 4 14139) ∈ MLd (1 / 2) (Option (Fin 4)) ∧
    chi (s017codeFrame 4 15159) ∈ MLd (1 / 2) (Option (Fin 4)) ∧
    chi (s017codeFrame 4 30077) ∈ MLd (1 / 2) (Option (Fin 4)) := by
  obtain ⟨h1, h2, h3, h4⟩ := S074_hyp71
  exact ⟨S072_MLd h1, S072_MLd h2, S072_MLd h3, S072_MLd h4⟩

/-- **Corollary 74 for the four frames**, conditional on Theorem 73 for each. -/
theorem S074_four (h1 : s073Concl (s017codeFrame 4 13111))
    (h2 : s073Concl (s017codeFrame 4 14139)) (h3 : s073Concl (s017codeFrame 4 15159))
    (h4 : s073Concl (s017codeFrame 4 30077)) :
    s071Oscillating (1 / 2) (s017codeFrame 4 13111) ∧
    s071Oscillating (1 / 2) (s017codeFrame 4 14139) ∧
    s071Oscillating (1 / 2) (s017codeFrame 4 15159) ∧
    s071Oscillating (1 / 2) (s017codeFrame 4 30077) := by
  obtain ⟨k1, k2, k3, k4⟩ := S074_hyp71
  exact ⟨(S074 k1 h1).2.2, (S074 k2 h2).2.2, (S074 k3 h3).2.2, (S074 k4 h4).2.2⟩

end Modal.Random
