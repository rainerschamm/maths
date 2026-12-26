import Maths.Statements.S194b
import Maths.Statements.S195c
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# S194 (monograph Theorem 10.36, `thm:special-points-miss-a-cell`): special points that miss a
cell; `log₂ N_k = k² - k log₂ k - O(k log log k)`

Notation of `Maths/Statements/S189Frame.lean` and `S194a.lean`. Logarithms are to base `2`.

**Theorem 194.**
(a) In a frame of `𝒜` every congruence with at least two blocks has the points of the gadget and
  the special points as blocks on their own. — `S194a` (`Maths/Statements/S194a.lean`), for
  every simple gadget with `|N(v)| ≥ |V| - 3`, any special points and patterns `≠ 𝟏`.
(b) For `k ≥ 2^16`, `s = ⌈log k⌉ + 14`, `r = ⌈log s⌉ + 3`, `n = k - r`, at least
  `2^{nk - 1.07n - 2}` frames of `𝒜` are simple. — `S194b` (`Maths/Statements/S194b.lean`),
  with `S194b_general` (in fact `2^{nk - n - 2}`) and `s194_patterns` (the patterns exist).
(c) For every `0 < p < 1` and `k ≥ 2^16`: `log N_k ≥ k² - k log k - k log log k - 6k`
  (`S194c_Nk`, with the intermediate bound `2^{nk - 1.07n - 2} ≤ k! N_k`), and with
  `log N_k ≤ k² - k log k + O(k)` (`S194c_upper`: `+ 3k`, for every `k ≥ 63`),
  `log N_k = k² - k log k - O(k log log k)` (`S194c_two_sided`: the difference is at most
  `3 k log log k` in absolute value); the share of the axiom classes among all classes is at least
  `2^{-k log log k - 7k}` (`S194c_share`). `N_k` is the number of relabelling classes
  (`s172Cls`) of axiom frames for `p`, as in `S195c_Nk`.

**Proof of (c).** The book's: (b) for the explicit gadget `s189Gad r` of Theorem 189(a), the
special points `u_j = j` and patterns from `s194_patterns`; simple frames are axiom frames
(`S189d_axiom`); a class has at most `k!` labelled frames (`s189_classes`,
`s195c_card_le_cls`); `log k! ≤ k log k - k` (`s195c_log_factorial`); `r ≤ log log k + 5`
(`s194_r_log`). For the upper bound the book quotes Burnside (`2^{k²}/k! (1 + o(1))` classes in
all); here `#classes · k! ≤ 2 · 2^{k²}` (`s195c_all_classes`, Theorem 172) and
`log k! ≥ k log k - k log e` (`k^k/k! ≤ e^k`).

**Also from Theorem 195.** For `k ≥ 2^18` the lower bound of (c) follows from `S195c_Nk`
(`k² - k log k - 7k`), as `log log k ≥ 1` (`S194c_Nk_of_S195`); the direct proof above is the
book's and covers `2^16 ≤ k < 2^18` too.

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Real Modal.S225 Modal.Random

/-- Simple frames of `𝒲(𝓕, n)` give pairwise non-isomorphic simple labelled frames, at least
`|G|/k!` of them. -/
lemma s194_transfer {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {k : ℕ} (σ : V ⊕ W ≃ Fin k) (RF : Option V → Option V → Prop)
    (G : Finset (W × (V ⊕ W) → Bool)) (hG : ∀ e ∈ G, S225Simple (s189G RF e) none) :
    ∃ S : Finset (s175L k), (∀ e ∈ S, S225Simple (s198Frame e) none) ∧
      (∀ e ∈ S, ∀ e' ∈ S, (∃ f, FrameIso (s198Frame e) (s198Frame e') f) → e = e') ∧
      (G.card : ℝ) ≤ k.factorial * S.card := by
  classical
  set T := G.image (s189Lab' σ RF)
  have hTcard : T.card = G.card := card_image_of_injective _ (s189Lab'_inj σ _)
  have hTs : ∀ e ∈ T, S225Simple (s198Frame e) none := by
    intro e he
    obtain ⟨e0, he0, rfl⟩ := mem_image.1 he
    have := s189_simple_iso (Equiv.optionCongr σ) (s189Lab'_iso σ RF e0) (hG e0 he0)
    simpa using this
  obtain ⟨S, hSsub, hiso, hST⟩ := s189_classes T hTs
  refine ⟨S, fun e he => hTs e (hSsub he), hiso, ?_⟩
  rw [← hTcard]; exact_mod_cast hST

open Classical in
/-- **Theorem 194(c), the frames**: for `k ≥ 2^16` there is a set `S` of pairwise
non-isomorphic simple labelled frames with `2^{nk - 1.07n - 2} ≤ k! |S|`
(`n = k - r`, `r = ⌈log₂ ⌈log₂ k⌉ + 14⌉ + 3`). -/
theorem S194c_classes {k : ℕ} (hk : 2 ^ 16 ≤ k) :
    ∃ S : Finset (s175L k), (∀ e ∈ S, S225Simple (s198Frame e) none) ∧
      (∀ e ∈ S, ∀ e' ∈ S, (∃ f, FrameIso (s198Frame e) (s198Frame e') f) → e = e') ∧
      (2 : ℝ) ^ (((k - s194r k : ℕ) : ℝ) * k - 1.07 * ((k - s194r k : ℕ) : ℝ) - 2) ≤
        k.factorial * S.card := by
  obtain ⟨-, hr8, -, -, h4r, hsn, -, -⟩ := s194_params hk
  have hrn : s194r k + (k - s194r k) = k := by omega
  let σ : Fin (s194r k) ⊕ Fin (k - s194r k) ≃ Fin k := finSumFinEquiv.trans (finCongr hrn)
  obtain ⟨hgc, hgs, hgN⟩ := S189a (s194r k) (by omega)
  obtain ⟨a, ha, ha4, ha1⟩ := s194_patterns hk
  obtain ⟨u, hu⟩ : ∃ u : Fin (s194s k) → Fin (k - s194r k), Function.Injective u :=
    ⟨fun j => ⟨j, by omega⟩, fun i j h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hb := S194b hk (RF := s189Gad (s194r k)) hgc hgs
    (fun v => le_trans (show s194r k - 3 ≤ s194r k - 1 by omega) (by convert hgN v))
    hu ha ha4 ha1
  obtain ⟨S, hS, hiso, hST⟩ := s194_transfer σ (s189Gad (s194r k))
    (univ.filter fun e : Fin (k - s194r k) × (Fin (s194r k) ⊕ Fin (k - s194r k)) → Bool =>
      s194A u a e ∧ S225Simple (s189G (s189Gad (s194r k)) e) none)
    (fun e he => (mem_filter.1 he).2.2)
  exact ⟨S, hS, hiso, hb.trans hST⟩

/-- `log₂ log₂ k ≥ 4` for `k ≥ 2^16`. -/
lemma s194_loglog {k : ℕ} (hk : 2 ^ 16 ≤ k) : 4 ≤ logb 2 (logb 2 k) := by
  have hk1 : (65536 : ℝ) ≤ k := by exact_mod_cast hk
  have hL : 16 ≤ logb 2 (k : ℝ) := by
    have := logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hk1
    rwa [show (65536 : ℝ) = 2 ^ (16 : ℝ) by norm_num, logb_rpow (by norm_num) (by norm_num)]
      at this
  have := logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hL
  rwa [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, logb_rpow (by norm_num) (by norm_num)] at this

/-- **Theorem 194(c), the lower bound**: for every `0 < p < 1` and `k ≥ 2^16` the number `N_k`
of relabelling classes (`s172Cls`) of axiom frames for `p` satisfies `2^{nk - 1.07n - 2} ≤ k! N_k`
and `log₂ N_k ≥ k² - k log₂ k - k log₂ log₂ k - 6k`. -/
theorem S194c_Nk {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {k : ℕ} (hk : 2 ^ 16 ≤ k) :
    (2 : ℝ) ^ (((k - s194r k : ℕ) : ℝ) * k - 1.07 * ((k - s194r k : ℕ) : ℝ) - 2) ≤
        k.factorial *
          Nat.card (Quotient (s172Cls fun e : s175L k => s168Axiom p (s198Frame e))) ∧
      (k : ℝ) ^ 2 - k * logb 2 k - k * logb 2 (logb 2 k) - 6 * k ≤
        logb 2 (Nat.card (Quotient (s172Cls fun e : s175L k => s168Axiom p (s198Frame e))) :
          ℝ) := by
  obtain ⟨S, hS, hiso, hmain⟩ := S194c_classes hk
  have hc := s195c_card_le_cls (fun e : s175L k => s168Axiom p (s198Frame e)) S
    (fun e he => S189d_axiom hp0 hp1 (by omega) (hS e he)) hiso
  set N := Nat.card (Quotient (s172Cls fun e : s175L k => s168Axiom p (s198Frame e)))
  have hcr : (S.card : ℝ) ≤ N := by exact_mod_cast hc
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have h1 := hmain.trans (mul_le_mul_of_nonneg_left hcr hf.le)
  refine ⟨h1, ?_⟩
  have hNpos : (0 : ℝ) < N := by
    by_contra h
    have h0 : (N : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg _)
    rw [h0, mul_zero] at h1
    have : (0 : ℝ) < 2 ^ (((k - s194r k : ℕ) : ℝ) * k - 1.07 * ((k - s194r k : ℕ) : ℝ) - 2) := by
      positivity
    linarith
  have hlog := logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h1
  rw [logb_rpow (by norm_num) (by norm_num), logb_mul hf.ne' hNpos.ne'] at hlog
  have hfac := s195c_log_factorial (k := k) (by omega)
  have hr := s194_r_log hk
  obtain ⟨-, -, -, -, h4r, -, -, -⟩ := s194_params hk
  have hn : (((k - s194r k : ℕ) : ℝ)) = k - s194r k := by rw [Nat.cast_sub (by omega)]
  rw [hn] at hlog
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hrk : (s194r k : ℝ) ≤ k := by exact_mod_cast (show s194r k ≤ k by omega)
  have hr0 : (0 : ℝ) ≤ s194r k := Nat.cast_nonneg _
  have hk1 : (65536 : ℝ) ≤ k := by exact_mod_cast hk
  have hmk : (s194r k : ℝ) * k ≤ (logb 2 (logb 2 k) + 5) * k := mul_le_mul_of_nonneg_right hr hk0
  have e1 : ((k : ℝ) - s194r k) * k = (k : ℝ) ^ 2 - s194r k * k := by ring
  have e2 : (logb 2 (logb 2 k) + 5) * k = k * logb 2 (logb 2 k) + 5 * k := by ring
  rw [e1] at hlog
  rw [e2] at hmk
  linarith only [hlog, hmk, hfac, hk1, hr0, hrk]

/-- `log₂ k! ≥ k log₂ k - 1.45 k` (from `k^k / k! ≤ e^k` and `ln 2 > 0.69`). -/
lemma s194_log_factorial_ge {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) * logb 2 k - 1.45 * k ≤ logb 2 (k.factorial : ℝ) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have h := Real.pow_div_factorial_le_exp (k : ℝ) hk0.le k
  rw [div_le_iff₀ hf] at h
  have hl := log_le_log (by positivity) h
  rw [log_pow, log_mul (exp_pos _).ne' hf.ne', log_exp] at hl
  have hl2 : 0.69 < log 2 := by linarith [log_two_gt_d9]
  unfold logb
  rw [mul_div_assoc', le_div_iff₀ (by linarith)]
  have : (k : ℝ) * log 2 * 1.45 ≥ k := by nlinarith
  have e : ((k : ℝ) * log k / log 2 - 1.45 * k) * log 2 = k * log k - 1.45 * k * log 2 := by
    field_simp
  rw [e]
  linarith

open Classical in
/-- **Theorem 194(c), the upper bound** (Theorem 172): for every `k ≥ 63` and every property `P`
of labelled frames, `log₂ N ≤ k² - k log₂ k + 3k` for the number `N` of relabelling classes of
frames with `P`. -/
theorem S194c_upper {k : ℕ} (hk : 63 ≤ k) (P : s175L k → Prop) :
    logb 2 (Nat.card (Quotient (s172Cls P)) : ℝ) ≤ (k : ℝ) ^ 2 - k * logb 2 k + 3 * k := by
  set N := Nat.card (Quotient (s172Cls P))
  set M := Nat.card (Quotient (s172Cls fun _ : s175L k => True))
  have hNM : N ≤ M := by
    refine Nat.card_le_card_of_injective
      (Quotient.lift (fun x => Quotient.mk (s172Cls fun _ : s175L k => True) ⟨x.1, trivial⟩)
        fun a b h => Quotient.sound (by obtain ⟨σ, hσ⟩ := h; exact ⟨σ, hσ⟩)) ?_
    intro x y h
    induction x using Quotient.ind
    induction y using Quotient.ind
    have h' := Quotient.exact h
    exact Quotient.sound (by obtain ⟨σ, hσ⟩ := h'; exact ⟨σ, hσ⟩)
  have hM := s195c_all_classes hk
  have hk0 : (0 : ℝ) < k := by have : (63 : ℝ) ≤ k := by exact_mod_cast hk
                               linarith
  have hfac := s194_log_factorial_ge (k := k) (by omega)
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hlogk : logb 2 (k : ℝ) ≤ k := by
    have h2 : (k : ℝ) ≤ 2 ^ (k : ℝ) := by
      rw [rpow_natCast]; exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
    have := logb_le_logb_of_le (b := 2) (by norm_num) hk0 h2
    rwa [logb_rpow (by norm_num) (by norm_num)] at this
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · rw [h0, Nat.cast_zero, logb_zero]
    nlinarith
  have hNr : (N : ℝ) * k.factorial ≤ 2 * 2 ^ (k * k) := by
    refine le_trans ?_ hM
    have : (N : ℝ) ≤ M := by exact_mod_cast hNM
    exact mul_le_mul_of_nonneg_right this hf.le
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hpos
  have hlog := logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hNr
  rw [logb_mul hNpos.ne' hf.ne', logb_mul (by norm_num) (by positivity),
    logb_self_eq_one (by norm_num), logb_pow, logb_self_eq_one (by norm_num)] at hlog
  push_cast at hlog
  have e : (k : ℝ) * k * 1 = k ^ 2 := by ring
  rw [e] at hlog
  have hk63 : (63 : ℝ) ≤ k := by exact_mod_cast hk
  linarith

/-- **Theorem 194(c), two-sided**: for every `0 < p < 1` and `k ≥ 2^16`,
`|log₂ N_k - (k² - k log₂ k)| ≤ 3 k log₂ log₂ k`, i.e.
`log₂ N_k = k² - k log₂ k - O(k log log k)`. -/
theorem S194c_two_sided {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {k : ℕ} (hk : 2 ^ 16 ≤ k) :
    |logb 2 (Nat.card (Quotient (s172Cls fun e : s175L k => s168Axiom p (s198Frame e))) : ℝ) -
        ((k : ℝ) ^ 2 - k * logb 2 k)| ≤ 3 * k * logb 2 (logb 2 k) := by
  have h1 := (S194c_Nk hp0 hp1 hk).2
  have h2 := S194c_upper (k := k) (by omega) fun e : s175L k => s168Axiom p (s198Frame e)
  have hL := s194_loglog hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h3 : (4 : ℝ) * k ≤ k * logb 2 (logb 2 k) := by nlinarith
  rw [abs_le]
  constructor <;> nlinarith

/-- **Theorem 194(c), the share**: for every `0 < p < 1` and `k ≥ 2^16` the relabelling classes
of axiom frames for `p` are at least a share `2^{-k log₂ log₂ k - 7k}` of all relabelling
classes. -/
theorem S194c_share {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {k : ℕ} (hk : 2 ^ 16 ≤ k) :
    (2 : ℝ) ^ (-(k * logb 2 (logb 2 k)) - 7 * k) ≤
      (Nat.card (Quotient (s172Cls fun e : s175L k => s168Axiom p (s198Frame e))) : ℝ) /
        Nat.card (Quotient (s172Cls fun _ : s175L k => True)) := by
  have hN := (S194c_Nk hp0 hp1 hk).1
  have hM := s195c_all_classes (k := k) (by omega)
  set N := (Nat.card (Quotient (s172Cls fun e : s175L k => s168Axiom p (s198Frame e))) : ℝ)
  set M := (Nat.card (Quotient (s172Cls fun _ : s175L k => True)) : ℝ)
  have hM0 : (0 : ℝ) < M := by
    have : 0 < Nat.card (Quotient (s172Cls fun _ : s175L k => True)) :=
      haveI : Nonempty (Quotient (s172Cls fun _ : s175L k => True)) :=
        ⟨Quotient.mk _ ⟨fun _ => false, trivial⟩⟩
      Nat.card_pos
    simp only [M]; exact_mod_cast this
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [le_div_iff₀ hM0]
  set c := -(k * logb 2 (logb 2 k)) - 7 * (k : ℝ)
  set E := ((k - s194r k : ℕ) : ℝ) * k - 1.07 * ((k - s194r k : ℕ) : ℝ) - 2
  -- `c + k² + 1 ≤ E`
  have hr := s194_r_log hk
  obtain ⟨-, -, -, -, h4r, -, -, -⟩ := s194_params hk
  have hn : (((k - s194r k : ℕ) : ℝ)) = k - s194r k := by rw [Nat.cast_sub (by omega)]
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hk1 : (65536 : ℝ) ≤ k := by exact_mod_cast hk
  have hr0 : (0 : ℝ) ≤ s194r k := Nat.cast_nonneg _
  have hmk : (s194r k : ℝ) * k ≤ (logb 2 (logb 2 k) + 5) * k := mul_le_mul_of_nonneg_right hr hk0
  have hcE : c + ((k * k : ℕ) : ℝ) + 1 ≤ E := by
    simp only [c, E, hn]
    push_cast
    nlinarith
  have e1 : (2 : ℝ) ^ c * (2 * 2 ^ (k * k)) = 2 ^ (c + ((k * k : ℕ) : ℝ) + 1) := by
    rw [rpow_add (by norm_num), rpow_add (by norm_num), rpow_natCast, rpow_one]; ring
  have h1 : (2 : ℝ) ^ c * (M * k.factorial) ≤ 2 ^ E := by
    calc (2 : ℝ) ^ c * (M * k.factorial) ≤ 2 ^ c * (2 * 2 ^ (k * k)) :=
          mul_le_mul_of_nonneg_left hM (by positivity)
      _ = 2 ^ (c + ((k * k : ℕ) : ℝ) + 1) := e1
      _ ≤ 2 ^ E := rpow_le_rpow_of_exponent_le (by norm_num) hcE
  have h2 : k.factorial * (2 ^ c * M) ≤ k.factorial * N := by
    have := h1.trans hN
    linarith
  exact le_of_mul_le_mul_left h2 hf

/-- **Theorem 194(c) from Theorem 195(c)**: for `k ≥ 2^18` the lower bound
`log₂ N_k ≥ k² - k log₂ k - k log₂ log₂ k - 6k` also follows from `S195c_Nk`. -/
theorem S194c_Nk_of_S195 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {k : ℕ} (hk : 2 ^ 18 ≤ k) :
    (k : ℝ) ^ 2 - k * logb 2 k - k * logb 2 (logb 2 k) - 6 * k ≤
      logb 2 (Nat.card (Quotient (s172Cls fun e : s175L k => s168Axiom p (s198Frame e))) :
        ℝ) := by
  have h := (S195c_Nk hp0 hp1 hk).2
  have hL := s194_loglog (k := k) (by omega)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have : (k : ℝ) ≤ k * logb 2 (logb 2 k) := by nlinarith
  linarith

end Modal
