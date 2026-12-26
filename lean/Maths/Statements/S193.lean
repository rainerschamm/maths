import Maths.Statements.S193b
import Maths.Statements.S195c

/-!
# S193 (monograph Theorem 10.35, `thm:gadget-log-k`): a gadget of `log₂ k + 14` points;
`2^{k² - 2k log₂ k - O(k)}` axiom classes

Notation of `Maths/Statements/S189Frame.lean` (the family `𝒲(𝓕, n)`, maps
`e : W × (V ⊕ W) → Bool`, the frame `s189G RF e`). Logarithms are to base `2`.
`𝒲₄(𝓕, n)` (`s193E1`): every point of `W` has arrows to at least four points of `V`.

**Theorem 193.** Let `k ≥ 2^10`, `m = ⌈log k⌉ + 14`, `n = k - m`, `𝓕` simple with `m`
non-central points and `|N(v)| ≥ m - 3` for every `v` (it exists by Theorem 189(a)).
(a) In a frame of `𝒲₄(𝓕, n)` no proper congruence has a block that contains a point of `V` and
  a point of `W` (for every simple `𝓕` with `|N(v)| ≥ m - 3`, every `m`, `n`). — `S193a`
  (`Maths/Statements/S193a.lean`), for every congruence with at least two blocks.
(b) `|𝒲₄(𝓕, n)| ≥ 2^{nk - m³/40960}`, and all but at most `2^{nk - k/8}` frames of `𝒲₄(𝓕, n)`
  are simple. — `S193b` (the book's form, `V = Fin m`, `W = Fin (k - m)`, `m = s193m k`), with
  the third statement of the statement file (at least `2^{nk - m³/40960 - 1}` frames of
  `𝒲(𝓕, n)` are simple); `S193b_general` for any finite `V`, `W` (`Maths/Statements/S193b.lean`).
(c) For every fixed `0 < p < 1` and `k ≥ 2^10`, `log N_k ≥ k² - 2k log k - 15k`. — `S193c_Nk`
  here, for the relabelling classes of axiom frames (`s172Cls`, as `S195c_Nk`), together with
  the intermediate bound `log N_k ≥ k(k - ⌈log k⌉ - 14) - m³/40960 - 1 - log k!` of the
  statement file, in the form `2^{nk - m³/40960 - 1} ≤ k! N_k`; `S193c_classes_log` gives the
  same bound for a set of pairwise non-isomorphic simple labelled frames.

**Proof of (c).** The book's: (b) for the explicit gadget `s189Gad m` of Theorem 189(a)
(`|N(v)| ≥ m - 1`); simple frames are axiom frames for every `p` (`S175a`); a class has at most
`k!` labelled frames (`s189_classes`); `log k! ≤ k log k - k` (`s195c_log_factorial`);
`m ≤ log k + 15` and `m³/40960 + 1 ≤ k` (from `m³ < 512 k`, `s193_m_props`).

**Not in this file.** The comparison with Theorem 172 (`log N_k ≤ k² - k log k + O(k)`) quoted
after (c) in the statement file is `S194c_upper` in `Maths/Statements/S194.lean` (`+ 3k`).

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Real Modal.S225 Modal.Random

open Classical in
/-- **Theorem 193(c)**, with a set of pairwise non-isomorphic simple labelled frames: for
`k ≥ 2^10` there is such a set `S` with `2^{nk - m³/40960 - 1} ≤ k! |S|` and
`log₂ |S| ≥ k² - 2k log₂ k - 15k` (`m = ⌈log₂ k⌉ + 14`, `n = k - m`). -/
theorem S193c_classes_log {k : ℕ} (hk : 2 ^ 10 ≤ k) :
    ∃ S : Finset (s175L k), (∀ e ∈ S, S225Simple (s198Frame e) none) ∧
      (∀ e ∈ S, ∀ e' ∈ S, (∃ f, FrameIso (s198Frame e) (s198Frame e') f) → e = e') ∧
      (2 : ℝ) ^ (((k - s193m k : ℕ) : ℝ) * k - (s193m k : ℝ) ^ 3 / 40960 - 1) ≤
        k.factorial * S.card ∧
      (k : ℝ) ^ 2 - 2 * k * logb 2 k - 15 * k ≤ logb 2 S.card := by
  obtain ⟨h24, h14, h512, hmk⟩ := s193_m_props hk
  rw [← s193m_eq] at h24 h14 h512 hmk
  set m := s193m k with hmdef
  set n := k - m with hndef
  have hmn : m + n = k := by omega
  let σ : Fin m ⊕ Fin n ≃ Fin k := finSumFinEquiv.trans (finCongr hmn)
  obtain ⟨-, hgs, hgN⟩ := S189a m (by omega)
  have hb := (S193b (k := k) hk (RF := s189Gad m) (s189Gad_central m) hgs
    (fun v => le_trans (show s193m k - 3 ≤ m - 1 by omega) (by convert hgN v))).2.2
  set G := univ.filter fun e : Fin n × (Fin m ⊕ Fin n) → Bool =>
    S225Simple (s189G (s189Gad m) e) none
  set T := G.image (s189Lab' σ (s189Gad m))
  have hTcard : T.card = G.card := card_image_of_injective _ (s189Lab'_inj σ _)
  have hTs : ∀ e ∈ T, S225Simple (s198Frame e) none := by
    intro e he
    obtain ⟨e0, he0, rfl⟩ := mem_image.1 he
    have := s189_simple_iso (Equiv.optionCongr σ) (s189Lab'_iso σ (s189Gad m) e0)
      (mem_filter.1 he0).2
    simpa using this
  obtain ⟨S, hSsub, hiso, hST⟩ := s189_classes T hTs
  have hmain : (2 : ℝ) ^ ((n : ℝ) * k - (m : ℝ) ^ 3 / 40960 - 1) ≤ k.factorial * S.card := by
    refine hb.trans ?_
    have : (G.card : ℝ) ≤ k.factorial * S.card := by
      rw [← hTcard]; exact_mod_cast hST
    exact this
  refine ⟨S, fun e he => hTs e (hSsub he), hiso, hmain, ?_⟩
  -- the logarithm
  have hk1 : (1024 : ℝ) ≤ k := by exact_mod_cast hk
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hSpos : (0 : ℝ) < S.card := by
    by_contra h
    have h0 : (S.card : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg _)
    rw [h0, mul_zero] at hmain
    have : (0 : ℝ) < 2 ^ ((n : ℝ) * k - (m : ℝ) ^ 3 / 40960 - 1) := by positivity
    linarith
  have hlog := logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hmain
  rw [logb_rpow (by norm_num) (by norm_num), logb_mul hf.ne' hSpos.ne'] at hlog
  have hfac := s195c_log_factorial (k := k) (by omega)
  -- `m ≤ log₂ k + 15`
  have hmL : (m : ℝ) ≤ logb 2 k + 15 := by
    have h1 : 2 ^ (Nat.clog 2 k - 1) < k := Nat.pow_pred_clog_lt_self 2 (by omega)
    have h2 : ((2 : ℝ) ^ (Nat.clog 2 k - 1)) < k := by exact_mod_cast h1
    have h3 : ((Nat.clog 2 k - 1 : ℕ) : ℝ) < logb 2 k := by
      rw [← rpow_natCast] at h2
      exact (lt_logb_iff_rpow_lt (by norm_num) (by linarith)).2 h2
    have h0 : 1 ≤ Nat.clog 2 k := Nat.clog_pos (by norm_num) (by omega)
    have h4 : m = (Nat.clog 2 k - 1) + 15 := by rw [hmdef, s193m_eq]; omega
    rw [h4]; push_cast; linarith
  have hm3 : (m : ℝ) ^ 3 < 512 * k := by exact_mod_cast h512
  have hn : (n : ℝ) = k - m := by rw [hndef, Nat.cast_sub hmk]
  rw [hn] at hlog
  have hk0 : (0 : ℝ) ≤ k := by linarith
  have hmk' : (m : ℝ) * k ≤ (logb 2 k + 15) * k := mul_le_mul_of_nonneg_right hmL hk0
  have e1 : ((k : ℝ) - m) * k = (k : ℝ) ^ 2 - m * k := by ring
  have e2 : (logb 2 k + 15) * k = k * logb 2 k + 15 * k := by ring
  rw [e1] at hlog
  rw [e2] at hmk'
  linarith only [hlog, hmk', hfac, hm3, hk1]

/-- **Theorem 193(c)**: for every `0 < p < 1` and `k ≥ 2^10` the number `N_k` of relabelling
classes (`s172Cls`) of axiom frames for `p` with `k` non-central points satisfies
`2^{k(k - m) - m³/40960 - 1} ≤ k! N_k` (`m = ⌈log₂ k⌉ + 14`) and
`log₂ N_k ≥ k² - 2k log₂ k - 15k`. -/
theorem S193c_Nk {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {k : ℕ} (hk : 2 ^ 10 ≤ k) :
    (2 : ℝ) ^ (((k - s193m k : ℕ) : ℝ) * k - (s193m k : ℝ) ^ 3 / 40960 - 1) ≤ k.factorial *
        Nat.card (Quotient (s172Cls fun e : s175L k => s168Axiom p (s198Frame e))) ∧
      (k : ℝ) ^ 2 - 2 * k * logb 2 k - 15 * k ≤
        logb 2 (Nat.card (Quotient (s172Cls fun e : s175L k => s168Axiom p (s198Frame e))) :
          ℝ) := by
  obtain ⟨S, hS, hiso, hmain, hlog⟩ := S193c_classes_log hk
  have hc := s195c_card_le_cls (fun e : s175L k => s168Axiom p (s198Frame e)) S
    (fun e he => S189d_axiom hp0 hp1 (by omega) (hS e he)) hiso
  have hcr : (S.card : ℝ) ≤ Nat.card (Quotient (s172Cls fun e : s175L k =>
      s168Axiom p (s198Frame e))) := by exact_mod_cast hc
  have hf : (0 : ℝ) ≤ k.factorial := Nat.cast_nonneg _
  refine ⟨hmain.trans (mul_le_mul_of_nonneg_left hcr hf), ?_⟩
  have hSpos : (0 : ℝ) < S.card := by
    by_contra h
    have h0 : (S.card : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg _)
    rw [h0, mul_zero] at hmain
    have : (0 : ℝ) < 2 ^ (((k - s193m k : ℕ) : ℝ) * k - (s193m k : ℝ) ^ 3 / 40960 - 1) := by
      positivity
    linarith
  exact hlog.trans (logb_le_logb_of_le (by norm_num) hSpos hcr)

end Modal
