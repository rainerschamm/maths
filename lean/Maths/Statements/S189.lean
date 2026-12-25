import Maths.Statements.S189Bad
import Maths.Statements.S189Arith
import Maths.Statements.S175Count

/-!
# S189 (monograph Theorem 10.32, `thm:gadget-two-log-k`): a gadget of `2 log₂ k + 33` points
suffices; `2^{k² - 3k log₂ k - O(k)}` axiom classes

Notation (§10 of the monograph, before Theorem 10.31). Logarithms are to base `2`. For a frame
`𝓕` (the *gadget*) with non-central points `V`, `|V| = m`, and a set `W` of `n` further points,
`k = m + n`, the family `𝒲(𝓕, n)` consists of the frames on `x`, `V ∪ W` whose restriction to
`V ∪ {x}` is `𝓕`, with no arrow from `V` to `W`, `x` central, and arbitrary arrows from the points
of `W` (`2^{nk}` frames). Here a member is given by `e : W × (V ⊕ W) → Bool` (the arrows from
`W`), and `s189G RF e` is the frame on `Option (V ⊕ W)` (central point `none`)
(`Maths/Statements/S189Frame.lean`). `N(v)`: the points of `V` to which `v` has no arrow. A frame
is *simple* (`S225Simple`) if it has no sink and no proper congruence; simple frames are axiom
frames for every `p` (Theorem 175(a), `S175a`).

**Theorem 189.**
(a) For every `m ≥ 1` there is a simple frame `𝓕*_m` with `m` non-central points and
  `|N(v)| ≥ m - 3` for every `v`. — `S189a_book`, `S189a` (`Maths/Statements/S189Gad.lean`):
  the explicit frame `s189Gad m`, with `|N(v)| ≥ m - 1`.
(b) Let `k ≥ 2^10`, `m = ⌈2 log k⌉ + 33`, `n = k - m`, `𝓕` simple with `m` non-central points and
  `|N(v)| ≥ m - 3`. Then at least `(1 - k^{-3}) 2^{nk}` frames of `𝒲(𝓕, n)` are simple.
  — `S189b` (the book's form, `V = Fin m`, `W = Fin (k - m)`, `m = s189m k`), and
  `S189b_general`: the same for any finite `V`, `W` (`W` linearly ordered) with
  `k = |V| + |W| ≥ 2^10` and `2^33 k² ≤ 2^{|V|}`, i.e. for every `m ≥ 2 log k + 33`.
(c) (Failure below `log k` points.) In `Maths/Statements/S189c.lean` (`S189c`, `S189c_axiom`),
  which imports this file; its last sentence is not formalised.
(d) For every `0 < p < 1` and `k ≥ 2^10` the number `N_k` of axiom classes with `k` non-central
  points satisfies `log N_k ≥ k(k - ⌈2 log k⌉ - 33) - 1 - log k! ≥ k² - 3k log k - 34k`.
  — `S189d`: there is a set `S` of labelled frames with `k` non-central points (`s175L k`, read
  by `s198Frame`), all simple, hence axiom frames for every `0 < p < 1` (`S189d_axiom`), pairwise
  non-isomorphic, with `2^{(k-m)k} ≤ 2 · k! · |S|` and `k² - 3k log k - 34k ≤ log |S|`.

**Proof, and how it differs from the book's.**
(a) is an explicit frame (`S189Gad.lean`). (b): the deterministic part is the book's (no sink;
the restriction of a congruence to `V ∪ {x}` is a congruence of `𝓕`, so a proper congruence
separates `V ∪ {x}`; (R1) to (R3)), in `S189Frame.lean`. The union bound is reorganised
(`S189Sums.lean`, `S189Bad.lean`): each congruence gives a *labelling* of `W` (block of its own;
least point of a larger pure block; anchored at `x`, at `v ∈ V` or at the least point of its
block), and the union is over all labellings, with weights per point instead of the book's count
of the divisions with given `d, d_P, b`; regime 1 is split into `4d ≤ k` (where `σ ≥ k/2` without
any condition) and `4d > k` with `|S| ≥ ⌈log k⌉ + 14`; regime 2 (`|S| < ⌈log k⌉ + 14`) uses the
coarse labelling (mixed, pure, `A_W`) and the arrows from the mixed points to all pure points (the
book: to the larger pure blocks, with `Q` chosen separately). The three parts are at most
`1/(256k³)`, `1/(1024k³)`, `3/(2^57 k³)` (`S189Arith.lean`; the book: `2^{-k/8} + 8k^{-5}`).
(d) as in the book, with `k! ≤ k^{k-1}` for `log k! ≤ k log k - 1` (the book uses
`log k! ≤ k log k - k`, which gives one more `k`; the stated bound `- 34k` holds either way), and
the classes counted as in Theorem 175(d) (`s175_iso_relabel`: an isomorphism onto a simple
labelled frame is a relabelling).

**Not formalised.** Here: part (c), which is in `S189c.lean`; the comparison with Theorem 172 in
(d). The statements of (b) and (d) are for `k ≥ 2^10` with the
book's explicit constants; nothing is asymptotic.

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Modal.S225 Modal.Random

/-! ## Simplicity is invariant under isomorphism -/

theorem s189_simple_iso {α β : Type*} {R : α → α → Prop} {R' : β → β → Prop} (f : α ≃ β)
    (hf : FrameIso R R' f) {x : α} (hs : S225Simple R x) : S225Simple R' (f x) := by
  refine ⟨fun y hy => ?_, fun s hc => ?_⟩
  · obtain ⟨z, hz, hn⟩ := hs.1 (f.symm y) (fun h => hy (by rw [← h, f.apply_symm_apply]))
    refine ⟨f z, fun h => hz (f.injective h), fun h => hn ?_⟩
    rw [hf, f.apply_symm_apply]; exact h
  · let s0 : Setoid α := ⟨fun a b => s (f a) (f b),
      ⟨fun a => s.refl _, fun h => s.symm h, fun h h' => s.trans h h'⟩⟩
    have hc0 : IsCongruence R s0 := by
      intro a a' b haa' hab
      obtain ⟨v, h1, h2⟩ := hc (f a) (f a') (f b) haa' ((hf a b).1 hab)
      refine ⟨f.symm v, ?_, ?_⟩
      · rw [hf, f.apply_symm_apply]; exact h1
      · show s (f b) (f (f.symm v)); rw [f.apply_symm_apply]; exact h2
    rcases hs.2 s0 hc0 with h | h
    · left
      intro u v
      have := h (f.symm u) (f.symm v)
      change s (f (f.symm u)) (f (f.symm v)) at this
      simpa using this
    · right
      intro u v huv
      have := h (f.symm u) (f.symm v) (by show s _ _; simpa using huv)
      simpa using congrArg f this

/-! ## (b), general form -/

open Classical in
/-- **Theorem 189(b)**, general form: for every gadget with `m ≥ 2 log k + 33` points. -/
theorem S189b_general {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [LinearOrder W]
    {RF : Option V → Option V → Prop} (hc : IsCentral RF none) (hs : S225Simple RF none)
    (hN : ∀ v, Fintype.card V - 3 ≤ (univ.filter fun u => ¬ RF (some v) (some u)).card)
    (hk : 1024 ≤ Fintype.card V + Fintype.card W)
    (hm : 2 ^ 33 * (Fintype.card V + Fintype.card W) ^ 2 ≤ 2 ^ Fintype.card V) :
    (1 - 1 / ((Fintype.card V + Fintype.card W : ℕ) : ℝ) ^ 3) *
        2 ^ (Fintype.card W * (Fintype.card V + Fintype.card W)) ≤
      ((univ.filter fun e : W × (V ⊕ W) → Bool => S225Simple (s189G RF e) none).card : ℝ) := by
  have hV : 0 < Fintype.card V := by
    by_contra h
    have h0 : Fintype.card V = 0 := by omega
    rw [h0, pow_zero] at hm
    have : 1 ≤ (0 + Fintype.card W) ^ 2 := Nat.one_le_pow _ _ (by omega)
    omega
  have : Nonempty V := Fintype.card_pos_iff.1 hV
  have hbad := s189_bad_count (W := W) hc hs hN (Nat.clog 2 (Fintype.card V + Fintype.card W) + 14)
    s189c0_nonneg s189c0_le_one s189c0_pow
  have htot := s189_total (m := Fintype.card V) (n := Fintype.card W) hk hm
  have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (W × (V ⊕ W) → Bool)))
    (fun e => S225Simple (s189G RF e) none)
  rw [card_univ, Fintype.card_fun, Fintype.card_bool] at hsplit
  have hN' : Fintype.card (W × (V ⊕ W)) = Fintype.card W * (Fintype.card V + Fintype.card W) := by
    rw [Fintype.card_prod, Fintype.card_sum]
  rw [hN'] at hsplit hbad
  have hsplitR : ((univ.filter fun e : W × (V ⊕ W) → Bool => S225Simple (s189G RF e) none).card
      : ℝ) + ((univ.filter fun e : W × (V ⊕ W) → Bool =>
        ¬ S225Simple (s189G RF e) none).card : ℝ) =
      2 ^ (Fintype.card W * (Fintype.card V + Fintype.card W)) := by exact_mod_cast hsplit
  have hpos : (0 : ℝ) ≤ 2 ^ (Fintype.card W * (Fintype.card V + Fintype.card W)) := by positivity
  have h2 := hbad.trans (mul_le_mul_of_nonneg_left htot hpos)
  push_cast at h2 ⊢
  nlinarith

/-! ## (b), the book's form -/

/-- The size of the gadget, `m = ⌈2 log₂ k⌉ + 33`. -/
noncomputable def s189m (k : ℕ) : ℕ := ⌈2 * Real.logb 2 k⌉₊ + 33

/-- `2^33 k² ≤ 2^m`, `m ≤ 2 log₂ k + 34` and `m ≤ k` for `k ≥ 2^10`. -/
theorem s189m_prop {k : ℕ} (hk : 2 ^ 10 ≤ k) :
    2 ^ 33 * k ^ 2 ≤ 2 ^ s189m k ∧ (s189m k : ℝ) ≤ 2 * Real.logb 2 k + 34 ∧ s189m k ≤ k := by
  have hk1 : (1024 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by linarith
  set x := Real.logb 2 (k : ℝ)
  have hx : (2 : ℝ) ^ x = k := Real.rpow_logb (by norm_num) (by norm_num) hkpos
  have hx0 : 0 ≤ x := Real.logb_nonneg (by norm_num) (by linarith)
  set c := ⌈2 * x⌉₊
  have hc1 : 2 * x ≤ c := Nat.le_ceil _
  have hc2 : (c : ℝ) < 2 * x + 1 := Nat.ceil_lt_add_one (by linarith)
  have hk2 : (2 : ℝ) ^ (2 * x) = (k : ℝ) ^ 2 := by
    rw [mul_comm, Real.rpow_mul (by norm_num), hx]; norm_cast
  have hlow : (k : ℝ) ^ 2 ≤ 2 ^ c := by
    rw [← hk2, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hc1
  have hup : (2 : ℝ) ^ c < 2 * (k : ℝ) ^ 2 := by
    rw [← hk2, ← Real.rpow_natCast]
    calc (2 : ℝ) ^ (c : ℝ) < 2 ^ (2 * x + 1) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hc2
      _ = 2 * 2 ^ (2 * x) := by rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
  refine ⟨?_, ?_, ?_⟩
  · have : (2 : ℝ) ^ 33 * (k : ℝ) ^ 2 ≤ 2 ^ (c + 33) := by
      rw [pow_add]; nlinarith
    show 2 ^ 33 * k ^ 2 ≤ 2 ^ (c + 33)
    exact_mod_cast this
  · show ((c + 33 : ℕ) : ℝ) ≤ 2 * x + 34
    push_cast; linarith
  · have hP := s189_pow_poly (k := k) hk
    have h1 : (2 : ℝ) ^ (c + 33) < 2 ^ k := by
      rw [pow_add]
      have hk20 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith
    have : c + 33 < k := by
      by_contra h
      have : (2 : ℝ) ^ k ≤ 2 ^ (c + 33) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    show c + 33 ≤ k
    omega

open Classical in
/-- **Theorem 189(b)**, the book's form: `k ≥ 2^10`, `m = ⌈2 log₂ k⌉ + 33`, `n = k - m`, `𝓕`
simple with `m` non-central points and `|N(v)| ≥ m - 3`: at least `(1 - k^{-3}) 2^{nk}` of the
`2^{nk}` frames of `𝒲(𝓕, n)` are simple. -/
theorem S189b {k : ℕ} (hk : 2 ^ 10 ≤ k)
    {RF : Option (Fin (s189m k)) → Option (Fin (s189m k)) → Prop}
    (hc : IsCentral RF none) (hs : S225Simple RF none)
    (hN : ∀ v, s189m k - 3 ≤ (univ.filter fun u => ¬ RF (some v) (some u)).card) :
    (1 - 1 / (k : ℝ) ^ 3) * 2 ^ ((k - s189m k) * k) ≤
      ((univ.filter fun e : Fin (k - s189m k) × (Fin (s189m k) ⊕ Fin (k - s189m k)) → Bool =>
        S225Simple (s189G RF e) none).card : ℝ) := by
  obtain ⟨hm1, -, hm3⟩ := s189m_prop hk
  have hmk : s189m k + (k - s189m k) = k := Nat.add_sub_cancel' hm3
  have := S189b_general (V := Fin (s189m k)) (W := Fin (k - s189m k)) hc hs
    (by simpa using hN) (by simp only [Fintype.card_fin]; omega)
    (by simp only [Fintype.card_fin]; rw [hmk]; exact hm1)
  simp only [Fintype.card_fin, hmk] at this
  convert this using 3

/-! ## (d) -/

/-- `k! ≤ k^{k-1}`. -/
lemma s189_factorial_le (k : ℕ) : k.factorial ≤ k ^ (k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, Nat.add_sub_cancel]
    rcases k with _ | k
    · simp
    · calc (k + 1 + 1) * (k + 1).factorial ≤ (k + 1 + 1) * (k + 1) ^ k := by
            gcongr; simpa using ih
        _ ≤ (k + 1 + 1) * (k + 1 + 1) ^ k := by gcongr; omega
        _ = (k + 1 + 1) ^ (k + 1) := by ring

/-- Classes of simple labelled frames: a set `T` of simple labelled frames contains a set of
pairwise non-isomorphic frames with `|T| ≤ k! |S|` (as in Theorem 175(d)). -/
theorem s189_classes {k : ℕ} (T : Finset (s175L k))
    (hT : ∀ e ∈ T, S225Simple (s198Frame e) none) :
    ∃ S ⊆ T, (∀ e ∈ S, ∀ e' ∈ S, (∃ f, FrameIso (s198Frame e) (s198Frame e') f) → e = e') ∧
      T.card ≤ k.factorial * S.card := by
  classical
  let mk : s175L k → Quotient (s175IsoSetoid k) := Quotient.mk _
  set Q := T.image mk with hQ
  have hfib : ∀ q ∈ Q, (T.filter fun e => mk e = q).card ≤ k.factorial := by
    intro q hq
    obtain ⟨e0, -, rfl⟩ := mem_image.1 hq
    have hsub : (T.filter fun e => mk e = mk e0) ⊆
        univ.image fun σ : Equiv.Perm (Fin k) => s175Relabel σ e0 := by
      intro e he
      obtain ⟨heT, hmk⟩ := mem_filter.1 he
      obtain ⟨f, hf⟩ := Quotient.exact hmk
      obtain ⟨σ, hσ⟩ := s175_iso_relabel (hT e heT) (s167_iso_symm f hf)
      exact mem_image.2 ⟨σ, mem_univ _, hσ.symm⟩
    refine (card_le_card hsub).trans (card_image_le.trans ?_)
    simp [card_univ, Fintype.card_perm]
  have hTQ := card_le_mul_card_image T k.factorial hfib
  let rep : Quotient (s175IsoSetoid k) → s175L k := fun q =>
    if h : ∃ e ∈ T, mk e = q then h.choose else fun _ => false
  have hrep : ∀ q ∈ Q, rep q ∈ T ∧ mk (rep q) = q := by
    intro q hq
    have h : ∃ e ∈ T, mk e = q := mem_image.1 hq
    simp only [rep, h, ↓reduceDIte]
    exact h.choose_spec
  refine ⟨Q.image rep, fun e he => ?_, fun e he e' he' hiso => ?_, ?_⟩
  · obtain ⟨q, hq, rfl⟩ := mem_image.1 he
    exact (hrep q hq).1
  · obtain ⟨q, hq, rfl⟩ := mem_image.1 he
    obtain ⟨q', hq', rfl⟩ := mem_image.1 he'
    have : mk (rep q) = mk (rep q') := Quotient.sound hiso
    rw [(hrep q hq).2, (hrep q' hq').2] at this
    rw [this]
  · have hcard : (Q.image rep).card = Q.card := by
      refine card_image_of_injOn fun q hq q' hq' h => ?_
      have := congrArg mk h
      simpa [(hrep q hq).2, (hrep q' hq').2] using this
    rw [hcard]
    exact hTQ

open Classical in
/-- The labelled frame on `Fin k` of a member of the family, through `σ : V ⊕ W ≃ Fin k`. -/
noncomputable def s189Lab' {V W : Type*} {k : ℕ} (σ : V ⊕ W ≃ Fin k)
    (RF : Option V → Option V → Prop) (e : W × (V ⊕ W) → Bool) : s175L k :=
  fun ij => decide (s189G RF e (some (σ.symm ij.1)) (some (σ.symm ij.2)))

lemma s189Lab'_iso {V W : Type*} {k : ℕ} (σ : V ⊕ W ≃ Fin k) (RF : Option V → Option V → Prop)
    (e : W × (V ⊕ W) → Bool) :
    FrameIso (s189G RF e) (s198Frame (s189Lab' σ RF e)) (Equiv.optionCongr σ) := by
  intro u v
  rcases u with _ | a <;> rcases v with _ | b
  · exact iff_of_true trivial trivial
  · exact iff_of_true (by rcases b with _ | _ <;> trivial) trivial
  · exact iff_of_true (by rcases a with _ | _ <;> trivial) trivial
  · simp [s198Frame, s189Lab']

lemma s189Lab'_inj {V W : Type*} {k : ℕ} (σ : V ⊕ W ≃ Fin k) (RF : Option V → Option V → Prop) :
    Function.Injective (s189Lab' (W := W) σ RF) := by
  intro e e' h
  funext j
  obtain ⟨w, c⟩ := j
  have := congrFun h (σ (.inr w), σ c)
  simp only [s189Lab', Equiv.symm_apply_apply] at this
  have h' : (e (w, c) = true) ↔ (e' (w, c) = true) := by
    simpa [s189G] using this
  cases he : e (w, c) <;> cases he' : e' (w, c) <;> simp_all

lemma s189_half_le {k : ℕ} (hk : 2 ^ 10 ≤ k) : (1 : ℝ) / 2 ≤ 1 - 1 / (k : ℝ) ^ 3 := by
  have hk1 : (1024 : ℝ) ≤ k := by exact_mod_cast hk
  have : (2 : ℝ) ≤ (k : ℝ) ^ 3 := by
    have : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ (by linarith)
    nlinarith
  have : 1 / (k : ℝ) ^ 3 ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
  linarith

open Classical in
/-- **Theorem 189(d)**, for any gadget size `m` with `2^33 k² ≤ 2^m` and `m ≤ 2 log₂ k + 34`. -/
theorem S189d_general {k m n : ℕ} (hk : 2 ^ 10 ≤ k) (hmn : m + n = k)
    (hm1 : 2 ^ 33 * k ^ 2 ≤ 2 ^ m) (hm2 : (m : ℝ) ≤ 2 * Real.logb 2 k + 34) :
    ∃ S : Finset (s175L k), (∀ e ∈ S, S225Simple (s198Frame e) none) ∧
      (∀ e ∈ S, ∀ e' ∈ S, (∃ f, FrameIso (s198Frame e) (s198Frame e') f) → e = e') ∧
      2 ^ (n * k) ≤ 2 * k.factorial * S.card ∧
      (k : ℝ) ^ 2 - 3 * k * Real.logb 2 k - 34 * k ≤ Real.logb 2 S.card := by
  have hm3 : m ≤ k := by omega
  have hm1' : 1 ≤ m := by
    by_contra h
    have h0 : m = 0 := by omega
    rw [h0, pow_zero] at hm1
    have : 1 ≤ k ^ 2 := Nat.one_le_pow _ _ (by omega)
    omega
  let σ : Fin m ⊕ Fin n ≃ Fin k := finSumFinEquiv.trans (finCongr hmn)
  obtain ⟨hgc, hgs, hgN⟩ := S189a m hm1'
  have hb0 := S189b_general (V := Fin m) (W := Fin n) (s189Gad_central m) hgs
    (fun v => le_trans
      (show Fintype.card (Fin m) - 3 ≤ m - 1 by simp only [Fintype.card_fin]; omega)
      (by convert hgN v))
    (by simp only [Fintype.card_fin]; omega)
    (by simp only [Fintype.card_fin]; rw [hmn]; exact hm1)
  have hb : (1 - 1 / (k : ℝ) ^ 3) * 2 ^ (n * k) ≤
      ((univ.filter fun e : Fin n × (Fin m ⊕ Fin n) → Bool =>
        S225Simple (s189G (s189Gad m) e) none).card : ℝ) := by
    simp only [Fintype.card_fin, hmn] at hb0
    exact hb0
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
  have hk1 : (1024 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by linarith
  -- `2^{nk} ≤ 2 |T|`
  have hT2 : (2 : ℝ) ^ (n * k) ≤ 2 * T.card := by
    rw [hTcard]
    have h3 := s189_half_le hk
    have hpos : (0 : ℝ) ≤ 2 ^ (n * k) := by positivity
    have := (mul_le_mul_of_nonneg_right h3 hpos).trans hb
    linarith only [this]
  have hmain : 2 ^ (n * k) ≤ 2 * k.factorial * S.card := by
    have : (2 : ℝ) ^ (n * k) ≤ 2 * k.factorial * S.card := by
      calc (2 : ℝ) ^ (n * k) ≤ 2 * T.card := hT2
        _ ≤ 2 * (k.factorial * S.card) := by gcongr; exact_mod_cast hST
        _ = 2 * k.factorial * S.card := by ring
    exact_mod_cast this
  refine ⟨S, fun e he => hTs e (hSsub he), hiso, hmain, ?_⟩
  -- the logarithm
  set L := Real.logb 2 (k : ℝ)
  have hL1 : 1 ≤ L := by
    rw [show (1 : ℝ) = Real.logb 2 2 from (Real.logb_self_eq_one (by norm_num)).symm]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
  have hfac : (k.factorial : ℝ) ≤ (k : ℝ) ^ (k - 1) := by exact_mod_cast s189_factorial_le k
  have hR : (2 : ℝ) ^ (n * k) ≤ 2 * (k : ℝ) ^ (k - 1) * S.card := by
    have : (2 : ℝ) ^ (n * k) ≤ 2 * k.factorial * S.card := by exact_mod_cast hmain
    exact this.trans (by gcongr)
  have hSpos : (0 : ℝ) < S.card := by
    by_contra h
    have h0 : (S.card : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg _)
    rw [h0, mul_zero] at hR
    have : (0 : ℝ) < 2 ^ (n * k) := by positivity
    linarith
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hR
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity)
    (by positivity), Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hlog
  have hk1' : 1 ≤ k := by omega
  have hcast1 : ((k - 1 : ℕ) : ℝ) = k - 1 := by rw [Nat.cast_sub hk1']; simp
  have hcast2 : ((n * k : ℕ) : ℝ) = (k - m) * k := by
    have hn : (n : ℝ) = k - m := by rw [← hmn]; push_cast; ring
    rw [Nat.cast_mul, hn]
  rw [hcast1, hcast2] at hlog
  have hmL : (m : ℝ) ≤ 2 * L + 34 := hm2
  nlinarith

/-- **Theorem 189(d)**, the book's form: `m = ⌈2 log₂ k⌉ + 33`. -/
theorem S189d {k : ℕ} (hk : 2 ^ 10 ≤ k) :
    ∃ S : Finset (s175L k), (∀ e ∈ S, S225Simple (s198Frame e) none) ∧
      (∀ e ∈ S, ∀ e' ∈ S, (∃ f, FrameIso (s198Frame e) (s198Frame e') f) → e = e') ∧
      2 ^ ((k - s189m k) * k) ≤ 2 * k.factorial * S.card ∧
      (k : ℝ) ^ 2 - 3 * k * Real.logb 2 k - 34 * k ≤ Real.logb 2 S.card := by
  obtain ⟨hm1, hm2, hm3⟩ := s189m_prop hk
  exact S189d_general hk (Nat.add_sub_cancel' hm3) hm1 hm2

/-- **Theorem 189(d)**: the frames of `S189d` are axiom frames for every `0 < p < 1`, so the
number of axiom classes with `k` non-central points is at least `|S|`. -/
theorem S189d_axiom {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {k : ℕ} (hk : 1 ≤ k) {e : s175L k}
    (hs : S225Simple (s198Frame e) none) : s168Axiom p (s198Frame e) :=
  S175a hp0 hp1 (s198Frame_central e) ⟨some ⟨0, hk⟩, by simp⟩ hs

end Modal
