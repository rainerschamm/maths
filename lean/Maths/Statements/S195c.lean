import Maths.Statements.S195
import Maths.Statements.S199d
import Maths.Statements.S172Class

/-!
# S195(c), the classes (monograph Theorem 10.37(c))

**Theorem 195(c).** For every fixed `0 < p < 1` and `k ≥ 2^18` the number `N_k` of axiom classes
with `k` non-central points satisfies `log N_k ≥ k² - k log k - 7k`; the share of the axiom
frames among the `2^{k²}` labelled frames is at least `2^{-7.82k}` (`S195c_share`, in
`Maths/Statements/S195.lean`, for the simple frames); the share of the axiom classes among all
classes is at least `2^{-8k}` for large `k`. Logarithms to base 2.

**Which classes.** Labelled frames are `e : Fin k × Fin k → Bool` read as `s198Frame e` (central
point `none`). Three countings are used, all for the same frames:
* a set `S` of labelled frames that are *pairwise non-isomorphic* (no `FrameIso` at all between
  distinct members, the central point may move), as in `S199d_classes`: `S195c_classes_log`;
* the *relabelling classes* `Quotient (s172Cls P)` of `S172Class.lean` (`e ~ e'` iff
  `e' = s175Relabel σ e` for a permutation `σ` of the non-central points), `P` = axiom frame for
  `p`: `S195c_Nk` gives `log₂ Nat.card ≥ k² - k log₂ k - 7k`, and `S195c_class_share` gives the
  share `Nat.card (Quotient (s172Cls Ax)) / Nat.card (Quotient (s172Cls True)) ≥ 2^{-8k}`;
* the *isomorphism classes* (`s175IsoSetoid`): `s195cIsoN P` is the number of isomorphism classes
  of labelled frames that contain a frame with `P`; `S195c_iso_share` gives
  `s195cIsoN Ax / s195cIsoN True ≥ 2^{-8k}` and `log₂ s195cIsoN Ax ≥ k² - k log₂ k - 7k`.
The frames counted are the simple frames of `ℬ` of Theorem 195(b) for the explicit choice of
`S195b_std`; they are axiom frames for every `0 < p < 1` (Theorem 175(a)).

**Proof.** The book's. An isomorphism onto a labelled frame without a sink fixes the central
point (`s195c_iso_relabel`, the argument of `s175_iso_relabel` with only the absence of a sink),
so a class contains at most `k!` of the frames, and `2^k k! ≤ k^k` for `k ≥ 6`
(`s195c_factorial`, the book's `log k! ≤ k log k - k`). For the share of the classes: Burnside
(`s172_classes_gen`) gives `#classes · k! ≤ 2^{k²} (1 + ε_k)`, and `ε_k ≤ 1` for `k ≥ 63`
(`s195c_eps_le`); the book uses `2^{k²}/k! (1 + o(1))` and "large `k`"; here `k ≥ 2^18`.

**Deviations.** The share of the classes is proved for `k ≥ 2^18`, not only for large `k`. The
proof gives `log₂ |S| ≥ k² - k log₂ k - 6.82k` (`s195c_log_of`); `- 7k` is what is stated, as in
the book.

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Real Modal.S225

variable {k : ℕ}

/-- An isomorphism onto a labelled frame in which every non-central point has a non-central
non-predecessor (no sink) fixes the central point, so it is a relabelling. -/
lemma s195c_iso_relabel {e e' : s175L k} (hs : ∀ i, ∃ j, e' (j, i) = false)
    {f : Option (Fin k) ≃ Option (Fin k)} (hf : FrameIso (s198Frame e) (s198Frame e') f) :
    ∃ σ, e' = s175Relabel σ e := by
  have hfn : f none = none := by
    by_contra hne
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hne
    obtain ⟨j, hj⟩ := hs y
    have := (hf (f.symm (some j)) none).1 (by cases f.symm (some j) <;> trivial)
    rw [Equiv.apply_symm_apply, hy] at this
    change e' (j, y) = true at this
    rw [hj] at this
    exact Bool.noConfusion this
  have hsome : ∀ i, ∃ j, f (some i) = some j := by
    intro i
    apply Option.ne_none_iff_exists'.1
    intro h
    rw [← hfn] at h
    exact Option.some_ne_none i (f.injective h)
  refine ⟨Equiv.removeNone f, funext fun ij => ?_⟩
  obtain ⟨a, b⟩ := ij
  set σ := Equiv.removeNone f
  have hσ : ∀ i, f (some i) = some (σ i) := fun i => (Equiv.removeNone_some f (hsome i)).symm
  have := hf (some (σ.symm a)) (some (σ.symm b))
  rw [hσ, hσ, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
  simp only [s198Frame] at this
  simp only [s175Relabel]
  exact Bool.eq_iff_iff.2 this.symm

/-- Relabelling gives an isomorphism. -/
lemma s195c_relabel_iso (σ : Equiv.Perm (Fin k)) (e : s175L k) :
    FrameIso (s198Frame e) (s198Frame (s175Relabel σ e)) (Equiv.optionCongr σ) := by
  intro u v
  cases u <;> cases v <;> simp [s198Frame, s175Relabel]

/-- **Passage to classes**: from a set `T` of labelled frames without a sink, a subset `S` of
pairwise non-isomorphic frames with `|T| ≤ k! |S|`. -/
theorem s195c_classes_of (T : Finset (s175L k)) (hT : ∀ e ∈ T, ∀ i, ∃ j, e (j, i) = false) :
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
      obtain ⟨σ, hσ⟩ := s195c_iso_relabel (hT e heT) (s167_iso_symm f hf)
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

/-- A set of pairwise non-isomorphic frames with `P` injects into the relabelling classes. -/
lemma s195c_card_le_cls (P : s175L k → Prop) (S : Finset (s175L k)) (hP : ∀ e ∈ S, P e)
    (hS : ∀ e ∈ S, ∀ e' ∈ S, (∃ f, FrameIso (s198Frame e) (s198Frame e') f) → e = e') :
    S.card ≤ Nat.card (Quotient (s172Cls P)) := by
  classical
  let g : S → Quotient (s172Cls P) := fun x => Quotient.mk _ ⟨x.1, hP x.1 x.2⟩
  have hg : Function.Injective g := by
    intro x y hxy
    obtain ⟨σ, hσ⟩ := Quotient.exact hxy
    refine Subtype.ext (hS x.1 x.2 y.1 y.2 ⟨Equiv.optionCongr σ, ?_⟩)
    have := s195c_relabel_iso σ x.1
    rwa [hσ] at this
  have := Nat.card_le_card_of_injective g hg
  rwa [Nat.card_eq_fintype_card, Fintype.card_coe] at this

/-- The number of isomorphism classes of labelled frames that contain a frame with `P`. -/
noncomputable def s195cIsoN (P : s175L k → Prop) : ℕ := by
  classical
  exact ((univ.filter P).image (Quotient.mk (s175IsoSetoid k))).card

/-- A set of pairwise non-isomorphic frames with `P` gives as many isomorphism classes. -/
lemma s195c_card_le_iso (P : s175L k → Prop) (S : Finset (s175L k)) (hP : ∀ e ∈ S, P e)
    (hS : ∀ e ∈ S, ∀ e' ∈ S, (∃ f, FrameIso (s198Frame e) (s198Frame e') f) → e = e') :
    S.card ≤ s195cIsoN P := by
  classical
  unfold s195cIsoN
  have hinj : Set.InjOn (Quotient.mk (s175IsoSetoid k)) S := fun e he e' he' h =>
    hS e he e' he' (Quotient.exact h)
  rw [← card_image_of_injOn hinj]
  exact card_le_card (image_subset_image (s₁ := S) (s₂ := univ.filter P)
    fun e he => mem_filter.2 ⟨mem_univ _, hP e he⟩)

/-- There are at most as many isomorphism classes as relabelling classes. -/
lemma s195c_iso_le_cls :
    s195cIsoN (fun _ : s175L k => True) ≤
      Nat.card (Quotient (s172Cls fun _ : s175L k => True)) := by
  classical
  unfold s195cIsoN
  let g : Quotient (s172Cls fun _ : s175L k => True) → Quotient (s175IsoSetoid k) :=
    Quotient.lift (fun x => Quotient.mk _ x.1) fun x y ⟨σ, hσ⟩ =>
      Quotient.sound ⟨Equiv.optionCongr σ, by
        have := s195c_relabel_iso σ x.1
        rwa [hσ] at this⟩
  have hsub : (univ.filter fun _ : s175L k => True).image (Quotient.mk (s175IsoSetoid k)) ⊆
      univ.image g := by
    intro q hq
    obtain ⟨e, -, rfl⟩ := mem_image.1 hq
    exact mem_image.2 ⟨Quotient.mk _ ⟨e, trivial⟩, mem_univ _, rfl⟩
  have h1 := card_le_card hsub
  have h2 : (univ.image g).card ≤ (univ : Finset (Quotient (s172Cls
      fun _ : s175L k => True))).card := card_image_le
  rw [card_univ] at h2
  rw [Nat.card_eq_fintype_card]
  convert h1.trans h2

/-- `2^k k! ≤ k^k` for `k ≥ 6` (so `log₂ k! ≤ k log₂ k - k`). -/
lemma s195c_factorial {k : ℕ} (hk : 6 ≤ k) : 2 ^ k * k.factorial ≤ k ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have hb : 2 * n ^ n ≤ (n + 1) ^ n := by
      have h1 : (2 : ℝ) ≤ (1 + 1 / (n : ℝ)) ^ n := by
        have := one_add_mul_le_pow (a := 1 / (n : ℝ)) (by
          have : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
          linarith) n
        have hn0 : (n : ℝ) ≠ 0 := by
          have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
          exact this.ne'
        rw [mul_one_div_cancel hn0] at this
        linarith
      have h2 : ((n + 1 : ℕ) : ℝ) ^ n = (n : ℝ) ^ n * (1 + 1 / (n : ℝ)) ^ n := by
        rw [← mul_pow]
        have hn0 : (n : ℝ) ≠ 0 := by
          have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
          exact this.ne'
        congr 1
        push_cast
        field_simp
      have h3 : ((2 * n ^ n : ℕ) : ℝ) ≤ ((n + 1) ^ n : ℕ) := by
        push_cast
        rw [← Nat.cast_succ, h2]
        have : (0 : ℝ) ≤ (n : ℝ) ^ n := by positivity
        nlinarith
      exact_mod_cast h3
    rw [pow_succ, Nat.factorial_succ, pow_succ (n + 1)]
    calc 2 ^ n * 2 * ((n + 1) * n.factorial) = (n + 1) * 2 * (2 ^ n * n.factorial) := by ring
      _ ≤ (n + 1) * 2 * n ^ n := by gcongr
      _ = (n + 1) * (2 * n ^ n) := by ring
      _ ≤ (n + 1) * (n + 1) ^ n := by gcongr
      _ = (n + 1) ^ n * (n + 1) := by ring

/-- `log₂ k! ≤ k log₂ k - k` for `k ≥ 6`. -/
lemma s195c_log_factorial {k : ℕ} (hk : 6 ≤ k) :
    logb 2 (k.factorial : ℝ) ≤ k * logb 2 k - k := by
  have h := s195c_factorial hk
  have hr : (2 : ℝ) ^ k * k.factorial ≤ (k : ℝ) ^ k := by exact_mod_cast h
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hl := logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hr
  rw [logb_mul (by positivity) hf.ne', logb_pow, logb_pow, logb_self_eq_one (by norm_num)] at hl
  linarith

/-- `2 (3m+3)² ≤ 2^m` for `m ≥ 20`. -/
lemma s195c_pow_ge {m : ℕ} (hm : 20 ≤ m) : 2 * (3 * m + 3) ^ 2 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ]
    have : (3 * (n + 1) + 3) ^ 2 ≤ 2 * (3 * n + 3) ^ 2 := by nlinarith
    calc 2 * (3 * (n + 1) + 3) ^ 2 ≤ 2 * (2 * (3 * n + 3) ^ 2) := by gcongr
      _ = 2 * (3 * n + 3) ^ 2 * 2 := by ring
      _ ≤ 2 ^ n * 2 := by gcongr

/-- `ε_k ≤ 1` for `k ≥ 63`. -/
lemma s195c_eps_le {k : ℕ} (hk : 63 ≤ k) : s172Eps k ≤ 1 := by
  set m := (k - 1) / 3 with hm
  set y := (1 / 2 : ℝ) ^ m with hy
  have hm20 : 20 ≤ m := by omega
  have hkm : k ≤ 3 * m + 3 := by omega
  have h2 : (2 : ℝ) * (k : ℝ) ^ 2 ≤ 2 ^ m := by
    have := s195c_pow_ge hm20
    have h' : 2 * k ^ 2 ≤ 2 ^ m := le_trans (by gcongr) this
    exact_mod_cast h'
  have hy0 : 0 ≤ y := by positivity
  have hx : (k : ℝ) * (k * y) ≤ 1 / 2 := by
    have : (2 : ℝ) ^ m * y = 1 := by rw [hy, ← mul_pow]; norm_num
    nlinarith
  have h1 : (k * y + 1) ^ k ≤ exp ((k : ℝ) * (k * y)) := by
    calc (k * y + 1) ^ k ≤ exp (k * y) ^ k :=
          pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp ((k : ℝ) * y)]) _
      _ = exp ((k : ℝ) * (k * y)) := by rw [← exp_natCast_mul]
  have he : exp ((k : ℝ) * (k * y)) ≤ 2 := by
    have h3 : exp ((k : ℝ) * (k * y)) ≤ exp (1 / 2) := exp_le_exp.2 hx
    have h4 : exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
      rw [← exp_natCast_mul]
      have := exp_one_lt_d9
      norm_num at this ⊢
      linarith
    have h5 : exp (1 / 2 : ℝ) ≤ 2 := (pow_le_pow_iff_left₀ (by positivity) (by norm_num)
      (by norm_num)).1 h4
    linarith
  unfold s172Eps
  rw [← hm, ← hy] at *
  linarith

open Classical in
/-- The relabelling classes of all labelled frames: `#classes · k! ≤ 2^{k²+1}` for `k ≥ 63`. -/
lemma s195c_all_classes {k : ℕ} (hk : 63 ≤ k) :
    (Nat.card (Quotient (s172Cls fun _ : s175L k => True)) : ℝ) * k.factorial ≤
      2 * 2 ^ (k * k) := by
  obtain ⟨h1, -⟩ := s172_classes_gen (k := k) (X := fun _ => True) (A := fun _ => True)
    s172_diag_true s172_inv_true s172_inv_true (fun _ _ => trivial)
  have hT : ((univ.filter fun _ : Fin k × Fin k → Bool => True).card : ℝ) = 2 ^ (k * k) := by
    rw [filter_true_of_mem (fun _ _ => trivial), card_univ, Fintype.card_fun,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    push_cast; ring
  rw [hT] at h1
  have he := s195c_eps_le hk
  have hN : (0 : ℝ) < 2 ^ (k * k) := by positivity
  nlinarith

open Classical in
/-- The simple frames of `ℬ` (explicit choice of `S195b_std`), as a `Finset`. -/
noncomputable def s195cT (k : ℕ) (hk : 2 ^ 18 ≤ k) : Finset (s175L k) :=
  univ.filter fun e : Fin k × Fin k → Bool =>
    s195T (s195S k) s195bStd (s195cvStd (s195H k)) s195GStd (s195_hk hk) e

lemma s195c_T_simple {k : ℕ} (hk : 2 ^ 18 ≤ k) {e : s175L k} (he : e ∈ s195cT k hk) :
    S225Simple (s198Frame e) none := by
  classical
  unfold s195cT at he
  exact (mem_filter.1 he).2.2.1

/-- A simple labelled frame has no sink. -/
lemma s195c_nosink_of_simple {e : s175L k} (hs : S225Simple (s198Frame e) none) (i : Fin k) :
    ∃ j, e (j, i) = false := by
  obtain ⟨y, hy, hn⟩ := hs.1 (some i) (by simp)
  rcases y with _ | j
  · exact absurd rfl hy
  · exact ⟨j, by simpa [s198Frame] using hn⟩

/-- The key inequality: `k² - 7.82k ≤ log₂ (k! |S|)` gives `log₂ |S| ≥ k² - k log₂ k - 6.82k`. -/
lemma s195c_log_of {k : ℕ} (hk : 6 ≤ k) {c : ℝ} {S : ℕ}
    (h : (2 : ℝ) ^ ((k : ℝ) ^ 2 - c * k) ≤ (k.factorial : ℝ) * S) :
    (k : ℝ) ^ 2 - k * logb 2 k - (c - 1) * k ≤ logb 2 (S : ℝ) ∧ (0 : ℝ) < S := by
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hpos : (0 : ℝ) < k.factorial * S := lt_of_lt_of_le (by positivity) h
  have hS : (0 : ℝ) < S := by
    by_contra h0
    have : (S : ℝ) = 0 := le_antisymm (not_lt.1 h0) (Nat.cast_nonneg _)
    rw [this, mul_zero] at hpos
    exact lt_irrefl _ hpos
  have h3 := logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h
  rw [logb_rpow (by norm_num) (by norm_num), logb_mul hf.ne' hS.ne'] at h3
  have := s195c_log_factorial hk
  exact ⟨by linarith, hS⟩

/-- **Theorem 195(c), `log N_k ≥ k² - k log k - 7k`, with pairwise non-isomorphic frames**: for
`k ≥ 2^18` there is a set `S` of pairwise non-isomorphic labelled simple frames, each an axiom
frame for every `0 < p < 1`, with `log₂ |S| ≥ k² - k log₂ k - 7k`. -/
theorem S195c_classes_log {k : ℕ} (hk : 2 ^ 18 ≤ k) :
    ∃ S : Finset (s175L k), (∀ e ∈ S, S225Simple (s198Frame e) none ∧
        ∀ p : ℝ, 0 < p → p < 1 → s168Axiom p (s198Frame e)) ∧
      (∀ e ∈ S, ∀ e' ∈ S, (∃ f, FrameIso (s198Frame e) (s198Frame e') f) → e = e') ∧
      (k : ℝ) ^ 2 - k * logb 2 k - 7 * k ≤ logb 2 (S.card : ℝ) := by
  obtain ⟨S, hST, hS1, hS2⟩ := s195c_classes_of (s195cT k hk)
    fun e he => s195c_nosink_of_simple (s195c_T_simple hk he)
  refine ⟨S, fun e he => ?_, hS1, ?_⟩
  · have hs := s195c_T_simple hk (hST he)
    exact ⟨hs, fun p hp0 hp1 =>
      S175a hp0 hp1 (s198Frame_central e) ⟨some ⟨0, by omega⟩, by simp⟩ hs⟩
  · have h1 : (2 : ℝ) ^ ((k : ℝ) ^ 2 - 7.82 * k) ≤ (s195cT k hk).card := by
      unfold s195cT; exact S195b_std hk (s195_hk hk)
    have h2 : ((s195cT k hk).card : ℝ) ≤ k.factorial * S.card := by exact_mod_cast hS2
    obtain ⟨h3, -⟩ := s195c_log_of (c := 7.82) (by omega) (h1.trans h2)
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith

/-- **Theorem 195(c), the relabelling classes**: for `0 < p < 1` and `k ≥ 2^18` the number of
relabelling classes (`s172Cls`) of axiom frames for `p` satisfies
`log₂ N ≥ k² - k log₂ k - 7k`, and `2^{k²-7.82k} ≤ k! N`. -/
theorem S195c_Nk {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {k : ℕ} (hk : 2 ^ 18 ≤ k) :
    (2 : ℝ) ^ ((k : ℝ) ^ 2 - 7.82 * k) ≤ k.factorial *
        Nat.card (Quotient (s172Cls fun e : s175L k => s168Axiom p (s198Frame e))) ∧
      (k : ℝ) ^ 2 - k * logb 2 k - 7 * k ≤
        logb 2 (Nat.card (Quotient (s172Cls fun e : s175L k => s168Axiom p (s198Frame e))) :
          ℝ) := by
  obtain ⟨S, hST, hS1, hS2⟩ := s195c_classes_of (s195cT k hk)
    fun e he => s195c_nosink_of_simple (s195c_T_simple hk he)
  have hc := s195c_card_le_cls (fun e : s175L k => s168Axiom p (s198Frame e)) S
    (fun e he => S175a hp0 hp1 (s198Frame_central e) ⟨some ⟨0, by omega⟩, by simp⟩
      (s195c_T_simple hk (hST he))) hS1
  have h1 : (2 : ℝ) ^ ((k : ℝ) ^ 2 - 7.82 * k) ≤ (s195cT k hk).card := by
    unfold s195cT; exact S195b_std hk (s195_hk hk)
  have h2 : ((s195cT k hk).card : ℝ) ≤ k.factorial * S.card := by exact_mod_cast hS2
  have hcr : (S.card : ℝ) ≤ Nat.card (Quotient (s172Cls fun e : s175L k =>
      s168Axiom p (s198Frame e))) := by exact_mod_cast hc
  have hf : (0 : ℝ) ≤ k.factorial := Nat.cast_nonneg _
  have h4 := h1.trans (h2.trans (mul_le_mul_of_nonneg_left hcr hf))
  refine ⟨h4, ?_⟩
  obtain ⟨h3, -⟩ := s195c_log_of (c := 7.82) (by omega) h4
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  linarith

/-- From `2^{k²-7.82k} ≤ k! N` and `M k! ≤ 2 · 2^{k²}`: `N / M ≥ 2^{-8k}` for `k ≥ 6`. -/
lemma s195c_share_of {k : ℕ} (hk : 6 ≤ k) {N M : ℝ} (hM : 0 < M)
    (hN : (2 : ℝ) ^ ((k : ℝ) ^ 2 - 7.82 * k) ≤ k.factorial * N)
    (hMk : M * k.factorial ≤ 2 * 2 ^ (k * k)) :
    (2 : ℝ) ^ (-(8 * (k : ℝ))) ≤ N / M := by
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [le_div_iff₀ hM]
  have e1 : (2 : ℝ) ^ (k * k) = 2 ^ ((k : ℝ) ^ 2) := by
    rw [show (k : ℝ) ^ 2 = ((k * k : ℕ) : ℝ) by push_cast; ring, rpow_natCast]
  have e2 : (2 : ℝ) ^ ((k : ℝ) ^ 2 - 7.82 * k) =
      2 ^ ((k : ℝ) ^ 2) * 2 ^ (-(8 * (k : ℝ))) * 2 ^ (0.18 * (k : ℝ)) := by
    rw [← rpow_add (by norm_num), ← rpow_add (by norm_num)]; ring_nf
  have h18 : (2 : ℝ) ≤ 2 ^ (0.18 * (k : ℝ)) := by
    have : (1 : ℝ) ≤ 0.18 * k := by
      have : (6 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    calc (2 : ℝ) = 2 ^ (1 : ℝ) := (rpow_one 2).symm
      _ ≤ _ := rpow_le_rpow_of_exponent_le (by norm_num) this
  rw [e1] at hMk
  rw [e2] at hN
  set A := (2 : ℝ) ^ ((k : ℝ) ^ 2)
  set B := (2 : ℝ) ^ (-(8 * (k : ℝ)))
  have hA : 0 < A := by positivity
  have hB : 0 < B := by positivity
  -- `A B · 2 ≤ k! N` and `M k! ≤ 2 A`, so `B M k! ≤ 2 A B ≤ k! N`.
  have h1 : A * B * 2 ≤ k.factorial * N :=
    le_trans (by have := mul_le_mul_of_nonneg_left h18 (mul_pos hA hB).le; linarith) hN
  have h2 : B * (M * k.factorial) ≤ B * (2 * A) := mul_le_mul_of_nonneg_left hMk hB.le
  have h3 : k.factorial * (B * M) ≤ k.factorial * N := by nlinarith
  exact le_of_mul_le_mul_left h3 hf

/-- **Theorem 195(c), the share of the axiom classes, relabelling classes**: for `0 < p < 1` and
`k ≥ 2^18` the relabelling classes of axiom frames for `p` are at least a share `2^{-8k}` of
all relabelling classes. -/
theorem S195c_class_share {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {k : ℕ} (hk : 2 ^ 18 ≤ k) :
    (2 : ℝ) ^ (-(8 * (k : ℝ))) ≤
      (Nat.card (Quotient (s172Cls fun e : s175L k => s168Axiom p (s198Frame e))) : ℝ) /
        Nat.card (Quotient (s172Cls fun _ : s175L k => True)) := by
  have hN := (S195c_Nk hp0 hp1 hk).1
  have hM := s195c_all_classes (k := k) (by omega)
  have hM0 : (0 : ℝ) < Nat.card (Quotient (s172Cls fun _ : s175L k => True)) := by
    have : 0 < Nat.card (Quotient (s172Cls fun _ : s175L k => True)) :=
      haveI : Nonempty (Quotient (s172Cls fun _ : s175L k => True)) :=
        ⟨Quotient.mk _ ⟨fun _ => false, trivial⟩⟩
      Nat.card_pos
    exact_mod_cast this
  exact s195c_share_of (by omega) hM0 hN hM

/-- **Theorem 195(c), isomorphism classes**: for `0 < p < 1` and `k ≥ 2^18`, the number of
isomorphism classes (`s175IsoSetoid`) that contain an axiom frame for `p` satisfies
`log₂ ≥ k² - k log₂ k - 7k`, and it is at least a share `2^{-8k}` of all isomorphism classes. -/
theorem S195c_iso_share {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {k : ℕ} (hk : 2 ^ 18 ≤ k) :
    (k : ℝ) ^ 2 - k * logb 2 k - 7 * k ≤
        logb 2 (s195cIsoN fun e : s175L k => s168Axiom p (s198Frame e) : ℝ) ∧
      (2 : ℝ) ^ (-(8 * (k : ℝ))) ≤
        (s195cIsoN fun e : s175L k => s168Axiom p (s198Frame e) : ℝ) /
          s195cIsoN fun _ : s175L k => True := by
  obtain ⟨S, hST, hS1, hS2⟩ := s195c_classes_of (s195cT k hk)
    fun e he => s195c_nosink_of_simple (s195c_T_simple hk he)
  have hc := s195c_card_le_iso (fun e : s175L k => s168Axiom p (s198Frame e)) S
    (fun e he => S175a hp0 hp1 (s198Frame_central e) ⟨some ⟨0, by omega⟩, by simp⟩
      (s195c_T_simple hk (hST he))) hS1
  have h1 : (2 : ℝ) ^ ((k : ℝ) ^ 2 - 7.82 * k) ≤ (s195cT k hk).card := by
    unfold s195cT; exact S195b_std hk (s195_hk hk)
  have h2 : ((s195cT k hk).card : ℝ) ≤ k.factorial * S.card := by exact_mod_cast hS2
  have hcr : (S.card : ℝ) ≤ (s195cIsoN fun e : s175L k => s168Axiom p (s198Frame e) : ℝ) := by
    exact_mod_cast hc
  have hf : (0 : ℝ) ≤ k.factorial := Nat.cast_nonneg _
  have h4 := h1.trans (h2.trans (mul_le_mul_of_nonneg_left hcr hf))
  obtain ⟨h3, hpos⟩ := s195c_log_of (c := 7.82) (by omega) h4
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  refine ⟨by linarith, ?_⟩
  have hM := s195c_all_classes (k := k) (by omega)
  have hle : (s195cIsoN fun _ : s175L k => True : ℝ) ≤
      Nat.card (Quotient (s172Cls fun _ : s175L k => True)) := by
    exact_mod_cast s195c_iso_le_cls
  have hfp : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hM' : (s195cIsoN fun _ : s175L k => True : ℝ) * k.factorial ≤ 2 * 2 ^ (k * k) :=
    (mul_le_mul_of_nonneg_right hle hfp.le).trans hM
  have hM0 : (0 : ℝ) < s195cIsoN fun _ : s175L k => True := by
    have : (1 : ℝ) ≤ s195cIsoN fun _ : s175L k => True := by
      have h := s195c_card_le_iso (fun _ : s175L k => True) {fun _ => false}
        (fun _ _ => trivial) (by simp)
      exact_mod_cast h
    linarith
  exact s195c_share_of (by omega) hM0 h4 hM'

end Modal
