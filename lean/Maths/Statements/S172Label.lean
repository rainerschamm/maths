import Maths.Statements.S172Asym

/-!
# S172, (a) with loops and (b) for labelled frames (monograph Theorem 10.21,
`thm:almost-no-axiom-frames`)

Labelled frames with `k` non-central points are the maps `e : Fin k × Fin k → Bool` (loops
included), read as `s198Frame e` on `Option (Fin k)` with the central point `none`. Write
`c(k) = ⌊log₂ ⌊log₂ k⌋⌋` and `z_k = 2^{-c(k)}` (`< 2/⌊log₂ k⌋`). A **sink** (`s172Sink`) is a
non-central point that receives an arrow from every non-central point, itself included (the
book's definition). `s172SC e`: `s198Frame e` has a proper congruence whose quotient has no sink.

**(a)** with a fixed loop vector `ℓ : Fin k → Bool` (`s172Loops ℓ e`: `e (i,i) = ℓ i`):
* `S172a_loops`: if `c(k) ≥ 32` (that is `k ≥ 2^{2^{32}}`), for **every** `ℓ` the number of
  labelled frames with loop vector `ℓ` and without such a congruence is at most
  `20 z_k 2^{k(k-1)}`;
* `S172a_uniform`: hence the share among the `2^{k(k-1)}` frames with loop vector `ℓ` tends to
  `0` uniformly in `ℓ` (for every `ε > 0`, eventually in `k`, for all `ℓ`, the share is `≤ ε`);
* random loops: `s172_noSC_le`, `s172_noSC_tendsto` (in `S172Asym.lean`; probability at most
  `20 z_k`, tending to `0`).

**(b)** for every `0 < p < 1`:
* `S172b_labelled`: the share of axiom frames among all `2^{k²}` labelled frames is at most
  `20 z_k` (for `c(k) ≥ 32`) and tends to `0`;
* `S172b_loops`: the same among the `2^{k(k-1)}` frames with all loops present;
* `S172b_loops_nosink`: among the frames with all loops present and no sink the share is at most
  `40 z_k` (for `c(k) ≥ 32`) and tends to `0`; on the way `s172_card_loops_nosink`: at least
  `2^{k(k-1)}(1 - 2k/2^k)` such frames (the book: no sink with probability `≥ 1 - k 2^{1-k}`,
  the same bound).

The classes are in `S172Class.lean`.

**Proof.** The book's. The event `s172Good` (some `t`-set satisfies (G1) to (G3)) ignores the
loops (`s172_good_congr`), so it is independent of the loop vector and its probability given
`ℓ` is the unconditional one; it implies `s172SC` (`s172_SC_of_good`), and `s172SC` implies that
`s198Frame e` is not an axiom frame for any `0 < p < 1` (`s172_not_axiom_of_SC`, Theorem 99 via
`s189c_not_axiom_of`).

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Modal.Random

variable {k : ℕ}

/-- The loop vector of `e` is `ℓ`. -/
def s172Loops (ℓ : Fin k → Bool) (e : Fin k × Fin k → Bool) : Prop := ∀ i, e (i, i) = ℓ i

/-- A sink: a non-central point that receives an arrow from every non-central point. -/
def s172Sink (e : Fin k × Fin k → Bool) : Prop := ∃ s, ∀ u, e (u, s) = true

/-- `z_k = 2^{-⌊log₂ ⌊log₂ k⌋⌋}`. -/
noncomputable def s172z (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ Nat.log 2 (Nat.log 2 k)

lemma s172z_tendsto : Filter.Tendsto s172z Filter.atTop (nhds 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).comp
    (s172_log_tendsto.comp s172_log_tendsto)

lemma s172z_nonneg (k : ℕ) : 0 ≤ s172z k := by unfold s172z; positivity

lemma s172_eventually_c : ∀ᶠ k in Filter.atTop, 32 ≤ Nat.log 2 (Nat.log 2 k) :=
  Filter.tendsto_atTop.1 (s172_log_tendsto.comp s172_log_tendsto) 32

lemma s172_card_mono {A B : (Fin k × Fin k → Bool) → Prop} [DecidablePred A] [DecidablePred B]
    (h : ∀ e, A e → B e) : ((univ.filter A).card : ℝ) ≤ (univ.filter B).card := by
  exact_mod_cast card_le_card fun e he => by
    simp only [mem_filter, mem_univ, true_and] at he ⊢; exact h e he

lemma s172_card_eq_pr (A : (Fin k × Fin k → Bool) → Prop) [DecidablePred A] :
    ((univ.filter A).card : ℝ) = 2 ^ (k * k) * pr (1 / 2 : ℝ) A := by
  rw [s198_pr_half, Fintype.card_prod, Fintype.card_fin]
  field_simp

/-- The diagonal. -/
def s172Diag (k : ℕ) : Finset (Fin k × Fin k) := univ.image fun i => (i, i)

lemma s172Diag_card : (s172Diag k).card = k := by
  unfold s172Diag
  rw [card_image_of_injective _ fun a b h => (Prod.ext_iff.1 h).1, card_univ, Fintype.card_fin]

lemma s172_loops_iff (ℓ : Fin k → Bool) (e : Fin k × Fin k → Bool) :
    s172Loops ℓ e ↔ ∀ ij ∈ s172Diag k, e ij = ℓ ij.1 := by
  unfold s172Loops s172Diag
  simp

lemma s172_pr_loops_and {A : (Fin k × Fin k → Bool) → Prop}
    (hA : ∀ e e', (∀ u v, u ≠ v → e (u, v) = e' (u, v)) → (A e ↔ A e')) (ℓ : Fin k → Bool) :
    pr (1 / 2 : ℝ) (fun e => s172Loops ℓ e ∧ A e) = (1 / 2 : ℝ) ^ k * pr (1 / 2 : ℝ) A := by
  have h1 : Random.DependsOn (fun e : Fin k × Fin k → Bool => s172Loops ℓ e)
      (↑(s172Diag k) : Set (Fin k × Fin k)) := fun e e' h => by
    show s172Loops ℓ e ↔ s172Loops ℓ e'
    rw [s172_loops_iff, s172_loops_iff]
    exact forall₂_congr fun ij hij => by rw [h ij hij]
  have h2 : Random.DependsOn A (↑(s172Diag k) : Set (Fin k × Fin k))ᶜ := fun e e' h => by
    refine hA e e' fun u v huv => h (u, v) ?_
    simp only [s172Diag, coe_image, coe_univ, Set.image_univ, Set.mem_compl_iff,
      Set.mem_range, Prod.mk.injEq, not_exists, not_and]
    exact fun i hi h' => huv (hi.symm.trans h')
  rw [pr_and h1 h2 disjoint_compl_right]
  congr 1
  rw [pr_congr (fun e => s172_loops_iff ℓ e), pr_allEq, prod_congr rfl fun i _ => s172_af_half _,
    prod_const, s172Diag_card]

lemma s172_two_pow_split (k : ℕ) : (2 : ℝ) ^ (k * k) * (1 / 2 : ℝ) ^ k = 2 ^ (k * (k - 1)) := by
  rcases k with _ | k
  · simp
  · rw [show (k + 1) * (k + 1) = (k + 1) * (k + 1 - 1) + (k + 1) by
      rw [Nat.add_sub_cancel]; ring, pow_add, mul_assoc, ← mul_pow]
    norm_num

open Classical in
/-- **(a), fixed loops, explicit.** -/
theorem S172a_loops (hk : 32 ≤ Nat.log 2 (Nat.log 2 k)) (ℓ : Fin k → Bool) :
    ((univ.filter fun e : Fin k × Fin k → Bool => s172Loops ℓ e ∧ ¬ s172SC e).card : ℝ) ≤
      20 * s172z k * 2 ^ (k * (k - 1)) := by
  obtain ⟨h1, h2, h3, h4⟩ := s172_params hk
  have hsub : ((univ.filter fun e : Fin k × Fin k → Bool => s172Loops ℓ e ∧ ¬ s172SC e).card : ℝ)
      ≤ (univ.filter fun e : Fin k × Fin k → Bool =>
        s172Loops ℓ e ∧ ¬ s172Good (s172tk k) (s172jk k) (s172gk k) e).card := by
    exact s172_card_mono fun e he => ⟨he.1, fun hg => he.2 (s172_SC_of_good h1 h2 h3 h4 hg)⟩
  refine hsub.trans ?_
  rw [s172_card_eq_pr, s172_pr_loops_and (fun e e' h => not_congr (s172_good_congr h)),
    ← mul_assoc, s172_two_pow_split]
  have := s172_noGood_le hk
  have h0 : (0 : ℝ) ≤ 2 ^ (k * (k - 1)) := by positivity
  unfold s172z
  nlinarith

open Classical in
/-- **(a), uniformly in the loop vector.** -/
theorem S172a_uniform (ε : ℝ) (hε : 0 < ε) : ∀ᶠ k in Filter.atTop, ∀ ℓ : Fin k → Bool,
    ((univ.filter fun e : Fin k × Fin k → Bool => s172Loops ℓ e ∧ ¬ s172SC e).card : ℝ) /
      2 ^ (k * (k - 1)) ≤ ε := by
  have hz := (s172z_tendsto.const_mul 20)
  rw [mul_zero] at hz
  filter_upwards [s172_eventually_c, hz.eventually (ge_mem_nhds hε)] with k hk hzk ℓ
  rw [div_le_iff₀ (by positivity)]
  have := S172a_loops hk ℓ
  have h0 : (0 : ℝ) ≤ 2 ^ (k * (k - 1)) := by positivity
  nlinarith

/-- Axiom frames have no proper congruence with a sink-free quotient. -/
lemma s172_axiom_noSC {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {e : Fin k × Fin k → Bool}
    (h : s168Axiom p (s198Frame e)) : ¬ s172SC e := fun hs => s172_not_axiom_of_SC hp0 hp1 hs h

open Classical in
/-- **(b), all labelled frames.** -/
theorem S172b_labelled {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (∀ k, 32 ≤ Nat.log 2 (Nat.log 2 k) →
      ((univ.filter fun e : Fin k × Fin k → Bool => s168Axiom p (s198Frame e)).card : ℝ) /
        2 ^ (k * k) ≤ 20 * s172z k) ∧
    Filter.Tendsto (fun k => ((univ.filter fun e : Fin k × Fin k → Bool =>
      s168Axiom p (s198Frame e)).card : ℝ) / 2 ^ (k * k)) Filter.atTop (nhds 0) := by
  have hb : ∀ k, 32 ≤ Nat.log 2 (Nat.log 2 k) →
      ((univ.filter fun e : Fin k × Fin k → Bool => s168Axiom p (s198Frame e)).card : ℝ) /
        2 ^ (k * k) ≤ 20 * s172z k := by
    intro k hk
    rw [div_le_iff₀ (by positivity)]
    have h1 : ((univ.filter fun e : Fin k × Fin k → Bool => s168Axiom p (s198Frame e)).card : ℝ)
        ≤ (univ.filter fun e : Fin k × Fin k → Bool => ¬ s172SC e).card := by
      exact s172_card_mono fun e he => s172_axiom_noSC hp0 hp1 he
    rw [s172_card_eq_pr (fun e => ¬ s172SC e)] at h1
    have := s172_noSC_le hk
    have h0 : (0 : ℝ) ≤ 2 ^ (k * k) := by positivity
    unfold s172z
    nlinarith
  refine ⟨hb, ?_⟩
  have hz := (s172z_tendsto.const_mul 20)
  rw [mul_zero] at hz
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
    (Filter.Eventually.of_forall fun k => by positivity) ?_
  exact s172_eventually_c.mono fun k hk => hb k hk

/-- All loops present. -/
def s172AllLoops (e : Fin k × Fin k → Bool) : Prop := s172Loops (fun _ => true) e

open Classical in
lemma s172_card_loops : ((univ.filter fun e : Fin k × Fin k → Bool => s172AllLoops e).card : ℝ)
    = 2 ^ (k * (k - 1)) := by
  rw [s172_card_eq_pr]
  have := s172_pr_loops_and (k := k) (A := fun (_ : Fin k × Fin k → Bool) => True)
    (fun _ _ _ => Iff.rfl) (fun _ => true)
  simp only [and_true] at this
  unfold s172AllLoops
  rw [this, pr_congr (fun _ => Iff.rfl), ← mul_assoc, s172_two_pow_split]
  have : pr (1 / 2 : ℝ) (fun _ : Fin k × Fin k → Bool => True) = 1 := by
    rw [s198_pr_half]; simp
  rw [this, mul_one]

open Classical in
/-- **(b), all loops present.** -/
theorem S172b_loops {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (∀ k, 32 ≤ Nat.log 2 (Nat.log 2 k) →
      ((univ.filter fun e : Fin k × Fin k → Bool => s172AllLoops e ∧
        s168Axiom p (s198Frame e)).card : ℝ) / 2 ^ (k * (k - 1)) ≤ 20 * s172z k) ∧
    Filter.Tendsto (fun k => ((univ.filter fun e : Fin k × Fin k → Bool =>
      s172AllLoops e ∧ s168Axiom p (s198Frame e)).card : ℝ) / 2 ^ (k * (k - 1)))
      Filter.atTop (nhds 0) := by
  have hb : ∀ k, 32 ≤ Nat.log 2 (Nat.log 2 k) →
      ((univ.filter fun e : Fin k × Fin k → Bool => s172AllLoops e ∧
        s168Axiom p (s198Frame e)).card : ℝ) / 2 ^ (k * (k - 1)) ≤ 20 * s172z k := by
    intro k hk
    rw [div_le_iff₀ (by positivity)]
    refine le_trans ?_ (S172a_loops hk (fun _ => true))
    exact s172_card_mono fun e he => ⟨he.1, s172_axiom_noSC hp0 hp1 he.2⟩
  refine ⟨hb, ?_⟩
  have hz := (s172z_tendsto.const_mul 20)
  rw [mul_zero] at hz
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
    (Filter.Eventually.of_forall fun k => by positivity) ?_
  exact s172_eventually_c.mono fun k hk => hb k hk

open Classical in
/-- At least `2^{k(k-1)} (1 - 2k/2^k)` frames with all loops present have no sink. -/
lemma s172_card_loops_nosink :
    (2 : ℝ) ^ (k * (k - 1)) * (1 - 2 * k / 2 ^ k) ≤
      ((univ.filter fun e : Fin k × Fin k → Bool => s172AllLoops e ∧ ¬ s172Sink e).card : ℝ) := by
  have hsplit := card_filter_add_card_filter_not
    (s := univ.filter fun e : Fin k × Fin k → Bool => s172AllLoops e) (fun e => s172Sink e)
  rw [filter_filter, filter_filter] at hsplit
  have hL := s172_card_loops (k := k)
  -- frames with all loops and a sink
  have hS : ((univ.filter fun e : Fin k × Fin k → Bool => s172AllLoops e ∧ s172Sink e).card : ℝ)
      ≤ 2 ^ (k * (k - 1)) * (2 * k / 2 ^ k) := by
    have hcol : ∀ s : Fin k, pr (1 / 2 : ℝ) (fun e : Fin k × Fin k → Bool =>
        s172Loops (fun _ => true) e ∧ ∀ u ∈ (univ : Finset (Fin k)).erase s,
          e (u, s) = (fun _ => true) u) = (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (k - 1) := by
      intro s
      rw [s172_pr_loops_and ?_ (fun _ => true), s172_pr_col, card_erase_of_mem (mem_univ _),
        card_univ, Fintype.card_fin]
      intro e e' h
      exact forall₂_congr fun u hu => by rw [h u s (ne_of_mem_erase hu)]
    have hsub : ∀ e : Fin k × Fin k → Bool, s172AllLoops e ∧ s172Sink e →
        ∃ s ∈ (univ : Finset (Fin k)), s172Loops (fun _ => true) e ∧
          ∀ u ∈ (univ : Finset (Fin k)).erase s, e (u, s) = (fun _ => true) u := by
      rintro e ⟨hl, s, hs⟩
      exact ⟨s, mem_univ _, hl, fun u _ => hs u⟩
    have hpr := (pr_mono (by norm_num) (by norm_num) hsub).trans
      (pr_exists_le (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num) _ _)
    rw [sum_congr rfl fun s _ => hcol s, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hpr
    rw [s172_card_eq_pr]
    have h0 : (0 : ℝ) ≤ 2 ^ (k * k) := by positivity
    calc (2 : ℝ) ^ (k * k) * pr (1 / 2 : ℝ) (fun e => s172AllLoops e ∧ s172Sink e)
        ≤ 2 ^ (k * k) * (k * ((1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (k - 1))) := by gcongr
      _ = 2 ^ (k * k) * (1 / 2 : ℝ) ^ k * (k * (1 / 2 : ℝ) ^ (k - 1)) := by ring
      _ = _ := by
        rw [s172_two_pow_split]
        congr 1
        rcases k with _ | k
        · simp
        · rw [Nat.add_sub_cancel, pow_succ]; field_simp
          rw [← mul_pow]; norm_num
  have hc : ((univ.filter fun e : Fin k × Fin k → Bool => s172AllLoops e).card : ℝ) =
      ((univ.filter fun e : Fin k × Fin k → Bool => s172AllLoops e ∧ s172Sink e).card : ℝ) +
      ((univ.filter fun e : Fin k × Fin k → Bool => s172AllLoops e ∧ ¬ s172Sink e).card : ℝ) := by
    exact_mod_cast hsplit.symm
  rw [hL] at hc
  nlinarith

lemma s172_four_le {k : ℕ} (hk : 32 ≤ Nat.log 2 (Nat.log 2 k)) : 4 * k ≤ 2 ^ k := by
  have h := s172_hyp_of hk
  obtain ⟨hk1, -, hl1, -, -⟩ := h
  have h1 : 2 ^ 32 ≤ 2 ^ Nat.log 2 (Nat.log 2 k) := Nat.pow_le_pow_right (by norm_num) hk
  have h2 : 2 ^ 32 ≤ 2 ^ Nat.log 2 k := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 := s172_two_pow_ge (k - 2)
  have h4 : 2 ^ k = 4 * 2 ^ (k - 2) := by
    rw [show 4 = 2 ^ 2 by rfl, ← pow_add]; congr 1; omega
  omega

open Classical in
/-- **(b), all loops present and no sink.** -/
theorem S172b_loops_nosink {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (∀ k, 32 ≤ Nat.log 2 (Nat.log 2 k) →
      ((univ.filter fun e : Fin k × Fin k → Bool => (s172AllLoops e ∧ ¬ s172Sink e) ∧
        s168Axiom p (s198Frame e)).card : ℝ) /
        (univ.filter fun e : Fin k × Fin k → Bool => s172AllLoops e ∧ ¬ s172Sink e).card ≤
        40 * s172z k) ∧
    Filter.Tendsto (fun k => ((univ.filter fun e : Fin k × Fin k → Bool =>
      (s172AllLoops e ∧ ¬ s172Sink e) ∧ s168Axiom p (s198Frame e)).card : ℝ) /
        (univ.filter fun e : Fin k × Fin k → Bool => s172AllLoops e ∧ ¬ s172Sink e).card)
      Filter.atTop (nhds 0) := by
  have hb : ∀ k, 32 ≤ Nat.log 2 (Nat.log 2 k) →
      ((univ.filter fun e : Fin k × Fin k → Bool => (s172AllLoops e ∧ ¬ s172Sink e) ∧
        s168Axiom p (s198Frame e)).card : ℝ) /
        (univ.filter fun e : Fin k × Fin k → Bool => s172AllLoops e ∧ ¬ s172Sink e).card ≤
        40 * s172z k := by
    intro k hk
    have hD := s172_card_loops_nosink (k := k)
    have h4 : (4 * k : ℝ) ≤ 2 ^ k := by exact_mod_cast s172_four_le hk
    have h2k : (0 : ℝ) < 2 ^ k := by positivity
    have hhalf : (1 : ℝ) / 2 ≤ 1 - 2 * k / 2 ^ k := by
      have : 2 * (k : ℝ) / 2 ^ k ≤ 1 / 2 := by
        rw [div_le_iff₀ h2k]; linarith
      linarith
    have hN : (0 : ℝ) ≤ 2 ^ (k * (k - 1)) := by positivity
    have hD' : (2 : ℝ) ^ (k * (k - 1)) / 2 ≤
        (univ.filter fun e : Fin k × Fin k → Bool => s172AllLoops e ∧ ¬ s172Sink e).card := by
      nlinarith
    have hpos : (0 : ℝ) < (univ.filter fun e : Fin k × Fin k → Bool =>
        s172AllLoops e ∧ ¬ s172Sink e).card := by
      have : (0 : ℝ) < 2 ^ (k * (k - 1)) := by positivity
      linarith
    rw [div_le_iff₀ hpos]
    have hA := (S172b_loops hp0 hp1).1 k hk
    rw [div_le_iff₀ (by positivity)] at hA
    have hmono : ((univ.filter fun e : Fin k × Fin k → Bool => (s172AllLoops e ∧ ¬ s172Sink e) ∧
        s168Axiom p (s198Frame e)).card : ℝ) ≤ (univ.filter fun e : Fin k × Fin k → Bool =>
          s172AllLoops e ∧ s168Axiom p (s198Frame e)).card :=
      s172_card_mono fun e he => ⟨he.1.1, he.2⟩
    have hz := s172z_nonneg k
    nlinarith
  refine ⟨hb, ?_⟩
  have hz := (s172z_tendsto.const_mul 40)
  rw [mul_zero] at hz
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
    (Filter.Eventually.of_forall fun k => by positivity) ?_
  exact s172_eventually_c.mono fun k hk => hb k hk

end Modal
