import Maths.Random.S166B
import Maths.Random.S161BSeq

/-!
# S166, part 5: the Poisson lower bound for `ℱ^{+r}` (Corollary 166 (b), second half)

`ℱ^{+r}` is `s081Plus RF r`. Under (P1)–(P3) of Theorem 93 only, for the wide window `I_A` of
Corollary 160 (`s160I A q`) and `W` the number of its configurations:

* `s166b_fail`: both failure terms of a configuration (the failure event of Theorem 93 and the
  block failure event `s166F93` of Corollary 166) are at most `2δ`, when `10(r+1) ≤ 2^q` and the
  block term `(r+1) n (1 - 1/(16(r+1)))^n` is at most `δ`.
* `s166b_prob_ge` (`s161b_prob_ge` for `ℱ^{+r}`): at a fixed size,
  `Pr(𝒢_n ↠ ℱ^{+r}) ≥ 1 - e^{-E W} - 4δ E[W] - 18δ E[W]²` (Chen–Stein, `s161b_zero`).
* `s166b_pi_ge` (`s160_pi_ge` for `ℱ^{+r}`): `(E[W](1 - 2δ))² ≤ Pr(𝒢_n ↠ ℱ^{+r}) ((1 + 2δ) E[W] +
  (1 + 17δ) E[W]²)` (Paley–Zygmund, `s166_prob_ge93`, with the second moment of Corollary 160).
* `s166b_lower_seq` (`s161b_lower_seq` for `ℱ^{+r}`): along every sequence of sizes
  `n_j → ∞` with integers `k_j ≥ 1` and `(n_j 2^{-k_j-1} - k_j)/√k_j → a`, eventually
  `Pr(𝒢_{n_j} ↠ ℱ^{+r}) ≥ 1 - e^{-λ(a)} - ε`.

The proofs are those of `s161b_prob_ge` and `s161b_lower_seq` (`Maths/Random/S161BLow.lean`,
`S161BSeq.lean`), with the failure event `s093Fail` replaced by `s093Fail ∨ s166F93 r` and the
partition lemma `s093_partition` by `s166_plus93`. The book uses the global event `E_{r,1}` of
Lemma 163; here, as in `Maths/Random/S166Part93.lean`, the block failure event of each
configuration.
-/

namespace Modal.Random

open Modal Finset Real Filter Topology

section Fixed

variable {n A q : ℕ} {δ : ℝ}

/-- The two failure terms of a configuration of the wide window. -/
lemma s166b_fail (F : S160Facts A δ q) (r : ℕ) (hn1 : q * 2 ^ q ≤ n)
    (hqr : 10 * (r + 1) ≤ 2 ^ q)
    (hblk : ((r : ℝ) + 1) * ((n : ℝ) * (1 - 1 / (16 * ((r : ℝ) + 1))) ^ n) ≤ δ)
    {t : ℕ} (ht : t ≤ s160M A q) :
    2 * ((n : ℝ) * (3 / 4 : ℝ) ^ (n - ((q + 1) + q + t + 1))) +
      ((r : ℝ) + 1) * ((n : ℝ) * (3 / 4 : ℝ) ^ (n / (r + 1) - ((q + 1) + q + t + 1))) ≤
      2 * δ := by
  have h1 := s160_fail F hn1 ht
  have hM := s160_M_le F
  have hq := s160_q_ge F
  obtain ⟨u, hu⟩ : ∃ u : ℕ, u = (q + 1) + q + t + 1 := ⟨_, rfl⟩
  rw [← hu] at h1 ⊢
  have hu4 : u + 1 ≤ 5 * q := by omega
  have hnat : 2 * (r + 1) * (u + 1) ≤ n := by
    have k1 : 2 * (r + 1) * (u + 1) ≤ 2 * (r + 1) * (5 * q) := Nat.mul_le_mul_left _ hu4
    have k2 : 2 * (r + 1) * (5 * q) = q * (10 * (r + 1)) := by ring
    have k3 : q * (10 * (r + 1)) ≤ q * 2 ^ q := Nat.mul_le_mul_left _ hqr
    exact k1.trans ((le_of_eq k2).trans (k3.trans hn1))
  have hpow := s166_blk_pow (s166_blk_nat hnat)
  have h34 : (3 / 4 : ℝ) ^ (n / (r + 1) - u) ≤ (7 / 8 : ℝ) ^ (n / (r + 1) - u) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hr0 : (0 : ℝ) ≤ (r : ℝ) + 1 := by positivity
  have k2 := mul_le_mul_of_nonneg_left (h34.trans hpow) hn0
  have k3 := mul_le_mul_of_nonneg_left k2 hr0
  linarith

variable {X : Type*} {RF : X → X → Prop} {cx ch cy cr cq ct : X}

/-- **The probability of an `ℱ^{+r}`-partition at a fixed size, lower side** (Chen–Stein):
`Pr(𝒢_n ↠ ℱ^{+r}) ≥ 1 - e^{-E W} - 4δ E[W] - 18δ E[W]²`. -/
theorem s166b_prob_ge (H : S093Hyp RF cx ch cy cr cq ct) (r : ℕ) {β : Fin 4 → Bool}
    (hβ0 : RF cy cy ↔ β 0 = true) (hβ1 : RF cr cy ↔ β 1 = true) (hβ2 : RF cq cy ↔ β 2 = true)
    (hβ3 : RF ct cy ↔ β 3 = true) (F : S160Facts A δ q) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hn1 : q * 2 ^ q ≤ n) (hn2 : n ≤ 3 * q * 2 ^ q) (hqr : 10 * (r + 1) ≤ 2 ^ q)
    (hblk : ((r : ℝ) + 1) * ((n : ℝ) * (1 - 1 / (16 * ((r : ℝ) + 1))) ^ n) ≤ δ) :
    1 - exp (-(ex (1 / 2 : ℝ) (s093W (n := n) β q (s160I A q)))) -
        (4 * δ * ex (1 / 2 : ℝ) (s093W (n := n) β q (s160I A q)) +
          18 * δ * ex (1 / 2 : ℝ) (s093W (n := n) β q (s160I A q)) ^ 2) ≤
      prob (1 / 2 : ℝ) (fun E : Config n => Modal.MapsOnto (rel E) (s081Plus RF r)) := by
  classical
  have hq := s160_q_ge F
  have hI : ∀ t ∈ s160I A q, q ≤ t ∧ t ≤ s160M A q := fun t ht => by
    simp only [s160I, Finset.mem_Icc, s160t0] at ht
    omega
  have hz := s161b_zero (n := n) F hδ0 hδ1 hn1 hn2 β
  obtain ⟨Cs, hCs⟩ : ∃ Cs, Cs = s093Cs n q (s160I A q) := ⟨_, rfl⟩
  rw [← hCs] at hz
  -- a configuration without failure gives a partition
  have hprob : pr (1 / 2 : ℝ)
      (fun x => ∃ ω ∈ Cs, s093H β ω x ∧ ¬ (s093Fail ω x ∨ s166F93 r ω x)) ≤
      prob (1 / 2 : ℝ) (fun E : Config n => Modal.MapsOnto (rel E) (s081Plus RF r)) := by
    rw [prob_eq_pr]
    refine pr_mono (by norm_num) (by norm_num) fun x hx => ?_
    obtain ⟨ω, hω, hc⟩ := hx
    rw [hCs] at hω
    obtain ⟨t, ht, hωt⟩ := s093_mem_Cs.1 hω
    exact s166_plus93 H r hβ0 hβ1 hβ2 hβ3 (by omega) (by have := (hI t ht).1; omega) hωt
      hc.1 (fun h => hc.2 (Or.inl h)) (fun h => hc.2 (Or.inr h))
  -- the failures
  have hfail : pr (1 / 2 : ℝ)
      (fun x => ∃ ω ∈ Cs, s093H β ω x ∧ (s093Fail ω x ∨ s166F93 r ω x)) ≤
      2 * δ * ex (1 / 2 : ℝ) (s093W (n := n) β q (s160I A q)) := by
    refine (pr_exists_le (by norm_num) (by norm_num) Cs _).trans ?_
    rw [s093_ex_W, ← hCs, Finset.mul_sum]
    refine Finset.sum_le_sum fun ω hω => ?_
    rw [hCs] at hω
    obtain ⟨t, ht, hωt⟩ := s093_mem_Cs.1 hω
    have h1 := s166_pr_H_fail93 β r hωt (m := n / (r + 1) - ((q + 1) + q + t + 1))
      (fun i hi => by
        have := s166_card_blk (n := n) hi (s062U ω)
        rw [s093_card_S hωt] at this
        omega)
    rw [s093_card_S hωt] at h1
    have hp := pr_nonneg (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (s093H β ω)
    have := mul_le_mul_of_nonneg_left (s166b_fail F r hn1 hqr hblk (hI t ht).2) hp
    linarith
  -- some configuration holds
  have hsome := s161b_pr_exists Cs (s093H (n := n) β)
  have hor : pr (1 / 2 : ℝ) (fun x => ∃ ω ∈ Cs, s093H β ω x) ≤
      pr (1 / 2 : ℝ) (fun x => ∃ ω ∈ Cs, s093H β ω x ∧ ¬ (s093Fail ω x ∨ s166F93 r ω x)) +
        pr (1 / 2 : ℝ)
          (fun x => ∃ ω ∈ Cs, s093H β ω x ∧ (s093Fail ω x ∨ s166F93 r ω x)) := by
    refine le_trans (pr_mono (by norm_num) (by norm_num) fun x hx => ?_)
      (pr_or_le (by norm_num) (by norm_num) _ _)
    obtain ⟨ω, hω, hH⟩ := hx
    by_cases hf : s093Fail ω x ∨ s166F93 r ω x
    · exact Or.inr ⟨ω, hω, hH, hf⟩
    · exact Or.inl ⟨ω, hω, hH, hf⟩
  have hz' := (abs_le.1 hz).2
  linarith

/-- **Paley–Zygmund for `ℱ^{+r}` in the wide window, at a fixed size.** -/
theorem s166b_pi_ge (H : S093Hyp RF cx ch cy cr cq ct) (r : ℕ) {β : Fin 4 → Bool}
    (hβ0 : RF cy cy ↔ β 0 = true) (hβ1 : RF cr cy ↔ β 1 = true) (hβ2 : RF cq cy ↔ β 2 = true)
    (hβ3 : RF ct cy ↔ β 3 = true) (F : S160Facts A δ q) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hn1 : q * 2 ^ q ≤ n) (hn2 : n ≤ 3 * q * 2 ^ q) (hqr : 10 * (r + 1) ≤ 2 ^ q)
    (hblk : ((r : ℝ) + 1) * ((n : ℝ) * (1 - 1 / (16 * ((r : ℝ) + 1))) ^ n) ≤ δ) :
    (ex (1 / 2 : ℝ) (s093W (n := n) β q (s160I A q)) * (1 - 2 * δ)) ^ 2 ≤
      prob (1 / 2 : ℝ) (fun E : Config n => Modal.MapsOnto (rel E) (s081Plus RF r)) *
        ((1 + 2 * δ) * ex (1 / 2 : ℝ) (s093W (n := n) β q (s160I A q)) +
          (1 + 17 * δ) * ex (1 / 2 : ℝ) (s093W (n := n) β q (s160I A q)) ^ 2) := by
  have hq := s160_q_ge F
  have hI : ∀ t ∈ s160I A q, q ≤ t ∧ t ≤ s160M A q := fun t ht => by
    simp only [s160I, Finset.mem_Icc, s160t0] at ht
    omega
  have hP := s166_prob_ge93 H r hβ0 hβ1 hβ2 hβ3 (q := q) (by omega) (I := s160I A q)
    (fun t ht => by have := (hI t ht).1; omega) (φ := 2 * δ) (n := n)
    (fun t ht => s166b_fail F r hn1 hqr hblk (hI t ht).2) (by linarith)
  have h2 := s160_second_moment (n := n) F hδ0 (by linarith) hn1 hn2 β
  exact hP.trans (mul_le_mul_of_nonneg_left h2 (prob_nonneg (by norm_num) (by norm_num) _))

end Fixed

section Lower

variable {X : Type*} {RF : X → X → Prop} {cx ch cy cr cq ct : X}

/-- **The lower side for `ℱ^{+r}` along a sequence** ((P1)–(P3) only): if `n_j → ∞` and
`(n_j 2^{-k_j-1} - k_j)/√k_j → a` for integers `k_j ≥ 1`, then for every `ε > 0` eventually
`Pr(𝒢_{n_j} ↠ ℱ^{+r}) ≥ 1 - e^{-λ(a)} - ε`. -/
theorem s166b_lower_seq (H : S093Hyp RF cx ch cy cr cq ct) (r : ℕ) (a : ℝ) (ns ks : ℕ → ℕ)
    (hns : Tendsto ns atTop atTop) (hks : ∀ j, 1 ≤ ks j)
    (ha : Tendsto (fun j => ((ns j : ℝ) * (1 / 2 : ℝ) ^ (ks j + 1) - ks j) / √(ks j : ℝ))
      atTop (𝓝 a)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      1 - exp (-s159lam a) - ε ≤ s071pi (1 / 2) (s081Plus RF r) (ns j) := by
  classical
  intro η hη
  set β : Fin 4 → Bool := ![decide (RF cy cy), decide (RF cr cy), decide (RF cq cy),
    decide (RF ct cy)] with hβ
  have hkt := s161b_ks_tendsto hns hks ha
  obtain ⟨A, hlamA⟩ := s161b_width a (η := η / 4) (by positivity)
  have hlam0 := s159lam_nonneg a
  have hlam1 := s161b_lam_le a
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min (η / 44) (1 / 100) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; exact lt_min (by positivity) (by norm_num)
  have hδ1 : δ ≤ 1 / 100 := by rw [hδ]; exact min_le_right _ _
  have hδη : 22 * δ ≤ η / 2 := by
    have : δ ≤ η / 44 := by rw [hδ]; exact min_le_left _ _
    linarith
  have hq2 : ∀ᶠ q : ℕ in atTop, 10 * (r + 1) ≤ 2 ^ q := by
    filter_upwards [eventually_ge_atTop (10 * (r + 1))] with q hq
    exact hq.trans Nat.lt_two_pow_self.le
  have hb : ∀ᶠ n : ℕ in atTop,
      ((r : ℝ) + 1) * ((n : ℝ) * (1 - 1 / (16 * ((r : ℝ) + 1))) ^ n) ≤ δ :=
    (s166_blk_tendsto r ((r : ℝ) + 1)).eventually (ge_mem_nhds hδ0)
  filter_upwards [hkt.eventually (s160_facts_ev A hδ0), s161b_n_range hkt ha,
    s161b_EW_liminf_seq a A β hkt ha (ε := η / 4) (by positivity), hkt.eventually hq2,
    hns.eventually hb] with j F hr hE hqr hblk
  have hE0 := s160_EW_nonneg (n := ns j) β (ks j) (s160I A (ks j))
  have hpi0 : 0 ≤ s071pi (1 / 2) (s081Plus RF r) (ns j) :=
    prob_nonneg (by norm_num) (by norm_num) _
  unfold s071pi at hpi0 ⊢
  have hP := s166b_prob_ge H r (β := β) (by simp [hβ]) (by simp [hβ]) (by simp [hβ])
    (by simp [hβ]) F hδ0 (by linarith) hr.1 hr.2 hqr hblk
  have hP2 := s166b_pi_ge H r (β := β) (by simp [hβ]) (by simp [hβ]) (by simp [hβ])
    (by simp [hβ]) F hδ0 (by linarith) hr.1 hr.2 hqr hblk
  generalize ex (1 / 2 : ℝ) (s093W (n := ns j) β (ks j) (s160I A (ks j))) = E at hE hE0 hP hP2
  generalize prob (1 / 2 : ℝ)
    (fun E : Config (ns j) => Modal.MapsOnto (rel E) (s081Plus RF r)) = P at hpi0 hP hP2 ⊢
  rcases le_or_gt E 1 with h1 | h1
  · have hexp := s161b_exp_le hE0 hlam0 (ε := η / 2) (by positivity) (by linarith)
    have hE2 : E ^ 2 ≤ 1 := by nlinarith
    have h3 : 4 * δ * E + 18 * δ * E ^ 2 ≤ 22 * δ := by nlinarith
    linarith
  · have hEE : E ≤ E ^ 2 := by nlinarith
    have h2 : (1 - 2 * δ) ^ 2 * E ^ 2 ≤ P * (3 * E ^ 2) := by
      have e : (E * (1 - 2 * δ)) ^ 2 = (1 - 2 * δ) ^ 2 * E ^ 2 := by ring
      rw [← e]
      refine hP2.trans (mul_le_mul_of_nonneg_left ?_ hpi0)
      nlinarith
    have h3 : (1 - 2 * δ) ^ 2 ≤ P * 3 := by
      have : (1 - 2 * δ) ^ 2 * E ^ 2 ≤ (P * 3) * E ^ 2 := by linarith
      exact le_of_mul_le_mul_right this (by nlinarith)
    have h4 : (0.96 : ℝ) ≤ (1 - 2 * δ) ^ 2 := by nlinarith
    have := s161b_one_sub_exp_le (s159lam a)
    linarith

end Lower

end Modal.Random
