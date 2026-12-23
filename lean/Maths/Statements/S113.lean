import Maths.Random.S113Step

/-!
# S113 = Lemma A.2: a covering set whose missing points all lie in a thin set

**Lemma 113** (book: Lemma A.2, appendix A1; every `p`). Let `0 < p < 1`, `q = 1 − p`,
`L = log_{1/q} n` and `0 < β < ¼`. In a set of `n` points let `D` and `Q` be disjoint sets with
`|D| ≥ n^{1−β}` and `|Q| ≥ n^{1−β}`, and `M` a set disjoint from `Q` (it may contain `D`), the
arrows from `M ∪ Q` into `D` present independently with probability `p`. Let `ρ` be the integer
with `L < n q^ρ ≤ L/q` and `τ = ⌈2L⌉`, and `X` the number of `ρ`-subsets `R ⊆ D` such that every
point of `M` sends an arrow into `R` and exactly `τ` points of `Q` send no arrow into `R`. Then
`P(X = 0) ≤ ε_n` with `ε_n → 0` depending only on `q` and `β`.

* `s113_abstract`: the lemma with the arrows as independent coordinates
  `(Fin |M| ⊕ Fin |Q|) × Fin |D|` (`pr`), uniformly in `|M| + |Q| ≤ n`, `n^{1−β} ≤ |D| ≤ n`,
  `n^{1−β} ≤ |Q|` and `ρ`.
* `s113`: the lemma in the random frame `𝒢_n` (`prob p` on `Config n`), for any sets
  `M, Q, D ⊆ Fin n` with `M ∩ Q = ∅`: for every `ε > 0` there is `N₀` with
  `prob p (no good ρ-set) ≤ ε` for all `n ≥ N₀`, uniformly in `M, Q, D, ρ` (this is the book's
  "`ε_n → 0` depending only on `q` and `β`"). `s113_book` adds the book's hypothesis
  `D ∩ Q = ∅`.

## What is verified, and how the proof differs from the book's

Verified in full (no `sorry`, standard axioms). The proof is the book's second moment,
`P(X = 0) ≤ E[X²]/E[X]² − 1`, with these differences:
* The pairs `(R, R')` are split at `|R' \ R| = H = ⌈(β log n + 3 log L)/log(1/q)⌉` instead of
  `|R ∩ R'| = i₀ = ⌊(1−β)L − 4 log_{1/q} L⌋` (the same up to `O(log L)`).
* Far pairs: instead of the book's sum `J` over `j` (rows of `Q` that miss both sets) and its
  multinomial estimate, each row is bounded against the product of the single probabilities, and
  the sum over the pairs `(T, T')` of missing sets is bounded by expanding `z^{|T ∩ T'|}`
  (`s113_sum_pow_inter_le`, `C(N−k, τ−k) ≤ C(N,τ)(τ/N)^k`); the result
  `π_{RR'}/π² ≤ (1−θ)^{−2τ} e^{(|M|+|Q|)θu/(1−θ)²} e^{(u/θ)τ²/N}` is the book's bound.
* Near pairs: bounded by `π`, counted by `H(d+1)^H · H(ρ+1)^H` (the book: `(ρd)^μ`).
* Explicit sufficient conditions for "large `n`" (`s113_step`: `L ≥ 1`, `3L ≤ n^{1−β}`,
  `L⁴ ≤ n`, `2 ≤ qL³`), and an explicit bound `e^{g(L)} + e^{a(L)} − 1` with
  `g(L) = −(1−4β) log(1/q) L² + O(L log L)` and `a(L) = O(1/L²)`.

Finding on hypotheses: `D ∩ Q = ∅` is not needed (an arrow `u → v` with `u ∈ Q ∩ D`, `v ∈ D` is
still its own coordinate; `s113` omits it). `|D| ≤ n` and `|M| + |Q| ≤ n` hold because all sets
lie in one set of `n` points. No error found in the statement or the proof.
-/

namespace Modal.Random

open Finset Filter Topology Real

/-- **Lemma 113, abstract form.** -/
theorem s113_abstract {p β : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hβ0 : 0 < β) (hβ : β < 1 / 4) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ sS N d ρ : ℕ, sS + N ≤ n → (n : ℝ) ^ (1 - β) ≤ d →
      d ≤ n → (n : ℝ) ^ (1 - β) ≤ N → coverL p n < n * (1 - p) ^ ρ →
      (n : ℝ) * (1 - p) ^ ρ ≤ coverL p n / (1 - p) →
      pr p (fun x : (Fin sS ⊕ Fin N) × Fin d → Bool =>
        ¬ ∃ R : Finset (Fin d), R.card = ρ ∧ s113Good ⌈2 * coverL p n⌉₊ R x) ≤ ε := by
  intro ε hε
  have hq0 : 0 < 1 - p := by linarith
  set lam := Real.log (1 / (1 - p)) with hlam
  have hlam0 : 0 < lam := Real.log_pos (by rw [lt_div_iff₀ hq0]; linarith)
  have hc : 0 < (1 - β) * lam := mul_pos (by linarith) hlam0
  -- the bound tends to `0`
  have hG : Tendsto (fun L => Real.exp (s113gN p β L) + (Real.exp (s113a p L) - 1)) atTop
      (𝓝 (0 + (1 - 1))) := by
    refine (Real.tendsto_exp_atBot.comp (s113_tendsto_gN hp0 hp1 hβ)).add ?_
    have := ((Real.continuous_exp.tendsto 0).comp (s113_tendsto_a hp1)).sub_const 1
    simpa using this
  simp only [sub_self, add_zero] at hG
  -- the conditions on `L`
  have hP : ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ 3 * L ≤ Real.exp ((1 - β) * lam * L) ∧
      L ^ 4 ≤ Real.exp (lam * L) ∧ 2 ≤ (1 - p) * L ^ 3 ∧
      Real.exp (s113gN p β L) + (Real.exp (s113a p L) - 1) < ε := by
    filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (6 / ((1 - β) * lam) ^ 2),
      eventually_ge_atTop (120 / lam ^ 5), eventually_ge_atTop (2 / (1 - p)),
      (tendsto_order.1 hG).2 ε hε] with L h1 h2 h3 h4 h5
    refine ⟨h1, ?_, ?_, ?_, h5⟩
    · have hx : 0 ≤ (1 - β) * lam * L := by positivity
      have := Real.quadratic_le_exp_of_nonneg hx
      have h2' : 6 ≤ ((1 - β) * lam) ^ 2 * L := by
        rwa [div_le_iff₀ (by positivity), mul_comm] at h2
      nlinarith [sq_nonneg ((1 - β) * lam * L)]
    · have hx : 0 ≤ lam * L := by positivity
      have := Real.pow_div_factorial_le_exp _ hx 5
      have h3' : 120 ≤ lam ^ 5 * L := by
        rwa [div_le_iff₀ (by positivity), mul_comm] at h3
      have e : (lam * L) ^ 5 / (Nat.factorial 5 : ℝ) = lam ^ 5 * L * L ^ 4 / 120 := by
        rw [Nat.factorial]; norm_num; ring
      rw [e] at this
      have : 120 * L ^ 4 ≤ lam ^ 5 * L * L ^ 4 :=
        mul_le_mul_of_nonneg_right h3' (by positivity)
      linarith
    · have h4' : 2 ≤ (1 - p) * L := by rwa [div_le_iff₀ hq0, mul_comm] at h4
      have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ h1
      have : L ≤ L ^ 3 := by nlinarith
      nlinarith
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((tendsto_coverL hp0 hp1).eventually hP)
  refine ⟨N₀, fun n hn sS N d ρ hsN hd1 hd2 hN1 hρ1 hρ2 => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hN₀ n hn
  have hLlam : coverL p n * lam = Real.log n := by
    have : lam ≠ 0 := hlam0.ne'
    rw [coverL, Real.logb, hlam, div_mul_cancel₀ _ this]
  have hn0 : (0 : ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp [coverL] at h1; linarith
    · exact_mod_cast h0
  have hexp : Real.exp (lam * coverL p n) = n := by
    rw [mul_comm, hLlam, Real.exp_log hn0]
  have hrpow : (n : ℝ) ^ (1 - β) = Real.exp ((1 - β) * lam * coverL p n) := by
    rw [Real.rpow_def_of_pos hn0, ← hLlam]; ring_nf
  have hstep := s113_step (β := β) hp0 hp1 hβ0 (sS := sS) h1 (hrpow ▸ h2) (hexp ▸ h3) h4 hsN
    hd1 (by exact_mod_cast hd2) hN1 hρ1 hρ2
  linarith

/-- The event of Lemma 113 in the random frame. -/
def s113Event {n : ℕ} (M Q D : Finset (Fin n)) (ρ τ : ℕ) (E : Config n) : Prop :=
  ∃ R ⊆ D, R.card = ρ ∧ (∀ u ∈ M, ∃ v ∈ R, E u v = true) ∧
    (Q.filter fun u => ∀ v ∈ R, E u v = false).card = τ

/-- The event of Lemma 113 has the probability of its abstract form. -/
lemma s113_transfer {p : ℝ} {n : ℕ} (M Q D : Finset (Fin n)) (hMQ : Disjoint M Q) (ρ τ : ℕ) :
    prob p (fun E => ¬ s113Event M Q D ρ τ E) =
      pr p (fun x : (Fin M.card ⊕ Fin Q.card) × Fin D.card → Bool =>
        ¬ ∃ R : Finset (Fin D.card), R.card = ρ ∧ s113Good τ R x) := by
  classical
  let eM : Fin M.card → Fin n := fun i => (M.equivFin.symm i).1
  let eQ : Fin Q.card → Fin n := fun i => (Q.equivFin.symm i).1
  let eD : Fin D.card → Fin n := fun j => (D.equivFin.symm j).1
  have heM : Function.Injective eM := fun a b h => M.equivFin.symm.injective (Subtype.ext h)
  have heQ : Function.Injective eQ := fun a b h => Q.equivFin.symm.injective (Subtype.ext h)
  have heD : Function.Injective eD := fun a b h => D.equivFin.symm.injective (Subtype.ext h)
  have heMm : ∀ i, eM i ∈ M := fun i => (M.equivFin.symm i).2
  have heQm : ∀ i, eQ i ∈ Q := fun i => (Q.equivFin.symm i).2
  have heDm : ∀ j, eD j ∈ D := fun j => (D.equivFin.symm j).2
  have heM_surj : ∀ u ∈ M, ∃ i, eM i = u := fun u hu => ⟨M.equivFin ⟨u, hu⟩, by simp [eM]⟩
  have heQ_surj : ∀ u ∈ Q, ∃ i, eQ i = u := fun u hu => ⟨Q.equivFin ⟨u, hu⟩, by simp [eQ]⟩
  have heD_surj : ∀ v ∈ D, ∃ j, eD j = v := fun v hv => ⟨D.equivFin ⟨v, hv⟩, by simp [eD]⟩
  let eR : Fin M.card ⊕ Fin Q.card → Fin n := Sum.elim eM eQ
  have heR : Function.Injective eR := by
    rintro (a | a) (b | b) h
    · exact congrArg _ (heM h)
    · have h' : eM a = eQ b := h
      exact absurd (h' ▸ heQm b) (Finset.disjoint_left.1 hMQ (heMm a))
    · have h' : eQ a = eM b := h
      exact absurd (h' ▸ heQm a) (Finset.disjoint_left.1 hMQ (heMm b))
    · exact congrArg _ (heQ h)
  let e : (Fin M.card ⊕ Fin Q.card) × Fin D.card → Fin n × Fin n := fun c => (eR c.1, eD c.2)
  have he : Function.Injective e := fun c c' h =>
    Prod.ext (heR (congrArg Prod.fst h)) (heD (congrArg Prod.snd h))
  rw [prob_eq_pr, ← pr_comp (p := p) he]
  refine pr_congr fun x => not_congr ?_
  -- the map of subsets of `D`
  have hmapD : ∀ R' : Finset (Fin D.card), ∀ v, v ∈ R'.map ⟨eD, heD⟩ ↔ ∃ j ∈ R', eD j = v := by
    intro R' v; simp
  have hmiss : ∀ R' : Finset (Fin D.card),
      ((Q.filter fun u => ∀ v ∈ R'.map ⟨eD, heD⟩, x (u, v) = false).card =
        (s113Miss R' (fun j => x (e j))).card) := by
    intro R'
    rw [← card_map ⟨eQ, heQ⟩]
    congr 1
    ext u
    simp only [mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk, s113Miss, mem_univ,
      true_and]
    constructor
    · rintro ⟨huQ, hu⟩
      obtain ⟨i, rfl⟩ := heQ_surj u huQ
      exact ⟨i, fun j hj => hu _ ⟨j, hj, rfl⟩, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨heQm i, fun v ⟨j, hj, hjv⟩ => hjv ▸ hi j hj⟩
  constructor
  · rintro ⟨R, hRD, hRc, hM, hQ⟩
    let R' : Finset (Fin D.card) := univ.filter (fun j => eD j ∈ R)
    have hR' : R'.map ⟨eD, heD⟩ = R := by
      ext v
      simp only [R', Finset.mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact hj
      · intro hv; obtain ⟨j, rfl⟩ := heD_surj v (hRD hv); exact ⟨j, hv, rfl⟩
    refine ⟨R', by rw [← card_map ⟨eD, heD⟩, hR', hRc], fun s => ?_, ?_⟩
    · obtain ⟨v, hv, hx⟩ := hM (eM s) (heMm s)
      obtain ⟨j, rfl⟩ := heD_surj v (hRD hv)
      exact ⟨j, by simpa [R'] using hv, hx⟩
    · rw [← hmiss, hR']; exact hQ
  · rintro ⟨R', hRc, hM, hQ⟩
    refine ⟨R'.map ⟨eD, heD⟩, ?_, by rw [card_map, hRc], fun u hu => ?_, ?_⟩
    · intro v hv
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.1 hv
      exact heDm j
    · obtain ⟨i, rfl⟩ := heM_surj u hu
      obtain ⟨j, hj, hx⟩ := hM i
      exact ⟨eD j, mem_map_of_mem _ hj, hx⟩
    · rw [hmiss]; exact hQ

/-- **Lemma 113** in the random frame, without the hypothesis `D ∩ Q = ∅`. -/
theorem s113 {p β : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hβ0 : 0 < β) (hβ : β < 1 / 4) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (M Q D : Finset (Fin n)) (ρ : ℕ), Disjoint M Q →
      (n : ℝ) ^ (1 - β) ≤ D.card → (n : ℝ) ^ (1 - β) ≤ Q.card →
      coverL p n < n * (1 - p) ^ ρ → (n : ℝ) * (1 - p) ^ ρ ≤ coverL p n / (1 - p) →
      prob p (fun E => ¬ s113Event M Q D ρ ⌈2 * coverL p n⌉₊ E) ≤ ε := by
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := s113_abstract hp0 hp1 hβ0 hβ ε hε
  refine ⟨N₀, fun n hn M Q D ρ hMQ hD hQ hρ1 hρ2 => ?_⟩
  rw [s113_transfer M Q D hMQ]
  refine hN₀ n hn _ _ _ ρ ?_ hD ?_ hQ hρ1 hρ2
  · rw [← card_union_of_disjoint hMQ]; simpa using card_le_univ (M ∪ Q)
  · simpa using card_le_univ D

/-- **Lemma 113** (book: Lemma A.2), with the book's hypotheses (`D ∩ Q = ∅` is not used). -/
theorem s113_book {p β : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hβ0 : 0 < β) (hβ : β < 1 / 4) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (M Q D : Finset (Fin n)) (ρ : ℕ), Disjoint D Q →
      Disjoint M Q → (n : ℝ) ^ (1 - β) ≤ D.card → (n : ℝ) ^ (1 - β) ≤ Q.card →
      coverL p n < n * (1 - p) ^ ρ → (n : ℝ) * (1 - p) ^ ρ ≤ coverL p n / (1 - p) →
      prob p (fun E => ¬ s113Event M Q D ρ ⌈2 * coverL p n⌉₊ E) ≤ ε := by
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := s113 hp0 hp1 hβ0 hβ ε hε
  exact ⟨N₀, fun n hn M Q D ρ _ hMQ => hN₀ n hn M Q D ρ hMQ⟩

end Modal.Random
