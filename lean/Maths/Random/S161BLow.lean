import Maths.Random.ChenStein
import Maths.Statements.S160
import Maths.Statements.S161

/-!
# S161, part B1: Chen–Stein for the configurations of one window, at a fixed size

Theorem 161 (monograph Theorem 8.13), Claim 2 of the proof, for the event `W = 0` only.
`W = s093W β q I` is the number of configurations `(v, R, Q, T)` with `|R| = q + 1`, `|Q| = q`,
`|T| ∈ I` whose event `H_ω` holds (Theorem 93; `s093Cs n q I`).

* `s161b_card_mem`: every point lies in the same number of configurations of given sizes,
  `#{ω : u ∈ S_ω} · n = (∑ sizes) · #configurations` (by swapping two points).
* `s161b_b1`: `b₁ ≤ (S²/n) E[W]²` when every configuration has at most `S` points; here the
  neighbourhood of `ω` is `s161bB q I ω = {ω' : S_ω' ∩ S_ω ≠ ∅}`.
* `s161b_zero_fixed`: `|P(W = 0) - e^{-E W}| ≤ 2 (S²/n) E[W]² + (E[W²] - E[W] - E[W]²)`
  (`chenStein_zero_moment` with Claim 1, `s161_dep`).
* `s161b_zero`: with the second moment of Corollary 160 (`s160_second_moment`), for the window
  `I_A` and `q 2^q ≤ n ≤ 3 q 2^q`: `|P(W = 0) - e^{-E W}| ≤ 2δ E[W] + 18δ E[W]²`.
* `s161b_prob_ge`: `Pr(𝒢_n ↠ ℱ) ≥ 1 - e^{-E W} - 3δ E[W] - 18δ E[W]²` under (P1)–(P3).

Difference from the book: `b₂` is not bounded class by class; with `b₃ = 0` one has
`b₂ - b₁ = E[W²] - E[W] - E[W]²` exactly (`chenStein_b2_eq`), and the right side is bounded by
the second moment of Corollary 160. So only `b₁` is new.
-/

namespace Modal.Random

open Finset Real

variable {n : ℕ}

/-! ## Every point lies in the same number of configurations -/

section Count

variable {m : ℕ}

/-- A configuration with the points `u`, `v` exchanged. -/
def s161bSw (u v : Fin n) (ω : Fin m → Finset (Fin n)) : Fin m → Finset (Fin n) :=
  fun a => (ω a).map (Equiv.swap u v).toEmbedding

lemma s161b_mem_sw {u v w : Fin n} {ω : Fin m → Finset (Fin n)} {a : Fin m} :
    w ∈ s161bSw u v ω a ↔ Equiv.swap u v w ∈ ω a := by
  unfold s161bSw
  rw [Finset.mem_map_equiv, Equiv.symm_swap]

lemma s161b_sw_sw (u v : Fin n) (ω : Fin m → Finset (Fin n)) :
    s161bSw u v (s161bSw u v ω) = ω := by
  funext a
  ext w
  rw [s161b_mem_sw, s161b_mem_sw, Equiv.swap_apply_self]

lemma s161b_sw_cfg {s : Fin m → ℕ} (u v : Fin n) {ω : Fin m → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n s) : s161bSw u v ω ∈ s062Cfg n s := by
  obtain ⟨hc, hd⟩ := s062_mem_cfg.1 hω
  refine s062_mem_cfg.2 ⟨fun a => ?_, fun a b hab => ?_⟩
  · unfold s161bSw
    rw [Finset.card_map, hc]
  · unfold s161bSw
    exact (Finset.disjoint_map _).2 (hd a b hab)

lemma s161b_card_mem_eq (s : Fin m → ℕ) (u v : Fin n) :
    ((s062Cfg n s).filter fun ω => u ∈ s062U ω).card =
      ((s062Cfg n s).filter fun ω => v ∈ s062U ω).card := by
  refine Finset.card_bij' (fun ω _ => s161bSw u v ω) (fun ω _ => s161bSw u v ω) ?_ ?_
    (fun ω _ => s161b_sw_sw u v ω) (fun ω _ => s161b_sw_sw u v ω)
  · intro ω hω
    rw [mem_filter] at hω ⊢
    refine ⟨s161b_sw_cfg u v hω.1, ?_⟩
    obtain ⟨a, ha⟩ := s062_mem_U.1 hω.2
    exact s062_mem_U.2 ⟨a, s161b_mem_sw.2 (by rwa [Equiv.swap_apply_right])⟩
  · intro ω hω
    rw [mem_filter] at hω ⊢
    refine ⟨s161b_sw_cfg u v hω.1, ?_⟩
    obtain ⟨a, ha⟩ := s062_mem_U.1 hω.2
    exact s062_mem_U.2 ⟨a, s161b_mem_sw.2 (by rwa [Equiv.swap_apply_left])⟩

/-- **Every point lies in the same number of configurations.** -/
theorem s161b_card_mem (s : Fin m → ℕ) (u : Fin n) :
    (((s062Cfg n s).filter fun ω => u ∈ s062U ω).card : ℝ) * n =
      ((∑ a, s a : ℕ) : ℝ) * ((s062Cfg n s).card : ℝ) := by
  have h1 : ∑ v : Fin n, ((s062Cfg n s).filter fun ω => v ∈ s062U ω).card =
      ∑ ω ∈ s062Cfg n s, (s062U ω).card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp
  have h2 : ∑ v : Fin n, ((s062Cfg n s).filter fun ω => v ∈ s062U ω).card =
      n * ((s062Cfg n s).filter fun ω => u ∈ s062U ω).card := by
    rw [Finset.sum_congr rfl fun v _ => s161b_card_mem_eq s v u]
    simp
  have h3 : ∑ ω ∈ s062Cfg n s, (s062U ω).card = (s062Cfg n s).card * ∑ a, s a := by
    rw [Finset.sum_congr rfl fun ω hω => s062_card_U hω]
    simp
  have h4 : n * ((s062Cfg n s).filter fun ω => u ∈ s062U ω).card =
      (s062Cfg n s).card * ∑ a, s a := by rw [← h2, h1, h3]
  have h5 := congrArg (Nat.cast : ℕ → ℝ) h4
  push_cast at h5 ⊢
  linarith

end Count

/-! ## `b₁` -/

section B1

open Classical

/-- The neighbourhood of `ω`: the configurations that share a point with it. -/
noncomputable def s161bB (q : ℕ) (I : Finset ℕ) (ω : Fin 4 → Finset (Fin n)) :
    Finset (Fin 4 → Finset (Fin n)) :=
  (s093Cs n q I).filter fun ω' => ¬ Disjoint (s062U ω) (s062U ω')

lemma s161b_sum_sz (q t : ℕ) : ∑ a, s093sz q t a = 2 * q + 2 + t := by
  rw [Fin.sum_univ_four]
  simp only [s093sz, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  omega

/-- The configurations through a point `u`, weighted by their probabilities. -/
lemma s161b_sum_mem (β : Fin 4 → Bool) (q : ℕ) (I : Finset ℕ) (u : Fin n) :
    (∑ ω ∈ (s093Cs n q I).filter (fun ω => u ∈ s062U ω), pr (1 / 2 : ℝ) (s093H β ω)) * n =
      ∑ t ∈ I, ((2 * q + 2 + t : ℕ) : ℝ) *
        (((s062Cfg n (s093sz q t)).card : ℝ) * s093pi n q t) := by
  rw [Finset.sum_filter, s093_sum_Cs, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  have e : ∑ ω ∈ s062Cfg n (s093sz q t),
      (if u ∈ s062U ω then pr (1 / 2 : ℝ) (s093H β ω) else 0) =
      (((s062Cfg n (s093sz q t)).filter fun ω => u ∈ s062U ω).card : ℝ) * s093pi n q t := by
    rw [← Finset.sum_filter, Finset.sum_congr rfl fun ω hω =>
      s093_pr_H_eq β (Finset.mem_filter.1 hω).1, Finset.sum_const, nsmul_eq_mul]
  rw [e, mul_right_comm, s161b_card_mem, s161b_sum_sz]
  ring

/-- **`b₁ ≤ (S²/n) E[W]²`**, `S` a bound for the number of points of a configuration. -/
theorem s161b_b1 (β : Fin 4 → Bool) {q S : ℕ} {I : Finset ℕ} (hS : ∀ t ∈ I, 2 * q + 2 + t ≤ S)
    (hn : 1 ≤ n) :
    ∑ ω ∈ s093Cs n q I, ∑ ω' ∈ s093Cs n q I ∩ s161bB q I ω,
        pr (1 / 2 : ℝ) (s093H β ω) * pr (1 / 2 : ℝ) (s093H β ω') ≤
      (S : ℝ) ^ 2 / n * ex (1 / 2 : ℝ) (s093W (n := n) β q I) ^ 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hp0 : ∀ ω : Fin 4 → Finset (Fin n), 0 ≤ pr (1 / 2 : ℝ) (s093H β ω) := fun ω =>
    pr_nonneg (by norm_num) (by norm_num) _
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = ex (1 / 2 : ℝ) (s093W (n := n) β q I) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE]; exact s160_EW_nonneg β q I
  -- through one point
  have hpt : ∀ u : Fin n,
      ∑ ω ∈ (s093Cs n q I).filter (fun ω => u ∈ s062U ω), pr (1 / 2 : ℝ) (s093H β ω) ≤
        S * E / n := fun u => by
    rw [le_div_iff₀ hn0, s161b_sum_mem, hE, s093_ex_W_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht => ?_
    refine mul_le_mul_of_nonneg_right (by exact_mod_cast hS t ht) ?_
    exact mul_nonneg (Nat.cast_nonneg _) (s093pi_nonneg n q t)
  -- the neighbours of one configuration
  have hnb : ∀ ω ∈ s093Cs n q I, ∑ ω' ∈ s093Cs n q I ∩ s161bB q I ω,
      pr (1 / 2 : ℝ) (s093H β ω') ≤ S * (S * E / n) := fun ω hω => by
    obtain ⟨t, ht, hωt⟩ := s093_mem_Cs.1 hω
    have hcard : (s062U ω).card ≤ S := by
      rw [s093_card_S hωt]
      have := hS t ht
      omega
    calc ∑ ω' ∈ s093Cs n q I ∩ s161bB q I ω, pr (1 / 2 : ℝ) (s093H β ω')
        ≤ ∑ ω' ∈ s093Cs n q I ∩ s161bB q I ω, ∑ u ∈ s062U ω,
            (if u ∈ s062U ω' then pr (1 / 2 : ℝ) (s093H β ω') else 0) := by
          refine Finset.sum_le_sum fun ω' hω' => ?_
          have hnd := (Finset.mem_filter.1 (Finset.mem_inter.1 hω').2).2
          obtain ⟨u, hu1, hu2⟩ := Finset.not_disjoint_iff.1 hnd
          have := Finset.single_le_sum (f := fun u =>
            if u ∈ s062U ω' then pr (1 / 2 : ℝ) (s093H β ω') else 0)
            (fun u _ => by split_ifs; exacts [hp0 _, le_rfl]) hu1
          simpa [hu2] using this
      _ ≤ ∑ ω' ∈ s093Cs n q I, ∑ u ∈ s062U ω,
            (if u ∈ s062U ω' then pr (1 / 2 : ℝ) (s093H β ω') else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun ω' _ _ =>
            Finset.sum_nonneg fun u _ => by split_ifs; exacts [hp0 _, le_rfl]
      _ = ∑ u ∈ s062U ω, ∑ ω' ∈ (s093Cs n q I).filter (fun ω' => u ∈ s062U ω'),
            pr (1 / 2 : ℝ) (s093H β ω') := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun u _ => (Finset.sum_filter _ _).symm
      _ ≤ ∑ _u ∈ s062U ω, S * E / n := Finset.sum_le_sum fun u _ => hpt u
      _ = (s062U ω).card * (S * E / n) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ S * (S * E / n) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  calc ∑ ω ∈ s093Cs n q I, ∑ ω' ∈ s093Cs n q I ∩ s161bB q I ω,
        pr (1 / 2 : ℝ) (s093H β ω) * pr (1 / 2 : ℝ) (s093H β ω')
      ≤ ∑ ω ∈ s093Cs n q I, pr (1 / 2 : ℝ) (s093H β ω) * (S * (S * E / n)) := by
        refine Finset.sum_le_sum fun ω hω => ?_
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hnb ω hω) (hp0 ω)
    _ = (S : ℝ) ^ 2 / n * E ^ 2 := by
        rw [← Finset.sum_mul, ← s093_ex_W, ← hE]
        ring
    _ = _ := by rw [hE]

/-- **Chen–Stein for the configurations of a window, at a fixed size**:
`|P(W = 0) - e^{-E W}| ≤ 2 (S²/n) E[W]² + (E[W²] - E[W] - E[W]²)`. -/
theorem s161b_zero_fixed (β : Fin 4 → Bool) {q S : ℕ} {I : Finset ℕ}
    (hS : ∀ t ∈ I, 2 * q + 2 + t ≤ S) (hn : 1 ≤ n) :
    |pr (1 / 2 : ℝ) (fun x => ∀ ω ∈ s093Cs n q I, ¬ s093H β ω x) -
        exp (-(ex (1 / 2 : ℝ) (s093W (n := n) β q I)))| ≤
      2 * ((S : ℝ) ^ 2 / n * ex (1 / 2 : ℝ) (s093W (n := n) β q I) ^ 2) +
        (ex (1 / 2 : ℝ) (fun x => s093W (n := n) β q I x ^ 2) -
          ex (1 / 2 : ℝ) (s093W (n := n) β q I) -
          ex (1 / 2 : ℝ) (s093W (n := n) β q I) ^ 2) := by
  have h := chenStein_zero_moment (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    (s093Cs n q I) (s093H β) (s161bB q I) (fun ω hω => by
      obtain ⟨t, ht, hωt⟩ := s093_mem_Cs.1 hω
      refine Finset.mem_filter.2 ⟨hω, ?_⟩
      rw [Finset.disjoint_self_iff_empty]
      intro h0
      have := s093_card_S hωt
      rw [h0] at this
      simp at this)
    (fun ω => {e : Fin n × Fin n | e.2 ∈ s062U ω})
    (fun ω hω => by
      obtain ⟨t, ht, hωt⟩ := s093_mem_Cs.1 hω
      exact s161_dep β hωt)
    (fun ω hω ω' hω' hB => by
      obtain ⟨t', ht', hωt'⟩ := s093_mem_Cs.1 hω'
      have hd : Disjoint (s062U ω) (s062U ω') := by
        by_contra hnd
        exact hB (Finset.mem_filter.2 ⟨hω', hnd⟩)
      refine (s161_dep β hωt').mono fun e he => ?_
      exact fun he' => Finset.disjoint_left.1 hd he' he)
  have e2 : ex (1 / 2 : ℝ) (fun x => s093W (n := n) β q I x ^ 2) =
      ∑ ω ∈ s093Cs n q I, ∑ ω' ∈ s093Cs n q I,
        pr (1 / 2 : ℝ) (fun x => s093H β ω x ∧ s093H β ω' x) := by
    unfold s093W
    exact chenStein_ex_sq _ _
  rw [← s093_ex_W, ← e2] at h
  have hb1 := s161b_b1 (n := n) β hS hn
  linarith

end B1

/-! ## With the second moment of Corollary 160 -/

section Window

variable {A q : ℕ} {δ : ℝ}

/-- **Claim 2 for `W = 0`, at a fixed size**: `|P(W = 0) - e^{-E W}| ≤ 2δ E[W] + 18δ E[W]²`
for the window `I_A` and `q 2^q ≤ n ≤ 3 q 2^q`, `q` large (`S160Facts A δ q`). -/
theorem s161b_zero (F : S160Facts A δ q) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hn1 : q * 2 ^ q ≤ n) (hn2 : n ≤ 3 * q * 2 ^ q) (β : Fin 4 → Bool) :
    |pr (1 / 2 : ℝ) (fun x => ∀ ω ∈ s093Cs n q (s160I A q), ¬ s093H β ω x) -
        exp (-(ex (1 / 2 : ℝ) (s093W (n := n) β q (s160I A q))))| ≤
      2 * δ * ex (1 / 2 : ℝ) (s093W (n := n) β q (s160I A q)) +
        18 * δ * ex (1 / 2 : ℝ) (s093W (n := n) β q (s160I A q)) ^ 2 := by
  have hq := s160_q_ge F
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have h2q : (0 : ℝ) < 2 ^ q := by positivity
  have hS : ∀ t ∈ s160I A q, 2 * q + 2 + t ≤ 5 * q := fun t ht => by
    have := s160_B_le F
    simp only [s160I, Finset.mem_Icc] at ht
    omega
  have hn : 1 ≤ n := le_trans (Nat.one_le_iff_ne_zero.2 (by positivity)) hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h := s161b_zero_fixed (n := n) β hS hn
  have h2 := s160_second_moment (n := n) F hδ0 hδ1 hn1 hn2 β
  have hE0 := s160_EW_nonneg (n := n) β q (s160I A q)
  -- `(5q)²/n ≤ δ/2`
  have hsm : ((5 * q : ℕ) : ℝ) ^ 2 / n ≤ δ / 2 := by
    have hu := s160_qu F
    have hn1' : (q : ℝ) * 2 ^ q ≤ n := by exact_mod_cast hn1
    rw [div_le_iff₀ hn0]
    have e : (1 / 2 : ℝ) ^ q * 2 ^ q = 1 := by
      rw [← mul_pow]; norm_num
    have h3 : (q : ℝ) ≤ δ / 5000 * 2 ^ q := by
      have := mul_le_mul_of_nonneg_right hu h2q.le
      rw [mul_assoc, e, mul_one] at this
      exact this
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h3 hq0.le, mul_pos hδ0 hq0]
  have hb : 2 * (((5 * q : ℕ) : ℝ) ^ 2 / n *
      ex (1 / 2 : ℝ) (s093W (n := n) β q (s160I A q)) ^ 2) ≤
      δ * ex (1 / 2 : ℝ) (s093W (n := n) β q (s160I A q)) ^ 2 := by
    have := mul_le_mul_of_nonneg_right hsm
      (sq_nonneg (ex (1 / 2 : ℝ) (s093W (n := n) β q (s160I A q))))
    linarith
  linarith

variable {X : Type*} {RF : X → X → Prop} {cx ch cy cr cq ct : X}

/-- **The probability of a partition at a fixed size, lower side**:
`Pr(𝒢_n ↠ ℱ) ≥ 1 - e^{-E W} - 3δ E[W] - 18δ E[W]²`. -/
theorem s161b_prob_ge (H : S093Hyp RF cx ch cy cr cq ct) {β : Fin 4 → Bool}
    (hβ0 : RF cy cy ↔ β 0 = true) (hβ1 : RF cr cy ↔ β 1 = true) (hβ2 : RF cq cy ↔ β 2 = true)
    (hβ3 : RF ct cy ↔ β 3 = true) (F : S160Facts A δ q) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hn1 : q * 2 ^ q ≤ n) (hn2 : n ≤ 3 * q * 2 ^ q) :
    1 - exp (-(ex (1 / 2 : ℝ) (s093W (n := n) β q (s160I A q)))) -
        (3 * δ * ex (1 / 2 : ℝ) (s093W (n := n) β q (s160I A q)) +
          18 * δ * ex (1 / 2 : ℝ) (s093W (n := n) β q (s160I A q)) ^ 2) ≤
      prob (1 / 2 : ℝ) (fun E : Config n => Modal.MapsOnto (rel E) RF) := by
  classical
  have hq := s160_q_ge F
  have hI : ∀ t ∈ s160I A q, q ≤ t ∧ t ≤ s160M A q := fun t ht => by
    simp only [s160I, Finset.mem_Icc, s160t0] at ht
    omega
  have hz := s161b_zero (n := n) F hδ0 hδ1 hn1 hn2 β
  obtain ⟨Cs, hCs⟩ : ∃ Cs, Cs = s093Cs n q (s160I A q) := ⟨_, rfl⟩
  rw [← hCs] at hz
  -- a configuration without failure gives a partition
  have hprob : pr (1 / 2 : ℝ) (fun x => ∃ ω ∈ Cs, s093H β ω x ∧ ¬ s093Fail ω x) ≤
      prob (1 / 2 : ℝ) (fun E : Config n => Modal.MapsOnto (rel E) RF) := by
    rw [prob_eq_pr]
    refine pr_mono (by norm_num) (by norm_num) fun x hx => ?_
    obtain ⟨ω, hω, hc⟩ := hx
    rw [hCs] at hω
    obtain ⟨t, ht, hωt⟩ := s093_mem_Cs.1 hω
    exact s093_partition H hβ0 hβ1 hβ2 hβ3 (by omega) (by have := (hI t ht).1; omega) hωt
      hc.1 hc.2
  -- the failures
  have hfail : pr (1 / 2 : ℝ) (fun x => ∃ ω ∈ Cs, s093H β ω x ∧ s093Fail ω x) ≤
      δ * ex (1 / 2 : ℝ) (s093W (n := n) β q (s160I A q)) := by
    refine (pr_exists_le (by norm_num) (by norm_num) Cs _).trans ?_
    rw [s093_ex_W, ← hCs, Finset.mul_sum]
    refine Finset.sum_le_sum fun ω hω => ?_
    rw [hCs] at hω
    obtain ⟨t, ht, hωt⟩ := s093_mem_Cs.1 hω
    have h1 := s093_pr_H_fail β hωt
    rw [s093_card_S hωt] at h1
    have hp := pr_nonneg (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (s093H β ω)
    have := mul_le_mul_of_nonneg_left (s160_fail F hn1 (hI t ht).2) hp
    linarith
  -- some configuration holds
  have hsome : pr (1 / 2 : ℝ) (fun x => ∃ ω ∈ Cs, s093H β ω x) =
      1 - pr (1 / 2 : ℝ) (fun x => ∀ ω ∈ Cs, ¬ s093H β ω x) := by
    have h := pr_add_not (p := (1 / 2 : ℝ)) (fun x => ∀ ω ∈ Cs, ¬ s093H β ω x)
    have e : pr (1 / 2 : ℝ) (fun x => ¬ ∀ ω ∈ Cs, ¬ s093H β ω x) =
        pr (1 / 2 : ℝ) (fun x => ∃ ω ∈ Cs, s093H β ω x) :=
      pr_congr fun x => by push Not; rfl
    linarith
  have hor : pr (1 / 2 : ℝ) (fun x => ∃ ω ∈ Cs, s093H β ω x) ≤
      pr (1 / 2 : ℝ) (fun x => ∃ ω ∈ Cs, s093H β ω x ∧ ¬ s093Fail ω x) +
        pr (1 / 2 : ℝ) (fun x => ∃ ω ∈ Cs, s093H β ω x ∧ s093Fail ω x) := by
    refine le_trans (pr_mono (by norm_num) (by norm_num) fun x hx => ?_)
      (pr_or_le (by norm_num) (by norm_num) _ _)
    obtain ⟨ω, hω, hH⟩ := hx
    by_cases hf : s093Fail ω x
    · exact Or.inr ⟨ω, hω, hH, hf⟩
    · exact Or.inl ⟨ω, hω, hH, hf⟩
  have hz' := (abs_le.1 hz).2
  linarith

end Window

end Modal.Random
