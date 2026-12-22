import Maths.Random.S166Part93
import Maths.Random.S166A
import Maths.Statements.S093

/-!
# S166, part 4: Corollary 166 (b), the frames of Theorem 93 with further complete points

* `s166_at93`: Theorem 93 at one size for `ℱ^{+r}` (`S093_at`), with the same constant
  `c_* = s093c`, when `q ≥ 40000`, `5(r+1) ≤ 2^q` and the block term is at most `1/2`.
* `S166b`: there is `q₀` (depending on `r`) such that `Pr(𝒢_n ↠ ℱ^{+r}) ≥ c_*` for every
  `q ≥ q₀` and every `n` in the window `𝒩_q`; `S166b_frequently`, `S166b_not_absent`.
* `s166_osc_of`, `S166b_oscillating`: if moreover `ℱ` is almost absent, then `ℱ^{+r}` is
  oscillating, with lower limit `0` and upper limit at least `c_*`.
-/

namespace Modal.Random

open Modal Modal.Paths Finset Filter Real Topology

section Main

variable {X : Type*} {RF : X → X → Prop} {cx ch cy cr cq ct : X}

/-- **Corollary 166 (b)** at one size. -/
theorem s166_at93 (H : S093Hyp RF cx ch cy cr cq ct) (r : ℕ) {q n : ℕ} (hq : 40000 ≤ q)
    (hqr : 5 * (r + 1) ≤ 2 ^ q) (hw : s093Win q n)
    (hblk : ((r : ℝ) + 3) * ((n : ℝ) * (1 - 1 / (16 * ((r : ℝ) + 1))) ^ n) ≤ 1 / 2) :
    s093c ≤ s071pi (1 / 2) (s081Plus RF r) n := by
  classical
  set β : Fin 4 → Bool := ![decide (RF cy cy), decide (RF cr cy), decide (RF cq cy),
    decide (RF ct cy)] with hβ
  have F := s093_facts hq
  obtain ⟨hn1, hn2⟩ := s093_win_bounds F hw
  have hEW := s093_EW_ge β hq hw
  have hs := F.s200
  have hq4 : 4 ≤ q := by omega
  have hI : ∀ t ∈ s093Iq q, q ≤ t ∧ t ≤ s093Mq q := fun t ht => by
    simp only [s093Iq, Finset.mem_Icc, s093t0] at ht
    unfold s093Mq s093t0; omega
  have hqM : q + 1 ≤ s093Mq q := by unfold s093Mq s093t0; omega
  have hm₁ : ∀ c : ℕ, 3 * s093Mq q < 4 * c → q + 1 - c ≤ s093m1 q := fun c hc => by
    unfold s093m1
    have h1 := Nat.div_add_mod (3 * s093Mq q + 1) 4
    have h2 := Nat.mod_lt (3 * s093Mq q + 1) (show 4 > 0 by norm_num)
    omega
  have h2 := s093_second_moment (n := n) β hq4 hI hqM hm₁ (s093_R_Bn F hn1)
    (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 2 ^ 100) (s093_R_Wq F hn2) (s093_R_Wr F hn2)
  have he3 := s093_R_eps3 F hn2
  have hed := s093_R_epsd F hn2
  have hΦ := s093_R_Phi F hn1 hn2
  -- the failure events
  have hfail : ∀ t ∈ s093Iq q, 2 * ((n : ℝ) * (3 / 4 : ℝ) ^ (n - ((q + 1) + q + t + 1))) +
      ((r : ℝ) + 1) * ((n : ℝ) * (3 / 4 : ℝ) ^ (n / (r + 1) - ((q + 1) + q + t + 1))) ≤
      1 / 2 := by
    intro t ht
    have htM := (hI t ht).2
    have hM2 := s093_M_le2 F
    set u := (q + 1) + q + t + 1 with hu
    set m := n / (r + 1) - u with hm
    have hu4 : u + 1 ≤ 5 * q := by omega
    have hnat : 2 * (r + 1) * (u + 1) ≤ n := by
      have h1 : 2 * (r + 1) * (u + 1) ≤ 2 * (r + 1) * (5 * q) := Nat.mul_le_mul_left _ hu4
      have h2 : 2 * (r + 1) * (5 * q) = 2 * q * (5 * (r + 1)) := by ring
      have h3 : 2 * q * (5 * (r + 1)) ≤ 2 * q * 2 ^ q := Nat.mul_le_mul_left _ hqr
      omega
    have hpow := s166_blk_pow (s166_blk_nat hnat)
    have hmn : m ≤ n - u := Nat.sub_le_sub_right (Nat.div_le_self _ _) _
    have h34 : (3 / 4 : ℝ) ^ m ≤ (7 / 8 : ℝ) ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
    have h34' : (3 / 4 : ℝ) ^ (n - u) ≤ (3 / 4 : ℝ) ^ m :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hmn
    set c := (1 - 1 / (16 * ((r : ℝ) + 1))) ^ n with hc
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have k1 : (n : ℝ) * (3 / 4 : ℝ) ^ (n - u) ≤ n * c :=
      mul_le_mul_of_nonneg_left (h34'.trans (h34.trans hpow)) hn0
    have k2 : (n : ℝ) * (3 / 4 : ℝ) ^ m ≤ n * c :=
      mul_le_mul_of_nonneg_left (h34.trans hpow) hn0
    have k3 : ((r : ℝ) + 1) * ((n : ℝ) * (3 / 4 : ℝ) ^ m) ≤ ((r : ℝ) + 1) * (n * c) :=
      mul_le_mul_of_nonneg_left k2 (by linarith)
    linarith
  have hP := s166_prob_ge93 H r (β := β) (by simp [hβ]) (by simp [hβ]) (by simp [hβ])
    (by simp [hβ]) (q := q) (by omega) (I := s093Iq q)
    (fun t ht => by have := (hI t ht).1; omega) (φ := 1 / 2) hfail (by norm_num)
  set E := ex (1 / 2 : ℝ) (s093W (n := n) β q (s093Iq q))
  set E2 := ex (1 / 2 : ℝ) (fun x => s093W (n := n) β q (s093Iq q) x ^ 2)
  set pP := prob (1 / 2 : ℝ) (fun E : Config n => Modal.MapsOnto (rel E) (s081Plus RF r))
  have hE0 : 0 < E := lt_of_lt_of_le (exp_pos _) hEW
  have hπ0 : 0 ≤ pP := prob_nonneg (by norm_num) (by norm_num) _
  have hE2 : E2 ≤ 3 * E + 2 * E ^ 2 := by
    refine h2.trans ?_
    have k1 := mul_le_mul_of_nonneg_right hΦ (sq_nonneg E)
    have k2 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (le_refl (1 : ℝ)) he3) hed)
      hE0.le
    exact (add_le_add k2 k1).trans (le_of_eq (by ring))
  -- `(E/2)² ≤ π E₂ ≤ π (3E + 2E²)`
  have hmain : (E * (1 - 1 / 2)) ^ 2 ≤ pP * (3 * E + 2 * E ^ 2) :=
    hP.trans (mul_le_mul_of_nonneg_left hE2 hπ0)
  have hπ : E / (12 + 8 * E) ≤ pP := by
    rw [div_le_iff₀ (by positivity)]
    have : E ^ 2 ≤ pP * (12 * E + 8 * E ^ 2) := by nlinarith
    nlinarith
  unfold s071pi
  calc s093c = exp (-35) / (12 + 8 * exp (-35)) := rfl
    _ ≤ E / (12 + 8 * E) := s093_mono (exp_pos _).le hEW
    _ ≤ pP := hπ

/-- **Corollary 166 (b)**: the conclusion of Theorem 93 for `ℱ^{+r}`, with the same constant
`c_*` and a `q₀` that depends on `r`. -/
theorem S166b (H : S093Hyp RF cx ch cy cr cq ct) (r : ℕ) :
    ∃ q₀ : ℕ, 40000 ≤ q₀ ∧ ∀ q ≥ q₀, ∀ n : ℕ,
      2 * (q : ℝ) + 2 * logb 2 q ≤ n / 2 ^ q ∧ (n : ℝ) / 2 ^ q ≤ 2 * q + 2 * logb 2 q + √(q : ℝ) →
        s093c ≤ s071pi (1 / 2) (s081Plus RF r) n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((s166_blk_tendsto r ((r : ℝ) + 3)).eventually
    (ge_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)))
  refine ⟨max 40000 (max (r + 3) N), le_max_left _ _, fun q hq n hw => ?_⟩
  have hq4 : 40000 ≤ q := (le_max_left _ _).trans hq
  have hqr : r + 3 ≤ q := ((le_max_left _ _).trans (le_max_right _ _)).trans hq
  have hqN : N ≤ q := ((le_max_right _ _).trans (le_max_right _ _)).trans hq
  have h2 : 5 * (r + 1) ≤ 2 ^ q := by
    have h1 : r + 1 ≤ 2 ^ r := Nat.lt_two_pow_self
    have h3 : 2 ^ (r + 3) ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) hqr
    have h4 : 2 ^ (r + 3) = 8 * 2 ^ r := by rw [pow_add]; ring
    omega
  exact s166_at93 H r hq4 h2 hw (hN n (hqN.trans (s093_win_ge hq4 hw)))

/-- `Pr(𝒢_n ↠ ℱ^{+r}) ≥ c_*` for infinitely many `n`. -/
theorem S166b_frequently (H : S093Hyp RF cx ch cy cr cq ct) (r : ℕ) :
    ∃ᶠ n in atTop, s093c ≤ s071pi (1 / 2) (s081Plus RF r) n := by
  obtain ⟨q₀, hq₀, h⟩ := S166b H r
  rw [Filter.frequently_atTop]
  intro N
  have hq : 40000 ≤ max N q₀ := hq₀.trans (le_max_right _ _)
  refine ⟨⌈(2 * ((max N q₀ : ℕ) : ℝ) + 2 * logb 2 (max N q₀ : ℕ)) * 2 ^ (max N q₀)⌉₊, ?_,
    h _ (le_max_right _ _) _ (s093_win_nonempty hq)⟩
  exact (le_max_left N q₀).trans (s093_win_ge hq (s093_win_nonempty hq))

/-- `ℱ^{+r}` is not absent. -/
theorem S166b_not_absent (H : S093Hyp RF cx ch cy cr cq ct) (r : ℕ) :
    ¬ Absent (1 / 2) (s081Plus RF r) := by
  intro h
  have hev : ∀ᶠ n in atTop, s071pi (1 / 2) (s081Plus RF r) n < s093c :=
    h.eventually (gt_mem_nhds s093c_pos)
  obtain ⟨n, h1, h2⟩ := ((S166b_frequently H r).and_eventually hev).exists
  linarith

end Main

/-- An almost absent frame whose probability is at least `c > 0` infinitely often is
oscillating, with lower limit `0` (the argument of Corollary 94). -/
theorem s166_osc_of {X : Type*} {R : X → X → Prop} {p c : ℝ} (hc : 0 < c)
    (h92 : s071AlmostAbsent p R) (hf : ∃ᶠ n in atTop, c ≤ s071pi p R n) :
    s071Oscillating p R ∧ (∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, s071pi p R n < ε) := by
  obtain ⟨B, hB, hT⟩ := h92
  have hne : (atTop ⊓ 𝓟 B).NeBot := by
    have := s071_neBot_of_density hB
    rwa [compl_compl] at this
  have hfreq0 : ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, s071pi p R n < ε := by
    intro ε hε
    have hev : ∀ᶠ n in atTop ⊓ 𝓟 B, s071pi p R n < ε := hT.eventually (gt_mem_nhds hε)
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨n, hn1, hn2⟩ := (hev.and (inf_le_left (b := 𝓟 B) hU)).exists
    exact ⟨n, hn2, hn1⟩
  refine ⟨?_, hfreq0⟩
  rintro ⟨l, hl⟩
  have hl0 : l = 0 := tendsto_nhds_unique (hl.mono_left inf_le_left) hT
  subst hl0
  have hev := hl.eventually (gt_mem_nhds hc)
  obtain ⟨n, h1, h2⟩ := (hf.and_eventually hev).exists
  linarith

/-- **Corollary 166 for the frames of Corollary 94**: if `ℱ` satisfies (P1)–(P3) and is almost
absent, then `ℱ^{+r}` is almost absent and oscillating, `π_n(ℱ^{+r}) < ε` infinitely often for
every `ε > 0`, and `π_n(ℱ^{+r}) ≥ c_*` infinitely often. -/
theorem S166b_oscillating {X : Type*} {RF : X → X → Prop} {cx ch cy cr cq ct : X}
    (H : S093Hyp RF cx ch cy cr cq ct) (h92 : s071AlmostAbsent (1 / 2) RF) (r : ℕ) :
    s071AlmostAbsent (1 / 2) (s081Plus RF r) ∧ s071Oscillating (1 / 2) (s081Plus RF r) ∧
      (∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, s071pi (1 / 2) (s081Plus RF r) n < ε) ∧
      ∃ᶠ n in atTop, s093c ≤ s071pi (1 / 2) (s081Plus RF r) n := by
  have ha := s166_almostAbsent (by norm_num) (by norm_num) H.central r h92
  obtain ⟨h1, h2⟩ := s166_osc_of s093c_pos ha (S166b_frequently H r)
  exact ⟨ha, h1, h2, S166b_frequently H r⟩

end Modal.Random
