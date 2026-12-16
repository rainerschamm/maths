import Maths.Random.S214Cond2

/-!
# S214: `P(E_τ ∧ ¬H_τ) ≤ ε P(E_τ)`, collected

`pr_bad214`: for a pair `(D, r)` with `|D| = s`, natural parameters `L, M, ρ, N₀` and real
`dev, devR, t > 0`, if the conditional means `μ_k = N p_k/β` of the block sizes satisfy
`(s+L)/2 + dev ≤ μ_k ≤ M - dev`, the conditional mean `μ_R` of `|R_a|` satisfies
`ρ + devR ≤ μ_R`, `t` bounds the pattern probabilities from below for blocks of these sizes and
`2N₀ ≤ ρt`, `N₀ ≥ 1`, then

  `P(E_τ ∧ ¬H_τ) ≤ P(E_τ) (4M/dev² + 2μ_R/devR² + 16n2^{-(s+L)} + 16M2^{-⌊s/2⌋}
     + 2s2^{-⌊s/2⌋} + 40/(ρt) + 10n2^{-N₀})`.
-/

namespace Modal.S214

open Modal.Random Modal.S213 Finset
open Modal.S207 (St Rx Kfull Kin beta beta_pos s207_cheb)

variable {n : ℕ} {D : Finset (Fin n)} {r : Fin n}

/-- The probability of block `k` at a point. -/
noncomputable def pk (s : ℕ) (k : Bool × Bool) : ℝ :=
  if k.1 then (1 / 2) ^ (s + 2) * (1 - (1 / 2) ^ s) else (1 / 2) ^ (s + 2)

/-- The probability of `R_a` at a point. -/
noncomputable def pR (s : ℕ) : ℝ := (1 / 4) * (1 - (1 / 2) ^ s)

lemma pk_nonneg (s : ℕ) (k : Bool × Bool) : 0 ≤ pk s k := by
  unfold pk
  have : (1 / 2 : ℝ) ^ s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  split_ifs <;> [exact mul_nonneg (by positivity) (by linarith); positivity]

lemma pR_nonneg (s : ℕ) : 0 ≤ pR s := by
  unfold pR
  have : (1 / 2 : ℝ) ^ s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  exact mul_nonneg (by norm_num) (by linarith)

/-- The bound. -/
noncomputable def eps214 (n s L M ρ N0 : ℕ) (dev devR muR t : ℝ) : ℝ :=
  4 * (M / dev ^ 2) + 2 * (muR / devR ^ 2) + n * 16 * (1 / 2) ^ (s + L) +
    16 * M * (1 / 2) ^ (s / 2) + 2 * s * (1 / 2) ^ (s / 2) + 10 * (4 / (ρ * t)) +
    n * 10 * (1 / 2) ^ N0

open Classical in
theorem pr_bad214 (hr : r ∉ D) {s : ℕ} (hD : D.card = s) (L M ρ N0 : ℕ) {dev devR t : ℝ}
    (hdev : 0 < dev) (hdevR : 0 < devR) (ht : 0 < t) (hρ : 0 < ρ) (hN01 : 1 ≤ N0)
    (hμk : ∀ k, ((s + L : ℕ) : ℝ) / 2 + dev ≤ (Sg D r)ᶜ.card * (pk s k / beta s) ∧
      (Sg D r)ᶜ.card * (pk s k / beta s) + dev ≤ M)
    (hμR : (ρ : ℝ) + devR ≤ (Sg D r)ᶜ.card * (pR s / beta s))
    (htp : ∀ bl : Bool × Bool → Finset (Fin n), SizeOK s L M bl → ∀ mo, t ≤ tpat bl mo)
    (hN0 : 2 * (N0 : ℝ) ≤ ρ * t) :
    pr (1 / 2) (fun x => Ev D r x ∧ ¬ Hev D r x) ≤ pr (1 / 2) (Ev D r) *
      eps214 n s L M ρ N0 dev devR ((Sg D r)ᶜ.card * (pR s / beta s)) t := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set N : ℝ := ((Sg D r)ᶜ.card : ℝ)
  set PE := pr (1 / 2) (Ev D r)
  have hb := beta_pos s
  have hPE0 : 0 ≤ PE := pr_nonneg hp hp1 _
  -- the Chebyshev events
  let C1 := fun x : St n => ∃ k ∈ (univ : Finset (Bool × Bool)), Ev D r x ∧
    dev ≤ |(((Sg D r)ᶜ.filter fun v => Ablk D r k v x).card : ℝ) - N * (pk s k / beta s)|
  let C2 := fun x : St n => ∃ a ∈ (univ : Finset Bool), Ev D r x ∧
    devR ≤ |(((Sg D r)ᶜ.filter fun v => AR D r a v x).card : ℝ) - N * (pR s / beta s)|
  have hC1 : pr (1 / 2) C1 ≤ 4 * (PE * (M / dev ^ 2)) := by
    refine (pr_exists_le_c _ _ (a := PE * (M / dev ^ 2)) fun k _ => ?_).trans
      (le_of_eq (by simp))
    have h := cheb_E (D := D) (r := r) hr (Ablk D r k) (fun v _ => dep_Ablk k v)
      (Ablk_cnd k) (pk s k) (pk_nonneg s k) (fun v hv => by
        rw [pr_Ablk hr k (mem_compl.1 hv), hD, pk]) hdev
    rw [hD] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hPE0)
    gcongr
    linarith [(hμk k).2]
  have hC2 : pr (1 / 2) C2 ≤ 2 * (PE * (N * (pR s / beta s) / devR ^ 2)) := by
    refine (pr_exists_le_c _ _ (a := PE * (N * (pR s / beta s) / devR ^ 2)) fun a _ => ?_).trans
      (le_of_eq (by simp))
    have h := cheb_E (D := D) (r := r) hr (AR D r a) (fun v _ => dep_AR a v)
      (AR_cnd a) (pR s) (pR_nonneg s) (fun v hv => by
        rw [pr_AR hr a (mem_compl.1 hv), hD, pR]) hdevR
    rw [hD] at h
    exact h
  have hB2 := pr_B2 (D := D) (r := r) s L M
  have hB3 := pr_B3 (D := D) (r := r) s L M
  have hB4 := pr_B4 hr s L M hD
  have hB5 := pr_B5 (D := D) (r := r) s L M ρ N0 ht htp hN0 hρ
  have hB6 := pr_B6 (D := D) (r := r) N0
  -- the decomposition
  have hsplit : ∀ x, (Ev D r x ∧ ¬ Hev D r x) →
      (C1 x ∨ C2 x) ∨
      (((Ev D r x ∧ SizeOK s L M (blk D r x) ∧
        ∃ v ∈ (Sg D r)ᶜ, ∃ k ∈ (univ : Finset (Bool × Bool)),
          ∃ k' ∈ (univ : Finset (Bool × Bool)), k ≠ k' ∧ miss D r x v k ∧ miss D r x v k') ∨
       (Ev D r x ∧ SizeOK s L M (blk D r x) ∧
        ∃ v ∈ univ.biUnion (blk D r x), ∃ k ∈ (univ : Finset (Bool × Bool)), miss D r x v k)) ∨
      ((Ev D r x ∧ SizeOK s L M (blk D r x) ∧
        ∃ d ∈ D, ∃ a ∈ (univ : Finset Bool), ∀ w ∈ blk D r x (false, a), x (d, w) = false) ∨
       ((Ev D r x ∧ (SizeOK s L M (blk D r x) ∧ ∀ a, ρ ≤ (Rset D r x a).card) ∧
        ∃ a ∈ (univ : Finset Bool), ∃ mo ∈ (univ : Finset (Option (Bool × Bool))),
          (((Rset D r x a).filter fun v => pattern (blk D r x) v mo x).card : ℝ) < N0) ∨
        (Ev D r x ∧ (∀ a mo, N0 ≤ (Zc D r x a mo).card) ∧
          ∃ y ∈ univ.erase r, ∃ a ∈ (univ : Finset Bool),
            ∃ mo ∈ (univ : Finset (Option (Bool × Bool))),
              ∀ z ∈ Zc D r x a mo, x (y, z) = false)))) := by
    rintro x ⟨hE, hH⟩
    -- sizes of the blocks
    by_cases hS : SizeOK s L M (blk D r x)
    swap
    · left; left
      simp only [SizeOK, not_forall, not_and_or, not_le] at hS
      obtain ⟨k, hk⟩ := hS
      refine ⟨k, mem_univ _, hE, ?_⟩
      rw [← blk_eq]
      obtain ⟨h1, h2⟩ := hμk k
      rcases hk with hk | hk
      · have : (2 * (blk D r x k).card : ℝ) < ((s + L : ℕ) : ℝ) := by exact_mod_cast hk
        rw [abs_sub_comm, le_abs]; left; linarith
      · have : (M : ℝ) < (blk D r x k).card := by exact_mod_cast hk
        rw [le_abs]; left; linarith
    by_cases hR : ∀ a, ρ ≤ (Rset D r x a).card
    swap
    · left; right
      push Not at hR
      obtain ⟨a, ha⟩ := hR
      refine ⟨a, mem_univ _, hE, ?_⟩
      have : ((Rset D r x a).card : ℝ) < ρ := by exact_mod_cast ha
      have e : (Rset D r x a) = (Sg D r)ᶜ.filter fun v => AR D r a v x := rfl
      rw [← e, abs_sub_comm, le_abs]; left; linarith
    right
    by_cases h5 : ∃ a ∈ (univ : Finset Bool), ∃ mo ∈ (univ : Finset (Option (Bool × Bool))),
        (((Rset D r x a).filter fun v => pattern (blk D r x) v mo x).card : ℝ) < N0
    · exact Or.inr (Or.inr (Or.inl ⟨hE, ⟨hS, hR⟩, h5⟩))
    push Not at h5
    have hZ : ∀ a mo, N0 ≤ (Zc D r x a mo).card := by
      intro a mo
      rw [Zc_eq hE]
      exact_mod_cast h5 a (mem_univ _) mo (mem_univ _)
    simp only [Hev, not_and_or] at hH
    rcases hH with hH | hH | hH | hH
    · left; left
      push Not at hH
      obtain ⟨v, hv, -, k, k', h1, h2, hne⟩ := hH
      exact ⟨hE, hS, v, hv, k, mem_univ _, k', mem_univ _, hne, h1, h2⟩
    · left; right
      push Not at hH
      obtain ⟨v, ⟨k0, hk0⟩, k, hk⟩ := hH
      exact ⟨hE, hS, v, mem_biUnion.2 ⟨k0, mem_univ _, hk0⟩, k, mem_univ _, hk⟩
    · right; right; right
      push Not at hH
      obtain ⟨y, a, mo, hy⟩ := hH
      refine ⟨hE, hZ, y, mem_erase.2 ⟨fun hyr => ?_, mem_univ _⟩, a, mem_univ _, mo, mem_univ _,
        fun z hz => ?_⟩
      · subst hyr
        obtain ⟨z, hz⟩ := Finset.card_pos.1 (lt_of_lt_of_le hN01 (hZ a mo))
        have := hy z (Zc_sub_Zs x a mo hz)
        rw [Zc_r x hz] at this; exact this rfl
      · have := hy z (Zc_sub_Zs x a mo hz)
        simpa using this
    · right; left
      push Not at hH
      obtain ⟨d, hd, a, ha⟩ := hH
      exact ⟨hE, hS, d, hd, a, mem_univ _, fun w hw => by simpa using ha w hw⟩
  refine (pr_mono hp hp1 hsplit).trans ?_
  refine (pr_or_le hp hp1 _ _).trans ?_
  have h12 := (pr_or_le hp hp1 _ _).trans (add_le_add hC1 hC2)
  have h23 := (pr_or_le hp hp1 _ _).trans (add_le_add hB2 hB3)
  have h56 := (pr_or_le hp hp1 _ _).trans (add_le_add hB5 hB6)
  have h456 := (pr_or_le hp hp1 _ _).trans (add_le_add hB4 h56)
  have hrest := (pr_or_le hp hp1 _ _).trans (add_le_add h23 h456)
  unfold eps214
  nlinarith [h12, hrest]

end Modal.S214
