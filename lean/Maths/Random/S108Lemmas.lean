import Maths.Statements.S090

/-!
# S108: the notions of the refinements (capped by a large point, joint pairs, joint forcing)
-/

namespace Modal.Random

open Finset

section defs

variable {V : Type*} [Fintype V] [DecidableEq V] (RF : V → V → Prop) [DecidableRel RF]

/-- `ℓ` is *capped by a large point*: `ℓ ∈ S` and some `a ∉ S` has `a ↛ ℓ` (`LARGE_CAP`). -/
def s108CapLarge (S : Finset V) (l : V) : Prop := l ∈ S ∧ ∃ a, a ∉ S ∧ ¬ RF a l

/-- Some pattern of `Π*_S` omits both `t` and `u`. -/
def s108Missed (S : Finset V) (t u : V) : Prop := ∃ π ∈ s088PiStar RF S, t ∉ π ∧ u ∉ π

/-- A *joint pair* (`def:joint-pairs`, `PAIR`): `t ≠ u`, both capped by large points, and no
pattern of `Π*_S` omits both. -/
def s108JointPair (S : Finset V) (t u : V) : Prop :=
  t ≠ u ∧ s108CapLarge RF S t ∧ s108CapLarge RF S u ∧ ¬ s108Missed RF S t u

/-- `u` is *jointly forced* (`def:jointly-forced`, `JOINT`): `u ∈ S` and some `t ≠ u` capped
by a large point such that no pattern of `Π*_S` omits both. -/
def s108JointForced (S : Finset V) (u : V) : Prop :=
  u ∈ S ∧ ∃ t, t ≠ u ∧ s108CapLarge RF S t ∧ ¬ s108Missed RF S t u

end defs

section facts

variable {V : Type*} [Fintype V] [DecidableEq V] {RF : V → V → Prop} [DecidableRel RF]

/-- A point capped by a large point is not forced when `S` is not excluded (by (E3)). -/
lemma s108_capLarge_not_forced {S : Finset V} (hS : ¬ s088Excluded RF S) {l : V}
    (h : s108CapLarge RF S l) : l ∉ s088Forced RF S := by
  intro hl
  obtain ⟨hlS, hlf⟩ := Finset.mem_filter.1 hl
  obtain ⟨-, a, ha, hal⟩ := h
  exact hS (Or.inr (Or.inr ⟨l, hlS, hlf, a, ha, Or.inl hal⟩))

end facts

end Modal.Random

/-!
# S108: the probability of thin configurations and the sums of Theorems 108–110 and 144

The probability part of the thin configurations (`s108_prob_cap`, `s108_prob_joint`,
`s108_thin_total`) and the one-variable sums of the configurations that are not thin.
-/

namespace Modal.Random

open Finset Filter Topology
open scoped Nat

/-! ## Verified: the thin configurations (the probability part of Theorems 108 to 110) -/

section thin

variable {V : Type*} [Fintype V] [DecidableEq V] (RF : V → V → Prop) [DecidableRel RF]

omit [Fintype V] [DecidableEq V] [DecidableRel RF] in
/-- **Thin (a)** (proof of Theorem 108): if `ℓ` is capped by a large point and
`n q^{|P_ℓ|} ≤ τ'` with `e² τ' ≤ B' + 1`, the events (N1)–(N3) have probability at most
`e^{-(B'+1)}`: more than `B'` outside points miss `P_ℓ`. -/
lemma s108_prob_cap {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {n B' : ℕ} {S : Finset V} {l : V}
    (h : s108CapLarge RF S l) (P : V → Finset (Fin n)) {τ' : ℝ}
    (hτ : (n : ℝ) * (1 - p) ^ (P l).card ≤ τ') (hB : Real.exp 2 * τ' ≤ (B' + 1 : ℕ)) :
    prob p (s088Ev RF S P B') ≤ Real.exp (-((B' + 1 : ℕ) : ℝ)) := by
  obtain ⟨hlS, a, ha, hal⟩ := h
  refine (s088_ev_E3 RF hp0.le hp1.le hlS ha (Or.inl hal) P B').trans ?_
  rw [pow_mul']
  exact s088_choose_tail (by positivity) hτ hB (by omega)

/-- **Thin (b), (c)** (proofs of Theorems 108 and 109, condition (N5)): if no pattern of `Π*_S`
omits both `t ≠ u`, then (N1)–(N3) have probability at most
`(1 - p^{2M} q^{|P_t| + |P_u|})^{n - |U|}`. (The book has `p^M`; with the condition (N2) of
the Lean proof of Theorem 88 the pattern `S \ {t, u}` costs `p^{2M}`, matching the thresholds
there, whose constant `c₁` has `p^{-2M}`.) -/
lemma s108_prob_joint {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {n B' : ℕ} {S : Finset V} {t u : V}
    (htS : t ∈ S) (huS : u ∈ S) (htu : t ≠ u) (hJ : ¬ s108Missed RF S t u)
    (P : V → Finset (Fin n)) (hdisj : s088Disj S P) (hP1 : ∀ s ∈ S, 1 ≤ (P s).card) :
    prob p (s088Ev RF S P B') ≤
      (1 - p ^ (2 * Fintype.card V) * (1 - p) ^ ((P t).card + (P u).card)) ^
        (n - (S.biUnion P).card) := by
  set T := (S.erase t).erase u with hT
  have hTS : T ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have htT : t ∉ T := fun h => by simp [hT] at h
  have huT : u ∉ T := fun h => by simp [hT] at h
  have hTn : T ∉ s088PiStar RF S := fun h => hJ ⟨T, h, htT, huT⟩
  refine (s088_ev_pattern RF hp0.le hp1.le hTS hTn P hdisj B').trans ?_
  have hq0 : 0 ≤ 1 - p := by linarith
  have hfac : ∀ s ∈ S, p ≤ 1 - (1 - p) ^ (P s).card := fun s hs => by
    have : (1 - p) ^ (P s).card ≤ 1 - p := pow_le_of_le_one hq0 (by linarith)
      (by have := hP1 s hs; omega)
    linarith
  have hle1 : ∀ s ∈ S, 1 - (1 - p) ^ (P s).card ≤ 1 := fun s _ => by
    have := pow_nonneg hq0 (P s).card; linarith
  -- the product is at least `p^{2M} q^{k_t + k_u}`
  have hprod : p ^ (2 * Fintype.card V) * (1 - p) ^ ((P t).card + (P u).card) ≤
      (∏ s ∈ S, (if s ∈ T then 1 - (1 - p) ^ (P s).card else (1 - p) ^ (P s).card)) *
        ∏ s ∈ S, (1 - (1 - p) ^ (P s).card) := by
    have hS2 : S = insert t (insert u T) := by
      ext v; simp only [hT, Finset.mem_insert, Finset.mem_erase]
      constructor
      · intro hv; by_cases h1 : v = t
        · exact Or.inl h1
        · by_cases h2 : v = u
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr ⟨h2, h1, hv⟩)
      · rintro (rfl | rfl | ⟨-, -, hv⟩) <;> assumption
    have hA : ∏ s ∈ S, (if s ∈ T then 1 - (1 - p) ^ (P s).card else (1 - p) ^ (P s).card) =
        (1 - p) ^ (P t).card * ((1 - p) ^ (P u).card *
          ∏ s ∈ T, (1 - (1 - p) ^ (P s).card)) := by
      rw [hS2, Finset.prod_insert (by simp [htT, htu]), Finset.prod_insert huT]
      simp only [htT, huT, ↓reduceIte]
      congr 2
      exact Finset.prod_congr rfl fun s hs => by simp [hs]
    have hpT : p ^ T.card ≤ ∏ s ∈ T, (1 - (1 - p) ^ (P s).card) := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => hp0.le) fun s hs => hfac s (hTS hs)
    have hpS : p ^ S.card ≤ ∏ s ∈ S, (1 - (1 - p) ^ (P s).card) := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => hp0.le) fun s hs => hfac s hs
    have hcard : T.card + S.card ≤ 2 * Fintype.card V := by
      have h1 := Finset.card_le_univ T
      have h2 := Finset.card_le_univ S
      omega
    have hp2 : p ^ (2 * Fintype.card V) ≤ p ^ T.card * p ^ S.card := by
      rw [← pow_add]; exact pow_le_pow_of_le_one hp0.le hp1.le hcard
    rw [hA, pow_add]
    have hq1 : 0 ≤ (1 - p) ^ (P t).card := pow_nonneg hq0 _
    have hq2 : 0 ≤ (1 - p) ^ (P u).card := pow_nonneg hq0 _
    calc p ^ (2 * Fintype.card V) * ((1 - p) ^ (P t).card * (1 - p) ^ (P u).card)
        ≤ (p ^ T.card * p ^ S.card) * ((1 - p) ^ (P t).card * (1 - p) ^ (P u).card) :=
          mul_le_mul_of_nonneg_right hp2 (mul_nonneg hq1 hq2)
      _ ≤ ((∏ s ∈ T, (1 - (1 - p) ^ (P s).card)) * ∏ s ∈ S, (1 - (1 - p) ^ (P s).card)) *
            ((1 - p) ^ (P t).card * (1 - p) ^ (P u).card) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hpT hpS (by positivity)
            (Finset.prod_nonneg fun s hs => by have := hfac s (hTS hs); linarith))
            (mul_nonneg hq1 hq2)
      _ = _ := by ring
  have h0 : 0 ≤ 1 - (∏ s ∈ S, (if s ∈ T then 1 - (1 - p) ^ (P s).card else (1 - p) ^ (P s).card)) *
        ∏ s ∈ S, (1 - (1 - p) ^ (P s).card) := by
    have hA1 : ∏ s ∈ S, (if s ∈ T then 1 - (1 - p) ^ (P s).card else (1 - p) ^ (P s).card) ≤ 1 :=
      Finset.prod_le_one₀ (fun s hs => by
        split_ifs
        · have := hfac s hs; linarith
        · positivity) (fun s hs => by
        split_ifs
        · exact hle1 s hs
        · exact pow_le_one₀ hq0 (by linarith))
    have hB1 : ∏ s ∈ S, (1 - (1 - p) ^ (P s).card) ≤ 1 :=
      Finset.prod_le_one₀ (fun s hs => by have := hfac s hs; linarith) hle1
    have hA0 : 0 ≤ ∏ s ∈ S, (if s ∈ T then 1 - (1 - p) ^ (P s).card else (1 - p) ^ (P s).card) :=
      Finset.prod_nonneg fun s hs => by
        split_ifs
        · have := hfac s hs; linarith
        · positivity
    nlinarith
  exact pow_le_pow_left₀ h0 (by linarith) _

/-- **The thin configurations, in all** (proofs of Theorems 108, 109, 110). Let `Cap` be small
points capped by large points and `JP` pairs `t ≠ u` of small points that no pattern of
`Π*_S` omits together. A configuration is *thin* if `n q^{|P_ℓ|} < θ` for some `ℓ ∈ Cap`
(thin (a)) or `n q^{|P_t|} q^{|P_u|} ≥ Dj` for some `(t, u) ∈ JP` (thin (b), (c)). If
`e² θ ≤ B' + 1`, `2 M b ω L ≤ B'` and `2 M b ω L ≤ p^{2M} Dj / 2`, the thin configurations
contribute at most `1/n`. -/
theorem s108_thin_total {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {n b B' : ℕ} {L θ Dj : ℝ}
    (hn : (n : ℝ) = Real.exp (s088ω p * L)) (hbM : 2 ≤ Fintype.card V * b)
    (hωL : 2 * Real.log 2 ≤ s088ω p * L) (hMb : (Fintype.card V : ℝ) * b ≤ n / 2)
    {S : Finset V} (Cap : Finset V) (hCap : ∀ l ∈ Cap, s108CapLarge RF S l)
    (JP : Finset (V × V)) (hJP : ∀ tu ∈ JP, tu.1 ∈ S ∧ tu.2 ∈ S ∧ tu.1 ≠ tu.2 ∧
      ¬ s108Missed RF S tu.1 tu.2)
    (hθ : Real.exp 2 * θ ≤ (B' + 1 : ℕ))
    (hB : 2 * Fintype.card V * b * s088ω p * L ≤ B')
    (hD : 2 * Fintype.card V * b * s088ω p * L ≤ p ^ (2 * Fintype.card V) * Dj / 2) :
    prob p (fun E : Config n => ∃ P ∈ s088Configs n b S,
      ((∃ l ∈ Cap, (n : ℝ) * (1 - p) ^ (P l).card < θ) ∨
        (∃ tu ∈ JP, Dj ≤ (n : ℝ) * (1 - p) ^ (P tu.1).card * (1 - p) ^ (P tu.2).card)) ∧
      s088Ev RF S P B' E) ≤ 1 / n := by
  classical
  set M := Fintype.card V
  set ω := s088ω p
  have hω : 0 < ω := s088ω_pos hp0 hp1
  have hnpos : (0 : ℝ) < n := by rw [hn]; exact Real.exp_pos _
  set X := Real.exp (-(2 * M * b * ω * L)) with hX
  -- one thin configuration
  have hone : ∀ P ∈ s088Configs n b S,
      ((∃ l ∈ Cap, (n : ℝ) * (1 - p) ^ (P l).card < θ) ∨
        (∃ tu ∈ JP, Dj ≤ (n : ℝ) * (1 - p) ^ (P tu.1).card * (1 - p) ^ (P tu.2).card)) →
      prob p (s088Ev RF S P B') ≤ X := by
    intro P hP hthin
    have hPc := hP
    obtain ⟨hPbox, hdisj⟩ := Finset.mem_filter.1 hP
    have hP1 : ∀ s ∈ S, 1 ≤ (P s).card := fun s hs => by
      have := Fintype.mem_piFinset.1 hPbox s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hs, ↓reduceIte,
        Finset.mem_Icc] at this
      exact this.1
    rcases hthin with ⟨l, hl, hlθ⟩ | ⟨tu, htu, hDj⟩
    · refine (s108_prob_cap RF hp0 hp1 (hCap l hl) P hlθ.le hθ).trans (Real.exp_le_exp.2 ?_)
      push_cast; linarith
    · obtain ⟨ht, hu, hne, hJ⟩ := hJP tu htu
      refine (s108_prob_joint RF hp0 hp1 ht hu hne hJ P hdisj hP1).trans ?_
      set x := p ^ (2 * M) * (1 - p) ^ ((P tu.1).card + (P tu.2).card) with hx
      have hx0 : 0 ≤ x := by positivity
      have hx1 : x ≤ 1 := by
        rw [hx]
        have h1 : p ^ (2 * M) ≤ 1 := pow_le_one₀ hp0.le hp1.le
        have h2 : (1 - p) ^ ((P tu.1).card + (P tu.2).card) ≤ 1 :=
          pow_le_one₀ (by linarith) (by linarith)
        have h3 : 0 ≤ (1 - p) ^ ((P tu.1).card + (P tu.2).card) := pow_nonneg (by linarith) _
        nlinarith
      have hU := s088_card_U hPc
      set N := n - (S.biUnion P).card with hN
      have hNn : (n : ℝ) / 2 ≤ N := by
        have hle : (S.biUnion P).card ≤ n := by
          have : (((S.biUnion P).card : ℕ) : ℝ) ≤ n := by
            have : ((S.biUnion P).card : ℝ) ≤ M * b := by exact_mod_cast hU
            linarith
          exact_mod_cast this
        rw [hN, Nat.cast_sub hle]
        have : ((S.biUnion P).card : ℝ) ≤ M * b := by exact_mod_cast hU
        linarith
      calc (1 - x) ^ N ≤ Real.exp (-(x * N)) := s090_pow_le_exp hx1 N
        _ ≤ X := Real.exp_le_exp.2 (by
            have hxn : p ^ (2 * M) * Dj ≤ x * n := by
              rw [hx, pow_add]
              have := mul_le_mul_of_nonneg_left hDj (pow_nonneg hp0.le (2 * M))
              nlinarith
            have h1 : x * (n / 2) ≤ x * N := mul_le_mul_of_nonneg_left hNn hx0
            nlinarith)
  calc prob p (fun E : Config n => ∃ P ∈ s088Configs n b S, _ ∧ s088Ev RF S P B' E)
      ≤ prob p (fun E : Config n => ∃ P ∈ (s088Configs n b S).filter (fun P =>
          (∃ l ∈ Cap, (n : ℝ) * (1 - p) ^ (P l).card < θ) ∨
          (∃ tu ∈ JP, Dj ≤ (n : ℝ) * (1 - p) ^ (P tu.1).card * (1 - p) ^ (P tu.2).card)),
          s088Ev RF S P B' E) :=
        prob_mono hp0.le hp1.le fun E ⟨P, hP, hth, hE⟩ =>
          ⟨P, Finset.mem_filter.2 ⟨hP, hth⟩, hE⟩
    _ ≤ ∑ P ∈ (s088Configs n b S).filter (fun P =>
          (∃ l ∈ Cap, (n : ℝ) * (1 - p) ^ (P l).card < θ) ∨
          (∃ tu ∈ JP, Dj ≤ (n : ℝ) * (1 - p) ^ (P tu.1).card * (1 - p) ^ (P tu.2).card)),
          prob p (s088Ev RF S P B') := prob_exists_le hp0.le hp1.le _ _
    _ ≤ ∑ _P ∈ s088Configs n b S, X := by
        refine (Finset.sum_le_sum fun P hP => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => (Real.exp_pos _).le)
        obtain ⟨hP, hth⟩ := Finset.mem_filter.1 hP
        exact hone P hP hth
    _ = (s088Configs n b S).card * X := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((n : ℝ) + 1) ^ b) ^ M * X :=
        mul_le_mul_of_nonneg_right (s088_configs_card n b S) (Real.exp_pos _).le
    _ ≤ 1 / n := s088_count_tiny hn hbM hωL

/-- **The gap of Theorem 108** in the form needed by `s108_thin_total`: if `k_u ≤ J` and
thin (a) fails for the partner `t` (`B'/e² ≤ n q^{k_t}`), then `n q^{k_t} q^{k_u} ≥ q^J B'/e²`;
and `2 M b ω L ≤ p^{2M} (q^J B'/e²)/2` as soon as `B' ≥ c₁ q^{-J} L b` with Theorem 88's
`c₁ = 4 e² M ω p^{-2M}` (the book's `c₁' = c₁ q^{-J}`, `eq:jf-gap`). -/
lemma s108_gap {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {M b J : ℕ} {L B' : ℝ}
    (hB : s088c1 p M * (1 - p) ^ (-(J : ℤ)) * L * b ≤ B') :
    2 * M * b * s088ω p * L ≤ p ^ (2 * M) * ((1 - p) ^ J * B' / Real.exp 2) / 2 := by
  have hq0 : 0 < 1 - p := by linarith
  have hqJ : 0 < (1 - p) ^ J := pow_pos hq0 J
  have hpM : 0 < p ^ (2 * M) := pow_pos hp0 _
  have he : 0 < Real.exp 2 := Real.exp_pos _
  rw [zpow_neg, zpow_natCast, s088c1] at hB
  have : 4 * Real.exp 2 * M * s088ω p / p ^ (2 * M) * ((1 - p) ^ J)⁻¹ * L * b =
      (2 * M * b * s088ω p * L) * (2 * Real.exp 2) / (p ^ (2 * M) * (1 - p) ^ J) := by
    field_simp; ring
  rw [this, div_le_iff₀ (by positivity)] at hB
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), mul_div_assoc', le_div_iff₀ he]
  nlinarith

/-- `n q^{k_t} q^{k_u} ≥ q^J B'/e²` when `n q^{k_t} ≥ B'/e²` and `k_u ≤ J`. -/
lemma s108_gap_D {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {n kt ku J : ℕ} {B' : ℝ}
    (ha : B' / Real.exp 2 ≤ n * q ^ kt) (hku : ku ≤ J) (hB : 0 ≤ B') :
    q ^ J * B' / Real.exp 2 ≤ n * q ^ kt * q ^ ku := by
  have h1 : q ^ J ≤ q ^ ku := pow_le_pow_of_le_one hq0 hq1 hku
  have h2 : 0 ≤ B' / Real.exp 2 := div_nonneg hB (Real.exp_pos _).le
  calc q ^ J * B' / Real.exp 2 = q ^ J * (B' / Real.exp 2) := by ring
    _ ≤ q ^ ku * (n * q ^ kt) := mul_le_mul h1 ha h2 (pow_nonneg hq0 _)
    _ = _ := by ring

end thin

/-! ## Verified: the sums of the configurations that are not thin -/

section sums

/-- **Theorem 108, change (2)** (and Theorem 110 for a jointly forced paid point with `c`
couplings): over sizes `x ≥ J + 1`, with `n q^{K₁} ≤ τ`, `e ≥ c + 2` and `2 τ^e ≤ n`,
`∑ C(n,x) q^{e K₁ x} (1 - q^x)^{i K₁} n^{c x} ≤ 2 (τ^e/n)^{J+1}`: the paid point gains `J + 1`. -/
lemma s108_paid_tail {q τ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hτ0 : 0 ≤ τ) {n K1 e i c J : ℕ}
    (hn : 1 ≤ n) (hτ : (n : ℝ) * q ^ K1 ≤ τ) (he : c + 2 ≤ e) (hτn : 2 * τ ^ e ≤ n)
    (B : Finset ℕ) (hB : ∀ x ∈ B, J + 1 ≤ x) :
    ∑ x ∈ B, (n.choose x : ℝ) * q ^ (e * K1 * x) * (1 - q ^ x) ^ (i * K1) * ((n : ℝ) ^ x) ^ c ≤
      2 * (τ ^ e / n) ^ (J + 1) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set r := τ ^ e / n with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 / 2 := by rw [hr, div_le_iff₀ hn0]; linarith
  have hqK : q ^ K1 ≤ τ / n := by rw [le_div_iff₀ hn0]; linarith
  have hterm : ∀ x ∈ B, (n.choose x : ℝ) * q ^ (e * K1 * x) * (1 - q ^ x) ^ (i * K1) *
      ((n : ℝ) ^ x) ^ c ≤ r ^ J * r ^ (x - J) := by
    intro x hx
    have hxJ := hB x hx
    rw [← pow_add, show J + (x - J) = x by omega]
    have h1 : (n.choose x : ℝ) ≤ (n : ℝ) ^ x := by exact_mod_cast Nat.choose_le_pow n x
    have h2 : q ^ (e * K1 * x) ≤ (τ / n) ^ (e * x) := by
      rw [show e * K1 * x = K1 * (e * x) by ring, pow_mul]
      exact pow_le_pow_left₀ (pow_nonneg hq0 _) hqK _
    have h3 : (1 - q ^ x) ^ (i * K1) ≤ 1 :=
      pow_le_one₀ (by have := pow_le_one₀ (n := x) hq0 hq1; linarith)
        (by have := pow_nonneg hq0 x; linarith)
    have h30 : 0 ≤ (1 - q ^ x) ^ (i * K1) :=
      pow_nonneg (by have := pow_le_one₀ (n := x) hq0 hq1; linarith) _
    -- `n^x (τ/n)^{e x} n^{c x} = (τ^e/n)^x n^{(c + 2 - e) x} ≤ (τ^e/n)^x`
    have h4 : (n : ℝ) ^ x * (τ / n) ^ (e * x) * ((n : ℝ) ^ x) ^ c ≤ r ^ x := by
      obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le he
      have : (n : ℝ) ^ x * (τ / n) ^ ((c + 2 + f) * x) * ((n : ℝ) ^ x) ^ c =
          r ^ x * (1 / (n : ℝ) ^ f) ^ x := by
        rw [hr, div_pow, div_pow, div_pow, ← pow_mul, ← pow_mul, one_pow]
        have hx' : (n : ℝ) ^ ((c + 2 + f) * x) = (n : ℝ) ^ x * ((n : ℝ) ^ x) ^ c *
            ((n : ℝ) ^ x * (n : ℝ) ^ (f * x)) := by
          rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]; congr 1; ring
        rw [hx']
        field_simp
        simp only [← pow_mul]
      rw [this]
      have : (1 / (n : ℝ) ^ f) ^ x ≤ 1 :=
        pow_le_one₀ (by positivity) (by rw [div_le_one (by positivity)]; exact one_le_pow₀ hn1)
      nlinarith [pow_nonneg hr0 x]
    calc (n.choose x : ℝ) * q ^ (e * K1 * x) * (1 - q ^ x) ^ (i * K1) * ((n : ℝ) ^ x) ^ c
        ≤ (n : ℝ) ^ x * (τ / n) ^ (e * x) * 1 * ((n : ℝ) ^ x) ^ c := by
          gcongr
      _ ≤ r ^ x := by rw [mul_one]; exact h4
  calc _ ≤ ∑ x ∈ B, r ^ J * r ^ (x - J) := Finset.sum_le_sum hterm
    _ = r ^ J * ∑ x ∈ B, r ^ (x - J) := by rw [Finset.mul_sum]
    _ ≤ r ^ J * (2 * r) := mul_le_mul_of_nonneg_left
        (s090_geom_shift B J (fun x hx => by have := hB x hx; omega) hr0 hr1) (by positivity)
    _ = 2 * r ^ (J + 1) := by ring

/-- **Theorem 109, (G1)**: if both sizes of a joint pair are at least `m₀ ≥ 0` and their sum is
at least `s₀ ≥ 2 m₀`, then `k_t k_u ≥ m₀ s₀ / 2`. -/
lemma s109_G1 {kt ku m0 s0 : ℝ} (hm0 : 0 ≤ m0) (ht : m0 ≤ kt) (hu : m0 ≤ ku)
    (hs : s0 ≤ kt + ku) (hs0 : 2 * m0 ≤ s0) : m0 * s0 / 2 ≤ kt * ku := by
  have := hs0
  nlinarith [mul_nonneg (sub_nonneg.2 ht) (sub_nonneg.2 hu)]

/-- **Theorem 109, sizes of a joint pair** (`eq:jp-sum`, `eq:jp-min`): with
`log_{1/q}` written as a real function `lg`, if `q^{k_t + k_u} < D/n` (that is
`k_t + k_u > L - lg D`) and thin (a) fails for `u` (`k_u ≤ L - lg (B'/e²)`), then
`k_t > lg (B'/e²) - lg D`. Pure arithmetic. -/
lemma s109_min {kt ku L lD lB : ℝ} (hsum : L - lD < kt + ku) (hu : ku ≤ L - lB) :
    lB - lD < kt := by linarith

/-- **Theorem 109, (G1)** in powers of `n`: `q^{k_t k_u} ≤ n^{-m₀/3}` when `k_t k_u ≥ m₀ L/3`,
`n = e^{ωL}`, `q = e^{-ω}`. -/
lemma s109_G1_pow {ω L m0 kt ku : ℝ} (hω : 0 < ω)
    (h : m0 * L / 3 ≤ kt * ku) :
    Real.exp (-ω * (kt * ku)) ≤ Real.exp (ω * L) ^ (-(m0 / 3)) := by
  rw [← Real.exp_mul]
  refine Real.exp_le_exp.2 ?_
  nlinarith

/-- **Theorem 109, (G2)**: `k_t² + k_u² ≥ (k_t + k_u)²/2`. -/
lemma s109_G2 (kt ku : ℝ) : (kt + ku) ^ 2 / 2 ≤ kt ^ 2 + ku ^ 2 := by
  nlinarith [sq_nonneg (kt - ku)]

/-- **Theorem 109, change (1)**, one term: for `u ≥ 0`, sizes `k` and `a_i` (`i` in a finset
`I` of `m` leaves),
`e^{-u} u^{k + ∑ a_i} / (k! ∏ a_i!) ≤ (m+1)^{k + ∑ a_i}` (the multinomial bound). -/
lemma s109_multinomial {ι : Type*} (I : Finset ι) (a : ι → ℕ) (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) * u ^ (k + ∑ i ∈ I, a i) / ((k ! : ℝ) * ∏ i ∈ I, ((a i) ! : ℝ)) ≤
      ((I.card : ℝ) + 1) ^ (k + ∑ i ∈ I, a i) := by
  set m1 : ℝ := (I.card : ℝ) + 1 with hm1
  have hm1p : 0 < m1 := by positivity
  set v := u / m1 with hv
  have hv0 : 0 ≤ v := by positivity
  have huv : u = m1 * v := by rw [hv]; field_simp
  have hf : ∀ j : ℕ, v ^ j / (j ! : ℝ) ≤ Real.exp v := fun j =>
    Real.pow_div_factorial_le_exp v hv0 j
  have hpos : 0 < (k ! : ℝ) * ∏ i ∈ I, ((a i) ! : ℝ) :=
    mul_pos (by exact_mod_cast Nat.factorial_pos k)
      (Finset.prod_pos fun i _ => by exact_mod_cast Nat.factorial_pos (a i))
  -- `u^{k + ∑a}/(k! ∏ a!) = m1^{k+∑a} (v^k/k!) ∏ (v^{a_i}/a_i!)`
  have hsplit : u ^ (k + ∑ i ∈ I, a i) / ((k ! : ℝ) * ∏ i ∈ I, ((a i) ! : ℝ)) =
      m1 ^ (k + ∑ i ∈ I, a i) * ((v ^ k / (k ! : ℝ)) * ∏ i ∈ I, (v ^ (a i) / ((a i) ! : ℝ))) := by
    rw [huv, mul_pow, pow_add v k, ← Finset.prod_pow_eq_pow_sum, Finset.prod_div_distrib]
    field_simp
  have hprod : (v ^ k / (k ! : ℝ)) * ∏ i ∈ I, (v ^ (a i) / ((a i) ! : ℝ)) ≤
      Real.exp v * Real.exp v ^ I.card := by
    rw [← Finset.prod_const]
    exact mul_le_mul (hf k) (Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => hf _)
      (Finset.prod_nonneg fun i _ => by positivity) (by positivity)
  have hexp : Real.exp (-u) * (Real.exp v * Real.exp v ^ I.card) = 1 := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_zero]
    congr 1; rw [huv, hm1]; ring
  calc Real.exp (-u) * u ^ (k + ∑ i ∈ I, a i) / ((k ! : ℝ) * ∏ i ∈ I, ((a i) ! : ℝ))
      = Real.exp (-u) * (u ^ (k + ∑ i ∈ I, a i) / ((k ! : ℝ) * ∏ i ∈ I, ((a i) ! : ℝ))) := by
        ring
    _ = m1 ^ (k + ∑ i ∈ I, a i) * (Real.exp (-u) *
          ((v ^ k / (k ! : ℝ)) * ∏ i ∈ I, (v ^ (a i) / ((a i) ! : ℝ)))) := by
        rw [hsplit]; ring
    _ ≤ m1 ^ (k + ∑ i ∈ I, a i) * (Real.exp (-u) * (Real.exp v * Real.exp v ^ I.card)) := by
        gcongr
    _ = m1 ^ (k + ∑ i ∈ I, a i) := by rw [hexp, mul_one]

/-- **Theorem 109, change (1)**, small `u`: for `0 ≤ u ≤ 1` the term is at most `1/k!`. -/
lemma s109_small {ι : Type*} (I : Finset ι) (a : ι → ℕ) (k : ℕ) {u : ℝ} (hu : 0 ≤ u)
    (hu1 : u ≤ 1) :
    Real.exp (-u) * u ^ (k + ∑ i ∈ I, a i) / ((k ! : ℝ) * ∏ i ∈ I, ((a i) ! : ℝ)) ≤
      1 / (k ! : ℝ) := by
  have hk : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  have hP : (1 : ℝ) ≤ ∏ i ∈ I, ((a i) ! : ℝ) :=
    Finset.one_le_prod₀ fun i _ => by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
  have h1 : Real.exp (-u) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
  have h2 : u ^ (k + ∑ i ∈ I, a i) ≤ 1 := pow_le_one₀ hu hu1
  rw [div_le_div_iff₀ (by positivity) hk, one_mul]
  calc Real.exp (-u) * u ^ (k + ∑ i ∈ I, a i) * (k ! : ℝ) ≤ 1 * 1 * (k ! : ℝ) := by
        gcongr
    _ ≤ (k ! : ℝ) * ∏ i ∈ I, ((a i) ! : ℝ) := by nlinarith

/-- **Theorem 110, change (1)**, one term: `e^{-ρ y} y^k / k! ≤ ρ^{-k}` for `ρ > 0`, `y ≥ 0`. -/
lemma s110_pinned_term {ρ y : ℝ} (hρ : 0 < ρ) (hy : 0 ≤ y) (k : ℕ) :
    Real.exp (-(ρ * y)) * y ^ k / (k ! : ℝ) ≤ (1 / ρ) ^ k := by
  have hk : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  have h := Real.pow_div_factorial_le_exp (ρ * y) (by positivity) k
  rw [mul_pow, div_le_iff₀ hk] at h
  rw [div_le_iff₀ hk, one_div, inv_pow]
  have hρk : 0 < ρ ^ k := pow_pos hρ k
  rw [← mul_le_mul_iff_of_pos_left hρk]
  have he : Real.exp (-(ρ * y)) * Real.exp (ρ * y) = 1 := by
    rw [← Real.exp_add]; simp
  calc ρ ^ k * (Real.exp (-(ρ * y)) * y ^ k) = Real.exp (-(ρ * y)) * (ρ ^ k * y ^ k) := by ring
    _ ≤ Real.exp (-(ρ * y)) * (Real.exp (ρ * y) * k !) :=
        mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = ρ ^ k * ((ρ ^ k)⁻¹ * k !) := by
        rw [← mul_assoc, he, one_mul, ← mul_assoc, mul_inv_cancel₀ hρk.ne', one_mul]

/-- **Theorem 110, change (1)**, the pinned leaf: `∑_{k ∈ B} C(n,k) a^k ≤ e^{n a}` for `a ≥ 0`
(with `a = x_t (1 - x_u)` this is `e^{(1 - x_u) y}`). -/
lemma s110_leaf_sum {a : ℝ} (ha : 0 ≤ a) (n : ℕ) (B : Finset ℕ) :
    ∑ k ∈ B, (n.choose k : ℝ) * a ^ k ≤ Real.exp (n * a) := by
  classical
  have h1 : ∑ k ∈ B, (n.choose k : ℝ) * a ^ k ≤ ∑ k ∈ B ∪ range (n + 1), (n.choose k : ℝ) * a ^ k :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ => by positivity
  have h2 : ∑ k ∈ B ∪ range (n + 1), (n.choose k : ℝ) * a ^ k =
      ∑ k ∈ range (n + 1), (n.choose k : ℝ) * a ^ k := by
    refine (Finset.sum_subset Finset.subset_union_right fun k hk hk' => ?_).symm
    have : n < k := by simpa using hk'
    simp [Nat.choose_eq_zero_of_lt this]
  have h3 : ∑ k ∈ range (n + 1), (n.choose k : ℝ) * a ^ k = (1 + a) ^ n := by
    rw [add_comm 1 a, add_pow]; exact Finset.sum_congr rfl fun k _ => by ring
  have h4 : (1 + a) ^ n ≤ Real.exp (n * a) := by
    have : 1 + a ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
    rw [Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by linarith) this n
  linarith

/-- **Theorem 110, change (1)**, the cycle `{t}` of a coupled core point: with `y_k = n q^k`
and `ρ = x_u ∈ (0, 1]`, if `y_k ≥ 1` forces `k ≤ L`, then
`∑_{k ∈ B} e^{-ρ y_k} y_k^k / k! ≤ (L + 1) ρ^{-L} + e`: at most `L n^{k_u} + e`. -/
lemma s110_cycle_sum {q ρ L : ℝ} (hq0 : 0 ≤ q) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hL : 0 ≤ L) {n : ℕ}
    (hk : ∀ k : ℕ, 1 ≤ (n : ℝ) * q ^ k → (k : ℝ) ≤ L) (B : Finset ℕ) :
    ∑ k ∈ B, Real.exp (-(ρ * (n * q ^ k))) * (n * q ^ k) ^ k / (k ! : ℝ) ≤
      (L + 1) * (1 / ρ) ^ L + Real.exp 1 := by
  classical
  set y : ℕ → ℝ := fun k => (n : ℝ) * q ^ k with hy
  set f : ℕ → ℝ := fun k => Real.exp (-(ρ * y k)) * y k ^ k / (k ! : ℝ) with hf
  have hy0 : ∀ k, 0 ≤ y k := fun k => by positivity
  have hf0 : ∀ k, 0 ≤ f k := fun k => by positivity
  set B1 := B.filter fun k => 1 ≤ y k
  set B2 := B.filter fun k => ¬ 1 ≤ y k
  have hsplit : ∑ k ∈ B, f k = ∑ k ∈ B1, f k + ∑ k ∈ B2, f k :=
    (Finset.sum_filter_add_sum_filter_not B _ f).symm
  have hρL : ∀ k : ℕ, (k : ℝ) ≤ L → (1 / ρ) ^ k ≤ (1 / ρ) ^ L := fun k hkL => by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by rw [le_div_iff₀ hρ0]; linarith) hkL
  have h1 : ∑ k ∈ B1, f k ≤ (L + 1) * (1 / ρ) ^ L := by
    have hB1 : B1 ⊆ range (⌊L⌋₊ + 1) := fun k hk' => by
      have hkL := hk k (Finset.mem_filter.1 hk').2
      exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor hkL))
    have hterm : ∀ k ∈ B1, f k ≤ (1 / ρ) ^ L := fun k hk' => by
      have hkL := hk k (Finset.mem_filter.1 hk').2
      exact (s110_pinned_term hρ0 (hy0 k) k).trans (hρL k hkL)
    calc ∑ k ∈ B1, f k ≤ ∑ _k ∈ B1, (1 / ρ) ^ L := Finset.sum_le_sum hterm
      _ = B1.card * (1 / ρ) ^ L := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (L + 1) * (1 / ρ) ^ L := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h := Finset.card_le_card hB1
          rw [Finset.card_range] at h
          have : (B1.card : ℝ) ≤ ⌊L⌋₊ + 1 := by exact_mod_cast h
          linarith [Nat.floor_le hL]
  have h2 : ∑ k ∈ B2, f k ≤ Real.exp 1 := by
    obtain ⟨N, hN⟩ : ∃ N, B2 ⊆ range N := ⟨B2.sup id + 1, fun k hk =>
      Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))⟩
    have hterm : ∀ k ∈ B2, f k ≤ (1 : ℝ) ^ k / (k ! : ℝ) := fun k hk' => by
      have hy1 : y k < 1 := not_le.1 (Finset.mem_filter.1 hk').2
      have hk0 : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
      have he : Real.exp (-(ρ * y k)) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith [hy0 k]
      have hyk : y k ^ k ≤ 1 := pow_le_one₀ (hy0 k) hy1.le
      simp only [hf, one_pow]
      rw [div_le_div_iff_of_pos_right hk0]
      calc Real.exp (-(ρ * y k)) * y k ^ k ≤ 1 * 1 :=
            mul_le_mul he hyk (pow_nonneg (hy0 k) _) zero_le_one
        _ = 1 := by ring
    calc ∑ k ∈ B2, f k ≤ ∑ k ∈ B2, (1 : ℝ) ^ k / (k ! : ℝ) := Finset.sum_le_sum hterm
      _ ≤ ∑ k ∈ range N, (1 : ℝ) ^ k / (k ! : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hN fun _ _ _ => by positivity
      _ ≤ Real.exp 1 := Real.sum_le_exp_of_nonneg zero_le_one N
  show ∑ k ∈ B, f k ≤ _
  rw [hsplit]; linarith

/-- **Theorem 110, change (1)**, the cycle `{t}`: with the pair `(t, t)`, `C(n,k) q^{k²} ≤
y^k/k!` (`y = n q^k`), and the forcing `e^{-y}` of `t` times the pinned leaf `e^{(1-ρ) y}`
leaves `e^{-ρ y}`. -/
lemma s110_cycle_term {q ρ : ℝ} (hq0 : 0 ≤ q) {n k : ℕ} :
    (n.choose k : ℝ) * q ^ (k * k) * Real.exp (-(n * q ^ k)) * Real.exp ((1 - ρ) * (n * q ^ k)) ≤
      Real.exp (-(ρ * (n * q ^ k))) * (n * q ^ k) ^ k / (k ! : ℝ) := by
  have hk0 : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  have h1 : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / k ! := Nat.choose_le_pow_div k n
  have he : Real.exp (-(n * q ^ k)) * Real.exp ((1 - ρ) * (n * q ^ k)) =
      Real.exp (-(ρ * (n * q ^ k))) := by rw [← Real.exp_add]; congr 1; ring
  calc (n.choose k : ℝ) * q ^ (k * k) * Real.exp (-(n * q ^ k)) *
        Real.exp ((1 - ρ) * (n * q ^ k))
      = (n.choose k : ℝ) * q ^ (k * k) * Real.exp (-(ρ * (n * q ^ k))) := by
        rw [mul_assoc _ (Real.exp _), he]
    _ ≤ (n : ℝ) ^ k / k ! * q ^ (k * k) * Real.exp (-(ρ * (n * q ^ k))) := by gcongr
    _ = _ := by rw [pow_mul, mul_pow]; ring

/-- **Theorem 110, change (2)**, a free partner `u` of `t`: with `n = e^{ωL}`, `q = e^{-ω}`,
`k_t + k_u ≥ L - c` and `k_t ≥ 2c` (`eq:jp-sum`, `eq:jp-min`),
`C(n,k_u) q^{2 k_t k_u + k_u²} ≤ e^{-ω k_t k_u / 2} / k_u!`. -/
lemma s110_free_term {ω L c : ℝ} (hω : 0 < ω) {n kt ku : ℕ}
    (hn : (n : ℝ) = Real.exp (ω * L)) (hsum : L - c ≤ kt + ku) (hkt : 2 * c ≤ kt) :
    (n.choose ku : ℝ) * Real.exp (-ω) ^ (2 * kt * ku + ku * ku) ≤
      Real.exp (-(ω * kt * ku / 2)) / (ku ! : ℝ) := by
  have hk0 : (0 : ℝ) < ku ! := by exact_mod_cast Nat.factorial_pos ku
  have h1 : (n.choose ku : ℝ) ≤ (n : ℝ) ^ ku / ku ! := Nat.choose_le_pow_div ku n
  have h2 : (n : ℝ) ^ ku * Real.exp (-ω) ^ (2 * kt * ku + ku * ku) ≤
      Real.exp (-(ω * kt * ku / 2)) := by
    rw [hn, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_le_exp]
    push_cast
    have hku : (0 : ℝ) ≤ ku := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left (show (kt : ℝ) / 2 ≤ 2 * kt + ku - L by linarith) hku]
  calc (n.choose ku : ℝ) * Real.exp (-ω) ^ (2 * kt * ku + ku * ku)
      ≤ (n : ℝ) ^ ku / ku ! * Real.exp (-ω) ^ (2 * kt * ku + ku * ku) := by gcongr
    _ = ((n : ℝ) ^ ku * Real.exp (-ω) ^ (2 * kt * ku + ku * ku)) / ku ! := by ring
    _ ≤ _ := div_le_div_of_nonneg_right h2 hk0.le

/-- **Theorem 144**: a pinning family of `m` merged leaves gives `m` pins of `u`: since
`|Z*| ≥ m K₁`, `(1 - q^{k_u})^{|Z*|} ≤ ((1 - q^{k_u})^{K₁})^m`. -/
lemma s144_family {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {k Z m K1 : ℕ} (hZ : m * K1 ≤ Z) :
    (1 - q ^ k) ^ Z ≤ ((1 - q ^ k) ^ K1) ^ m := by
  rw [← pow_mul, mul_comm K1 m]
  exact pow_le_pow_of_le_one (by have := pow_le_one₀ (n := k) hq0 hq1; linarith)
    (by have := pow_nonneg hq0 k; linarith) hZ

/-- **Theorem 144**: the weight `θ = q^{∑ j_u k_u} ∏_{u ∈ Π_t} (1 - q^{k_u})` of the sum over
`Z*` is at most `q^j` with `j = ∑ j_u` (all `k_u ≥ 1`), so Theorem 90's sum applies. -/
lemma s144_theta {ι : Type*} (U Pi' : Finset ι) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (j k : ι → ℕ)
    (hk : ∀ u ∈ U, 1 ≤ k u) :
    q ^ (∑ u ∈ U, j u * k u) * ∏ u ∈ Pi', (1 - q ^ k u) ≤ q ^ (∑ u ∈ U, j u) := by
  have h1 : q ^ (∑ u ∈ U, j u * k u) ≤ q ^ (∑ u ∈ U, j u) :=
    pow_le_pow_of_le_one hq0 hq1 (Finset.sum_le_sum fun u hu =>
      Nat.le_mul_of_pos_right _ (hk u hu))
  have h2 : ∏ u ∈ Pi', (1 - q ^ k u) ≤ 1 := Finset.prod_le_one₀
    (fun u _ => by have := pow_le_one₀ (n := k u) hq0 hq1; linarith)
    (fun u _ => by have := pow_nonneg hq0 (k u); linarith)
  have h0 : 0 ≤ ∏ u ∈ Pi', (1 - q ^ k u) := Finset.prod_nonneg
    (fun u _ => by have := pow_le_one₀ (n := k u) hq0 hq1; linarith)
  calc _ ≤ q ^ (∑ u ∈ U, j u) * 1 := mul_le_mul h1 h2 h0 (pow_nonneg hq0 _)
    _ = _ := mul_one _

/-- **Theorem 109, change (1)**, the cycle `{t}` of a core point without a loop whose `m`
leaves are all capped by large points: with `u_k = n q^k`, if `u_k ≥ 1` forces `k ≤ L` and the
leaves have sizes in `[1, k_c]` with `k_c ≤ L` (thin (a) fails), the sum over the sizes is at
most `k_c^m ((L+1) (m+1)^{(m+1)L} + e)`, that is `L^C n^{(m+1) log_{1/q}(m+1)}`. -/
lemma s109_cycle_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {q L : ℝ} (hq0 : 0 ≤ q)
    (hL : 0 ≤ L) {n kc : ℕ} (hkc : (kc : ℝ) ≤ L)
    (hk : ∀ k : ℕ, 1 ≤ (n : ℝ) * q ^ k → (k : ℝ) ≤ L) (B : Finset ℕ) :
    ∑ k ∈ B, ∑ a ∈ Fintype.piFinset (fun _ : ι => Icc 1 kc),
      Real.exp (-(n * q ^ k)) * (n * q ^ k) ^ (k + ∑ i, a i) /
        ((k ! : ℝ) * ∏ i, ((a i) ! : ℝ)) ≤
      (kc : ℝ) ^ Fintype.card ι * ((L + 1) * ((Fintype.card ι : ℝ) + 1) ^
        (((Fintype.card ι : ℝ) + 1) * L) + Real.exp 1) := by
  classical
  set m := Fintype.card ι
  set A := Fintype.piFinset (fun _ : ι => Icc 1 kc)
  have hA : (A.card : ℝ) = (kc : ℝ) ^ m := by
    simp [A, m, Fintype.card_piFinset]
  set y : ℕ → ℝ := fun k => (n : ℝ) * q ^ k
  have hy0 : ∀ k, 0 ≤ y k := fun k => by positivity
  set T : ℕ → (ι → ℕ) → ℝ := fun k a =>
    Real.exp (-(y k)) * y k ^ (k + ∑ i, a i) / ((k ! : ℝ) * ∏ i, ((a i) ! : ℝ))
  have hT0 : ∀ k a, 0 ≤ T k a := fun k a => by
    have : 0 < (k ! : ℝ) * ∏ i, ((a i) ! : ℝ) := mul_pos (by exact_mod_cast Nat.factorial_pos k)
      (Finset.prod_pos fun i _ => by exact_mod_cast Nat.factorial_pos (a i))
    have := hy0 k
    positivity
  have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  set B1 := B.filter fun k => 1 ≤ y k
  set B2 := B.filter fun k => ¬ 1 ≤ y k
  have hsplit : ∑ k ∈ B, ∑ a ∈ A, T k a = ∑ k ∈ B1, ∑ a ∈ A, T k a + ∑ k ∈ B2, ∑ a ∈ A, T k a :=
    (Finset.sum_filter_add_sum_filter_not B _ _).symm
  have h1 : ∑ k ∈ B1, ∑ a ∈ A, T k a ≤
      (kc : ℝ) ^ m * ((L + 1) * ((m : ℝ) + 1) ^ (((m : ℝ) + 1) * L)) := by
    have hterm : ∀ k ∈ B1, ∀ a ∈ A, T k a ≤ ((m : ℝ) + 1) ^ (((m : ℝ) + 1) * L) := by
      intro k hk' a ha
      have hkL := hk k (Finset.mem_filter.1 hk').2
      have hT := s109_multinomial (Finset.univ : Finset ι) a k (hy0 k)
      rw [Finset.card_univ] at hT
      refine hT.trans ?_
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le hm1 ?_
      have hsa : ((∑ i, a i : ℕ) : ℝ) ≤ m * L := by
        have : ∀ i, (a i : ℝ) ≤ L := fun i => by
          have := (Finset.mem_Icc.1 (Fintype.mem_piFinset.1 ha i)).2
          exact (Nat.cast_le.2 this).trans hkc
        push_cast
        calc ∑ i, (a i : ℝ) ≤ ∑ _i : ι, L := Finset.sum_le_sum fun i _ => this i
          _ = m * L := by simp [m]
      push_cast at hsa ⊢
      nlinarith
    have hB1 : B1 ⊆ range (⌊L⌋₊ + 1) := fun k hk' => by
      have hkL := hk k (Finset.mem_filter.1 hk').2
      exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor hkL))
    have hc : (B1.card : ℝ) ≤ L + 1 := by
      have h := Finset.card_le_card hB1
      rw [Finset.card_range] at h
      have : (B1.card : ℝ) ≤ ⌊L⌋₊ + 1 := by exact_mod_cast h
      linarith [Nat.floor_le hL]
    calc ∑ k ∈ B1, ∑ a ∈ A, T k a ≤ ∑ _k ∈ B1, ∑ _a ∈ A, ((m : ℝ) + 1) ^ (((m : ℝ) + 1) * L) :=
          Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun a ha => hterm k hk a ha
      _ = B1.card * (A.card * ((m : ℝ) + 1) ^ (((m : ℝ) + 1) * L)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (L + 1) * ((kc : ℝ) ^ m * ((m : ℝ) + 1) ^ (((m : ℝ) + 1) * L)) := by
          rw [hA]; exact mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by ring
  have h2 : ∑ k ∈ B2, ∑ a ∈ A, T k a ≤ (kc : ℝ) ^ m * Real.exp 1 := by
    obtain ⟨N, hN⟩ : ∃ N, B2 ⊆ range N := ⟨B2.sup id + 1, fun k hk =>
      Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))⟩
    have hterm : ∀ k ∈ B2, ∀ a ∈ A, T k a ≤ (1 : ℝ) ^ k / (k ! : ℝ) := fun k hk a _ => by
      have hy1 : y k < 1 := not_le.1 (Finset.mem_filter.1 hk).2
      rw [one_pow]
      exact s109_small (Finset.univ : Finset ι) a k (hy0 k) hy1.le
    calc ∑ k ∈ B2, ∑ a ∈ A, T k a ≤ ∑ k ∈ B2, ∑ _a ∈ A, (1 : ℝ) ^ k / (k ! : ℝ) :=
          Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun a ha => hterm k hk a ha
      _ = A.card * ∑ k ∈ B2, (1 : ℝ) ^ k / (k ! : ℝ) := by
          rw [Finset.mul_sum]; simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ A.card * ∑ k ∈ range N, (1 : ℝ) ^ k / (k ! : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hN
            fun _ _ _ => by positivity) (by positivity)
      _ ≤ A.card * Real.exp 1 :=
          mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg zero_le_one N) (by positivity)
      _ = _ := by rw [hA]
  show ∑ k ∈ B, ∑ a ∈ A, T k a ≤ _
  rw [hsplit]
  nlinarith

end sums

end Modal.Random

/-! # S108: the sizes of a joint pair in a configuration that is not thin -/

namespace Modal.Random

/-- **The window of a joint pair** (`eq:jp-sum`, `eq:jp-min`): if `θ ≤ n q^x`, `θ ≤ n q^y` and
`n q^x q^y < D`, with `log_{1/q}(θ/D) ≥ 8(J+2) + 2 log_{1/q} D`, `log_{1/q} D ≤ L/4` and
`L ≥ 16 (J+2)`, then `x y ≥ 2 (J+2) L`, `x² + y² ≥ (J+2) L`, `y ≥ 2 log_{1/q} D` and
`x + y ≥ L - log_{1/q} D`. -/
lemma s108_window {ω L θ Dj : ℝ} {n x y J : ℕ} (hω : 0 < ω) (hn : (n : ℝ) = Real.exp (ω * L))
    (hθ0 : 0 < θ) (hD1 : 1 ≤ Dj)
    (hx : θ ≤ n * Real.exp (-ω) ^ x) (hy : θ ≤ n * Real.exp (-ω) ^ y)
    (hxy : (n : ℝ) * Real.exp (-ω) ^ x * Real.exp (-ω) ^ y < Dj)
    (hm : 8 * ((J : ℝ) + 2) + 2 * (Real.log Dj / ω) ≤ Real.log (θ / Dj) / ω)
    (hDL : Real.log Dj / ω ≤ L / 4) (hL : 16 * ((J : ℝ) + 2) ≤ L) :
    2 * ((J : ℝ) + 2) * L ≤ (x : ℝ) * y ∧ ((J : ℝ) + 2) * L ≤ (x : ℝ) ^ 2 + (y : ℝ) ^ 2 ∧
      2 * (Real.log Dj / ω) ≤ y ∧ L - Real.log Dj / ω ≤ (x : ℝ) + y := by
  set lD := Real.log Dj / ω with hlD
  set lθ := Real.log θ / ω with hlθ
  have hDpos : 0 < Dj := by linarith
  have hlD0 : 0 ≤ lD := div_nonneg (Real.log_nonneg hD1) hω.le
  have hm' : Real.log (θ / Dj) / ω = lθ - lD := by
    rw [Real.log_div hθ0.ne' hDpos.ne', sub_div]
  rw [hm'] at hm
  have hpow : ∀ k : ℕ, (n : ℝ) * Real.exp (-ω) ^ k = Real.exp (ω * L - ω * k) := fun k => by
    rw [hn, ← Real.exp_natCast_mul, ← Real.exp_add]; ring_nf
  -- `x ≤ L - lθ`
  have hxle : ∀ k : ℕ, θ ≤ n * Real.exp (-ω) ^ k → (k : ℝ) ≤ L - lθ := fun k hk => by
    rw [hpow] at hk
    have := Real.log_le_log hθ0 hk
    rw [Real.log_exp] at this
    rw [hlθ, le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hω]
    nlinarith
  have hx' := hxle x hx
  have hy' := hxle y hy
  have hsum : L - lD < (x : ℝ) + y := by
    have h1 : (n : ℝ) * Real.exp (-ω) ^ x * Real.exp (-ω) ^ y =
        Real.exp (ω * L - ω * (x + y)) := by
      rw [mul_assoc, ← pow_add, hpow]; push_cast; ring_nf
    rw [h1] at hxy
    have := Real.log_lt_log (Real.exp_pos _) hxy
    rw [Real.log_exp] at this
    rw [hlD, sub_lt_iff_lt_add, ← sub_lt_iff_lt_add', lt_div_iff₀ hω]
    nlinarith
  have hxm : lθ - lD ≤ x := by linarith
  have hym : lθ - lD ≤ y := by linarith
  set m1 := lθ - lD with hm1
  have hm10 : 0 ≤ m1 := by nlinarith
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  refine ⟨?_, ?_, by linarith, hsum.le⟩
  · have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
    have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg y
    have h1 : m1 * ((x : ℝ) + y) / 2 ≤ (x : ℝ) * y := by
      rcases le_total (x : ℝ) y with h | h
      · nlinarith [mul_le_mul_of_nonneg_right hxm (by linarith : (0 : ℝ) ≤ (x : ℝ) + y)]
      · nlinarith [mul_le_mul_of_nonneg_right hym (by linarith : (0 : ℝ) ≤ (x : ℝ) + y)]
    have h2 : m1 * (3 * L / 4) ≤ m1 * ((x : ℝ) + y) :=
      mul_le_mul_of_nonneg_left (by linarith) hm10
    have h3 : 8 * ((J : ℝ) + 2) * (3 * L / 4) ≤ m1 * (3 * L / 4) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    nlinarith
  · have h1 : ((x : ℝ) + y) ^ 2 / 2 ≤ (x : ℝ) ^ 2 + y ^ 2 := by nlinarith [sq_nonneg ((x : ℝ) - y)]
    have h2 : (3 * L / 4) ^ 2 ≤ ((x : ℝ) + y) ^ 2 := by
      have : 3 * L / 4 ≤ (x : ℝ) + y := by linarith
      nlinarith
    nlinarith

end Modal.Random

/-! # S108: the sum over the size of a paid point with coupled core points -/

namespace Modal.Random

open Finset
open scoped Nat

set_option linter.unusedVariables false in
/-- As `s090_paid_sum`, with a factor `(n^k)^c` for `c` coupled core points, the gain being that
of `e - c` pairs. -/
lemma s108_paid_sum {q τ γ L : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {n K1 e i c : ℕ} (hn : 1 ≤ n)
    (hLn : Real.log n = Real.log (1 / q) * L) (he : c + 2 ≤ e) (hτ1 : 1 ≤ τ)
    (hτ : (n : ℝ) * q ^ K1 ≤ τ) (hK1 : L - Real.log τ / Real.log (1 / q) ≤ K1)
    (hτn : 2 * τ ^ e ≤ n) (hγ0 : 0 ≤ γ)
    (hγ : ∀ k : ℕ, 1 ≤ k →
      γ ≤ k * (((e - c : ℕ) : ℝ) - 1) + i * (Real.log (1 / (1 - q ^ k)) / Real.log (1 / q)))
    (B : Finset ℕ) (hB : ∀ k ∈ B, 1 ≤ k) :
    ∑ k ∈ B, (n.choose k : ℝ) * q ^ (e * K1 * k) * (1 - q ^ k) ^ (i * K1) * ((n : ℝ) ^ k) ^ c ≤
      ((⌈γ⌉₊ : ℝ) + 2) * τ ^ (e * ⌈γ⌉₊) *
        τ ^ ((i : ℝ) * (Real.log (1 / (1 - q)) / Real.log (1 / q))) * (n : ℝ) ^ (-γ) := by
  set ω := Real.log (1 / q) with hωdef
  have hω : 0 < ω := Real.log_pos (by rw [one_div]; exact one_lt_inv₀ hq0 |>.2 hq1)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set ℓ := Real.log n with hℓdef
  have hℓ : 0 ≤ ℓ := Real.log_nonneg (by exact_mod_cast hn)
  have hτ0 : 0 < τ := by linarith
  set T := Real.log τ with hTdef
  have hT : 0 ≤ T := Real.log_nonneg hτ1
  set k0 := ⌈γ⌉₊ with hk0
  set l1 := Real.log (1 / (1 - q)) / ω with hl1def
  have hD : ℓ - ω * K1 ≤ T := by
    have := mul_le_mul_of_nonneg_left hK1 hω.le
    rw [mul_sub, mul_div_cancel₀ _ hω.ne'] at this
    linarith
  set e' := e - c with he'
  have he'2 : 2 ≤ e' := by omega
  have hee : (e : ℝ) = e' + c := by rw [he']; push_cast [show c ≤ e by omega]; ring
  set M := Real.exp (e' * k0 * T + i * l1 * T - γ * ℓ) with hM
  set r := Real.exp (e * T - ℓ) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r ≤ 1 / 2 := by
    have : r = τ ^ e / n := by
      rw [hr, Real.exp_sub, Real.exp_natCast_mul, hTdef, Real.exp_log hτ0, hℓdef,
        Real.exp_log hn0]
    rw [this, div_le_iff₀ hn0]; linarith
  have hM0 : 0 ≤ M := (Real.exp_pos _).le
  set Z := Real.exp (c * k0 * T) with hZ
  have hZ0 : 0 ≤ Z := (Real.exp_pos _).le
  have hterm : ∀ k ∈ B, (n.choose k : ℝ) * q ^ (e * K1 * k) * (1 - q ^ k) ^ (i * K1) *
      ((n : ℝ) ^ k) ^ c ≤ Z * (if k ≤ k0 then M else M * r ^ (k - k0)) := by
    intro k hk
    have hk1 := hB k hk
    have hqk1 : q ^ k ≤ q := pow_le_of_le_one hq0.le hq1.le (by omega)
    have hqk : 0 < 1 - q ^ k := by linarith
    have hlk : 0 ≤ Real.log (1 / (1 - q ^ k)) :=
      Real.log_nonneg (by rw [le_div_iff₀ hqk]; linarith [pow_pos hq0 k])
    have hl1 : Real.log (1 / (1 - q ^ k)) / ω ≤ l1 := by
      rw [hl1def]
      refine div_le_div_of_nonneg_right (Real.log_le_log (by positivity) ?_) hω.le
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
    -- `q^{e K₁ k} n^{c k} ≤ q^{e' K₁ k} τ^{c k}`
    have hsplit : (n.choose k : ℝ) * q ^ (e * K1 * k) * (1 - q ^ k) ^ (i * K1) *
        ((n : ℝ) ^ k) ^ c ≤ ((n.choose k : ℝ) * q ^ (e' * K1 * k) * (1 - q ^ k) ^ (i * K1)) *
          Real.exp (c * k * T) := by
      have h1 : q ^ (e * K1 * k) * ((n : ℝ) ^ k) ^ c =
          q ^ (e' * K1 * k) * (((n : ℝ) * q ^ K1) ^ k) ^ c := by
        have hec : e = e' + c := by omega
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
          show e * K1 * k = e' * K1 * k + K1 * k * c by rw [hec]; ring, pow_add]
        ring
      have h2 : (((n : ℝ) * q ^ K1) ^ k) ^ c ≤ Real.exp (c * k * T) := by
        rw [← pow_mul, show c * (k : ℝ) * T = ((k * c : ℕ) : ℝ) * T by push_cast; ring,
          Real.exp_natCast_mul, hTdef, Real.exp_log hτ0]
        exact pow_le_pow_left₀ (by positivity) hτ _
      have h0 : 0 ≤ (n.choose k : ℝ) * q ^ (e' * K1 * k) * (1 - q ^ k) ^ (i * K1) := by
        positivity
      calc _ = ((n.choose k : ℝ) * q ^ (e' * K1 * k) * (1 - q ^ k) ^ (i * K1)) *
            (((n : ℝ) * q ^ K1) ^ k) ^ c := by
            rw [show (n.choose k : ℝ) * q ^ (e * K1 * k) * (1 - q ^ k) ^ (i * K1) *
              ((n : ℝ) ^ k) ^ c = (n.choose k : ℝ) * (1 - q ^ k) ^ (i * K1) *
              (q ^ (e * K1 * k) * ((n : ℝ) ^ k) ^ c) by ring, h1]
            ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 h0
    have hexp := s090_paid_exponent (k := (k : ℝ)) (e := (e' : ℝ)) (i := (i : ℝ))
      (K1 := (K1 : ℝ)) (k0 := (k0 : ℝ)) hω hℓ hT (by exact_mod_cast he'2)
      (by exact_mod_cast hk1) (Nat.cast_nonneg i) hlk hl1 hD (hγ k hk1) (Nat.le_ceil γ)
    have hb := (s090_paid_term (e := e') hq0 hq1 hn hk1).trans (Real.exp_le_exp.2 hexp)
    refine hsplit.trans ((mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le).trans ?_)
    rw [← Real.exp_add, show (e' : ℝ) * k0 * T + i * l1 * T - γ * ℓ +
      max 0 ((k : ℝ) - k0) * (e' * T - ℓ) + c * k * T = (e' * k0 * T + i * l1 * T - γ * ℓ) +
      (max 0 ((k : ℝ) - k0) * (e' * T - ℓ) + c * k * T) by ring, Real.exp_add, ← hM]
    split_ifs with hkk
    · have : (k : ℝ) ≤ k0 := by exact_mod_cast hkk
      rw [max_eq_left (by linarith), zero_mul, zero_add, hZ]
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hM0
      have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hc0) hT
    · have hc : ((k - k0 : ℕ) : ℝ) = (k : ℝ) - k0 := by rw [Nat.cast_sub (by omega)]
      rw [max_eq_right (by rw [← hc]; positivity), ← hc, hZ, hr, ← Real.exp_natCast_mul]
      rw [show Real.exp (((k - k0 : ℕ) : ℝ) * (e' * T - ℓ) + c * k * T) =
        Real.exp (c * k0 * T) * Real.exp (((k - k0 : ℕ) : ℝ) * (e * T - ℓ)) by
          rw [← Real.exp_add]; congr 1; rw [hee, hc]; ring]
      ring_nf; exact le_rfl
  rw [← Finset.sum_filter_add_sum_filter_not B (fun k => k ≤ k0)]
  have h1 : ∑ k ∈ B.filter (fun k => k ≤ k0), (n.choose k : ℝ) * q ^ (e * K1 * k) *
      (1 - q ^ k) ^ (i * K1) * ((n : ℝ) ^ k) ^ c ≤ (k0 + 1) * (Z * M) := by
    refine (Finset.sum_le_sum fun k hk => (hterm k (Finset.mem_filter.1 hk).1).trans
      (show Z * (if k ≤ k0 then M else M * r ^ (k - k0)) ≤ Z * M by
        simp [(Finset.mem_filter.1 hk).2])).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hZ0 hM0)
    have hsub : B.filter (fun k => k ≤ k0) ⊆ range (k0 + 1) := fun k hk =>
      Finset.mem_range.2 (by have := (Finset.mem_filter.1 hk).2; omega)
    have := Finset.card_le_card hsub
    rw [Finset.card_range] at this
    exact_mod_cast this
  have h2 : ∑ k ∈ B.filter (fun k => ¬ k ≤ k0), (n.choose k : ℝ) * q ^ (e * K1 * k) *
      (1 - q ^ k) ^ (i * K1) * ((n : ℝ) ^ k) ^ c ≤ Z * M := by
    refine (Finset.sum_le_sum fun k hk => (hterm k (Finset.mem_filter.1 hk).1).trans
      (show Z * (if k ≤ k0 then M else M * r ^ (k - k0)) ≤ Z * M * r ^ (k - k0) by
        simp [(Finset.mem_filter.1 hk).2, mul_assoc])).trans ?_
    rw [← Finset.mul_sum]
    have hg := s090_geom_shift (B.filter (fun k => ¬ k ≤ k0)) k0
      (fun k hk => by have := (Finset.mem_filter.1 hk).2; omega) hr0 hr1
    calc Z * M * ∑ k ∈ B.filter (fun k => ¬ k ≤ k0), r ^ (k - k0) ≤ Z * M * (2 * r) :=
          mul_le_mul_of_nonneg_left hg (mul_nonneg hZ0 hM0)
      _ ≤ Z * M * 1 := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hZ0 hM0)
      _ = Z * M := mul_one _
  have hfin : ((k0 : ℝ) + 2) * τ ^ (e * k0) *
      τ ^ ((i : ℝ) * l1) * (n : ℝ) ^ (-γ) = ((k0 : ℝ) + 2) * (Z * M) := by
    rw [hM, hZ, Real.rpow_def_of_pos hτ0, Real.rpow_def_of_pos hn0, ← hTdef, ← hℓdef,
      show τ ^ (e * k0) = Real.exp (((e * k0 : ℕ) : ℝ) * T) by
        rw [Real.exp_natCast_mul, hTdef, Real.exp_log hτ0],
      mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 2; push_cast; rw [hee]; ring
  rw [hfin]
  linarith

end Modal.Random

/-! # S108: summing out clusters that hang on two clusters (`s090_hang` with two parents) -/

namespace Modal.Random

open Finset

theorem s108_hang2 {ι : Type*} [Fintype ι] [DecidableEq ι] (Bx : ι → Finset ℕ) (H : Finset ι)
    (β γ : ι → ι) (hβ : ∀ h ∈ H, β h ∉ H) (hγ : ∀ h ∈ H, γ h ∉ H)
    (f : ι → ℕ → ℕ → ℕ → ℝ) (g : ι → ℕ → ℕ → ℝ)
    (hf0 : ∀ h x y z, 0 ≤ f h x y z) (hg0 : ∀ h y z, 0 ≤ g h y z)
    (hfg : ∀ h ∈ H, ∀ y z, ∑ x ∈ Bx h, f h x y z ≤ g h y z)
    (G : (ι → ℕ) → ℝ) (hG0 : ∀ k, 0 ≤ G k)
    (hGH : ∀ k k' : ι → ℕ, (∀ v, v ∉ H → k v = k' v) → G k = G k') :
    ∑ k ∈ Fintype.piFinset Bx, G k * ∏ h ∈ H, f h (k h) (k (β h)) (k (γ h)) ≤
      ∑ k ∈ Fintype.piFinset (fun v => if v ∈ H then {0} else Bx v),
        G k * ∏ h ∈ H, g h (k (β h)) (k (γ h)) := by
  induction H using Finset.induction_on generalizing Bx G with
  | empty => simp
  | insert w H hwH ih =>
    have hβw : β w ≠ w := fun h =>
      hβ w (Finset.mem_insert_self w H) (by rw [h]; exact Finset.mem_insert_self w H)
    have hγw : γ w ≠ w := fun h =>
      hγ w (Finset.mem_insert_self w H) (by rw [h]; exact Finset.mem_insert_self w H)
    have hβw' : β w ∉ H := fun h =>
      hβ w (Finset.mem_insert_self w H) (Finset.mem_insert_of_mem h)
    have hγw' : γ w ∉ H := fun h =>
      hγ w (Finset.mem_insert_self w H) (Finset.mem_insert_of_mem h)
    have hβH : ∀ h ∈ H, β h ≠ w := fun h hh e =>
      hβ h (Finset.mem_insert_of_mem hh) (e ▸ Finset.mem_insert_self w H)
    have hγH : ∀ h ∈ H, γ h ≠ w := fun h hh e =>
      hγ h (Finset.mem_insert_of_mem hh) (e ▸ Finset.mem_insert_self w H)
    set Bx' := Function.update Bx w {0} with hBx'
    rw [s088_sum_split Bx w 0]
    have hterm : ∀ x, ∀ k : ι → ℕ, G (Function.update k w x) *
        ∏ h ∈ insert w H, f h (Function.update k w x h) (Function.update k w x (β h))
          (Function.update k w x (γ h)) =
        (G k * ∏ h ∈ H, f h (k h) (k (β h)) (k (γ h))) * f w x (k (β w)) (k (γ w)) := by
      intro x k
      have hG : G (Function.update k w x) = G k :=
        hGH _ _ fun v hv => by
          rw [Function.update_of_ne (fun h => hv (by rw [h]; exact Finset.mem_insert_self w H))]
      rw [hG, Finset.prod_insert hwH, Function.update_self, Function.update_of_ne hβw,
        Function.update_of_ne hγw]
      have : ∀ h ∈ H, f h (Function.update k w x h) (Function.update k w x (β h))
          (Function.update k w x (γ h)) = f h (k h) (k (β h)) (k (γ h)) := by
        intro h hh
        have hh1 : h ≠ w := fun e => hwH (e ▸ hh)
        rw [Function.update_of_ne hh1, Function.update_of_ne (hβH h hh),
          Function.update_of_ne (hγH h hh)]
      rw [Finset.prod_congr rfl this]
      ring
    simp only [hterm]
    rw [Finset.sum_comm]
    calc ∑ k ∈ Fintype.piFinset Bx', ∑ x ∈ Bx w,
          (G k * ∏ h ∈ H, f h (k h) (k (β h)) (k (γ h))) * f w x (k (β w)) (k (γ w))
        = ∑ k ∈ Fintype.piFinset Bx', (G k * ∏ h ∈ H, f h (k h) (k (β h)) (k (γ h))) *
            ∑ x ∈ Bx w, f w x (k (β w)) (k (γ w)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
      _ ≤ ∑ k ∈ Fintype.piFinset Bx', (G k * g w (k (β w)) (k (γ w))) *
            ∏ h ∈ H, f h (k h) (k (β h)) (k (γ h)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have h0 : 0 ≤ G k * ∏ h ∈ H, f h (k h) (k (β h)) (k (γ h)) :=
            mul_nonneg (hG0 k) (Finset.prod_nonneg fun h _ => hf0 _ _ _ _)
          have := hfg w (Finset.mem_insert_self w H) (k (β w)) (k (γ w))
          calc (G k * ∏ h ∈ H, f h (k h) (k (β h)) (k (γ h))) *
                ∑ x ∈ Bx w, f w x (k (β w)) (k (γ w))
              ≤ (G k * ∏ h ∈ H, f h (k h) (k (β h)) (k (γ h))) * g w (k (β w)) (k (γ w)) :=
                mul_le_mul_of_nonneg_left this h0
            _ = _ := by ring
      _ ≤ ∑ k ∈ Fintype.piFinset (fun v => if v ∈ H then {0} else Bx' v),
            (G k * g w (k (β w)) (k (γ w))) * ∏ h ∈ H, g h (k (β h)) (k (γ h)) := by
          refine ih Bx' (fun h hh e => hβ h (Finset.mem_insert_of_mem hh)
              (Finset.mem_insert_of_mem e)) (fun h hh e => hγ h (Finset.mem_insert_of_mem hh)
              (Finset.mem_insert_of_mem e)) (fun h hh y z => ?_) _
            (fun k => mul_nonneg (hG0 k) (hg0 _ _ _)) (fun k k' hk => ?_)
          · have hh1 : h ≠ w := fun e => hwH (e ▸ hh)
            rw [hBx', Function.update_of_ne hh1]
            exact hfg h (Finset.mem_insert_of_mem hh) y z
          · rw [hGH k k' fun v hv => hk v fun h => hv (Finset.mem_insert_of_mem h), hk _ hβw',
              hk _ hγw']
      _ = ∑ k ∈ Fintype.piFinset (fun v => if v ∈ insert w H then {0} else Bx v),
            G k * ∏ h ∈ insert w H, g h (k (β h)) (k (γ h)) := by
          have hbox : (fun v => if v ∈ H then {0} else Bx' v) =
              (fun v => if v ∈ insert w H then ({0} : Finset ℕ) else Bx v) := by
            funext v
            by_cases hv : v = w
            · subst hv; simp [hBx', hwH]
            · simp [hBx', Finset.mem_insert, hv]
          rw [hbox]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.prod_insert hwH]
          ring

end Modal.Random
