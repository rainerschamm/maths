import Maths.Statements.S194Bad
import Maths.Statements.S194Params

/-!
# S194(b) (monograph Theorem 10.36(b), `thm:special-points-miss-a-cell`): the count

Notation of `Maths/Statements/S194a.lean` to `S194Params.lean`.

**Theorem 194(b).** Let `k ≥ 2^16`, `s = ⌈log k⌉ + 14`, `r = ⌈log s⌉ + 3` and `n = k - r`.
Then, for every simple gadget `𝓕` with `r` non-central points and `|N(v)| ≥ r - 3`, every choice
of `s` distinct special points and of `s` distinct patterns `a_j` with at least four ones and
none equal to `𝟏`, at least `2^{nk - 1.07n - 2}` frames of `𝒜` are simple.

* `s194_τ_bounds`: `2^r/2 ≤ τ ≤ 2^r` (from `256 #{p : ≤ 3 ones} ≤ 93 · 2^r` and `8s ≤ 2^r`).
* `S194b_general`: the theorem for finite `V`, `W` (`W` linearly ordered) with
  `k = |V| + |W| ≥ 2^16`, `s = s194s k`, `|V| = s194r k`; in fact with `2^{nk - n - 2}`.
* `S194b`: the book's form, `V = Fin r`, `W = Fin (k - r)`; `s194s_eq`, `s194r_eq`: the
  parameters are `⌈log₂ k⌉₊ + 14` and `⌈log₂ s⌉₊ + 3`.
* `s194_patterns`: for `V = Fin r` the patterns exist (the book's "so the patterns
  `a_1, …, a_s` exist").

**Proof, and how it differs from the book's.** `|Ω| = 2^{n²} τ^n` exactly (`s194_card_Ω`, `Ω`
= (E1) and (E2)); every frame of `Ω` is simple and in `𝒜` unless some `w ≠ u_j` misses the cell
of `a_j` (at most `s n 2^{n²} (τ - 1/4)^n ≤ |Ω|/2` frames, `s194_card_miss`,
`s194_miss_small`) or some labelling of `s194L` has `P_ℓ` (at most `|Ω| 2^{-k/8}`,
`s194_cong_count`, by (a) through `s194_bad`). So at least `|Ω|/4 ≥ 2^{n²} 2^{(r-1)n}/4` frames
of `𝒜` are simple. The book instead sums over the good configurations of arrows into `V`,
with Chernoff bounds for the sizes of the cells, and loses `0.4n` for the missed cells and
`0.67n` for (E1); here (E1) and (E2) together cost at most `n` (as `τ ≥ 2^{r-1}`).

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

set_option linter.unusedSectionVars false

namespace Modal

open Finset Real Modal.S225

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [LinearOrder W] {s : ℕ}

open Classical in
/-- **`2^r/2 ≤ τ ≤ 2^r`** for `r ≥ 8` and `8s ≤ 2^r`. -/
lemma s194_τ_bounds {a : Fin s → V → Bool} (ha : Function.Injective a)
    (hr8 : 8 ≤ Fintype.card V) (h8s : 8 * s ≤ 2 ^ Fintype.card V) :
    (2 : ℝ) ^ Fintype.card V / 2 ≤ s194τ a ∧ s194τ a ≤ 2 ^ Fintype.card V := by
  constructor
  · -- `wt p ≥ [E1 p] - (1/2)[p ∈ range a]`
    have hwt : ∀ p, (if 4 ≤ (univ.filter fun v => p v = true).card then (1 : ℝ) else 0) -
        (1 / 2) * (if ∃ j, a j = p then 1 else 0) ≤ s194wt a p := by
      intro p; unfold s194wt; split_ifs <;> norm_num
    have hsum := sum_le_sum fun p (_ : p ∈ univ) => hwt p
    rw [sum_sub_distrib, ← mul_sum, sum_boole, sum_boole] at hsum
    have hA : (univ.filter fun p : V → Bool => ∃ j, a j = p).card = s := by
      have : (univ.filter fun p : V → Bool => ∃ j, a j = p) = univ.image a := by
        ext p; simp
      rw [this, card_image_of_injective _ ha, card_univ, Fintype.card_fin]
    have hB := s194_le3 V
    have hC := s194_choose_le hr8
    have hPB := card_filter_add_card_filter_not (s := (univ : Finset (V → Bool)))
      (fun p => 4 ≤ (univ.filter fun v => p v = true).card)
    rw [card_univ, Fintype.card_fun, Fintype.card_bool] at hPB
    have e : (univ.filter fun p : V → Bool => ¬ 4 ≤ (univ.filter fun v => p v = true).card) =
        univ.filter fun p : V → Bool => (univ.filter fun v => p v = true).card ≤ 3 := by
      ext p; simp only [mem_filter, mem_univ, true_and]; omega
    rw [e] at hPB
    have hP : 163 * 2 ^ Fintype.card V ≤ 256 * (univ.filter fun p : V → Bool =>
        4 ≤ (univ.filter fun v => p v = true).card).card := by
      have := Nat.mul_le_mul_left 256 hB
      omega
    have hP' : (163 : ℝ) * 2 ^ Fintype.card V ≤ 256 * (univ.filter fun p : V → Bool =>
        4 ≤ (univ.filter fun v => p v = true).card).card := by exact_mod_cast hP
    have h8s' : (8 : ℝ) * s ≤ 2 ^ Fintype.card V := by exact_mod_cast h8s
    unfold s194τ
    rw [hA] at hsum
    linarith
  · unfold s194τ
    calc ∑ p, s194wt a p ≤ ∑ _p : V → Bool, (1 : ℝ) := sum_le_sum fun p _ => s194wt_le_one a p
      _ = 2 ^ Fintype.card V := by simp

open Classical in
/-- **Theorem 194(b)**, for finite `V`, `W`: at least `2^{nk - n - 2} ≥ 2^{nk - 1.07n - 2}`
frames of `𝒜` are simple. -/
theorem S194b_general {RF : Option V → Option V → Prop} (hc : IsCentral RF none)
    (hs : S225Simple RF none)
    (hN : ∀ v, Fintype.card V - 3 ≤ (univ.filter fun u => ¬ RF (some v) (some u)).card)
    {u : Fin s → W} (hu : Function.Injective u) {a : Fin s → V → Bool}
    (ha : Function.Injective a) (ha4 : ∀ j, 4 ≤ (univ.filter fun v => a j v = true).card)
    (ha1 : ∀ j, a j ≠ fun _ => true)
    (hk : 2 ^ 16 ≤ Fintype.card V + Fintype.card W)
    (hsk : s = s194s (Fintype.card V + Fintype.card W))
    (hrk : Fintype.card V = s194r (Fintype.card V + Fintype.card W)) :
    (2 : ℝ) ^ ((Fintype.card W : ℝ) * (Fintype.card V + Fintype.card W) -
        Fintype.card W - 2) ≤
      ((univ.filter fun e : W × (V ⊕ W) → Bool =>
        s194A u a e ∧ S225Simple (s189G RF e) none).card : ℝ) := by
  set r := Fintype.card V with hrdef
  set n := Fintype.card W with hndef
  set k := r + n with hkdef
  obtain ⟨hs30, hr8, h8s, hrs, h4r, hsn, h14, -⟩ := s194_params hk
  have hmiss0 := s194_miss_small hk
  rw [← hsk] at hs30 h14
  rw [← hrk] at hr8 h4r
  rw [← hsk, ← hrk] at h8s hrs hsn hmiss0
  have hnk : k - r = n := by omega
  rw [hnk] at hsn hmiss0
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨hτ1, hτ2⟩ := s194_τ_bounds (s := s) ha hr8 h8s
  rw [← hrdef] at hτ1 hτ2
  set τ := s194τ a
  have hτpos : 0 < τ := lt_of_lt_of_le (by positivity) hτ1
  set Om := ((univ.filter fun e : W × (V ⊕ W) → Bool => s194Ω u a e).card : ℝ)
  have hOm : Om = 2 ^ (n * n) * τ ^ n := s194_card_Ω ha
  set Good := univ.filter fun e : W × (V ⊕ W) → Bool =>
    s194A u a e ∧ S225Simple (s189G RF e) none
  set pairs := (univ : Finset (Fin s × W)).filter fun jw => jw.2 ≠ u jw.1
  set Mi := fun jw : Fin s × W => univ.filter fun e : W × (V ⊕ W) → Bool =>
    s194Ω u a e ∧ s194Miss a jw.1 jw.2 e
  set Pl := fun ℓ : W → s189Lab V W => univ.filter fun e : W × (V ⊕ W) → Bool =>
    s194Ω u a e ∧ s194P RF ℓ e
  have hsub : (univ.filter fun e : W × (V ⊕ W) → Bool => s194Ω u a e) ⊆
      Good ∪ pairs.biUnion Mi ∪ (s194L u).biUnion Pl := by
    intro e he
    have hΩ : s194Ω u a e := (mem_filter.1 he).2
    by_cases hm : ∃ jw ∈ pairs, s194Miss a jw.1 jw.2 e
    · obtain ⟨jw, hjw, hmw⟩ := hm
      exact mem_union_left _ (mem_union_right _ (mem_biUnion.2 ⟨jw, hjw,
        mem_filter.2 ⟨mem_univ _, hΩ, hmw⟩⟩))
    push Not at hm
    have hE3 : s194E3 u a e := by
      intro j
      have hsee : ∀ w, w ≠ u j → ∃ t, s194Pat e t = a j ∧ e (w, .inr t) = true := by
        intro w hw
        have := hm (j, w) (mem_filter.2 ⟨mem_univ _, hw⟩)
        unfold s194Miss at this
        push Not at this
        obtain ⟨t, h1, h2⟩ := this
        exact ⟨t, h1, by simpa using h2⟩
      refine ⟨?_, hsee⟩
      obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card (show 1 < n by omega) (u j)
      obtain ⟨t, ht, -⟩ := hsee w hw
      exact ⟨t, ht⟩
    have hA : s194A u a e := ⟨hΩ.1, hΩ.2, hE3⟩
    by_cases hsim : S225Simple (s189G RF e) none
    · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨mem_univ _, hA, hsim⟩))
    · obtain ⟨ℓ, hℓ, hP⟩ := s194_bad hc hs hN ha1 hA hsim
      exact mem_union_right _ (mem_biUnion.2 ⟨ℓ, hℓ, mem_filter.2 ⟨mem_univ _, hΩ, hP⟩⟩)
  have hcard := (card_le_card hsub).trans ((card_union_le _ _).trans
    (add_le_add ((card_union_le _ _).trans (add_le_add le_rfl card_biUnion_le))
      card_biUnion_le))
  have hcard' : Om ≤ (Good.card : ℝ) + ∑ jw ∈ pairs, ((Mi jw).card : ℝ) +
      ∑ ℓ ∈ s194L u, ((Pl ℓ).card : ℝ) := by
    have := (Nat.cast_le (α := ℝ)).2 hcard
    push_cast at this
    exact this
  -- the misses
  have hpairs : (pairs.card : ℝ) ≤ s * n := by
    have : pairs.card ≤ s * n := by
      refine (card_filter_le _ _).trans ?_
      rw [card_univ, Fintype.card_prod, Fintype.card_fin]
    exact_mod_cast this
  have hq : 0 ≤ τ - 1 / 4 := by
    have : (2 : ℝ) ^ 8 ≤ 2 ^ r := pow_le_pow_right₀ (by norm_num) hr8
    linarith
  have hMi : ∑ jw ∈ pairs, ((Mi jw).card : ℝ) ≤
      s * n * (2 ^ (n * n) * (τ - 1 / 4) ^ n) := by
    calc ∑ jw ∈ pairs, ((Mi jw).card : ℝ) ≤ ∑ _jw ∈ pairs, 2 ^ (n * n) * (τ - 1 / 4) ^ n :=
          sum_le_sum fun jw hjw => s194_card_miss ha jw.1 (ha4 jw.1) (mem_filter.1 hjw).2
      _ = pairs.card * (2 ^ (n * n) * (τ - 1 / 4) ^ n) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ s * n * (2 ^ (n * n) * (τ - 1 / 4) ^ n) := by gcongr
  -- `(τ - 1/4)^n ≤ τ^n (1 - 2^{-(r+2)})^n`
  have hfac : (τ - 1 / 4) ^ n ≤ τ ^ n * (1 - 1 / ((2 ^ (r + 2) : ℕ) : ℝ)) ^ n := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ hq ?_ n
    have h1 : 1 / ((2 ^ (r + 2) : ℕ) : ℝ) ≤ 1 / (4 * τ) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      push_cast
      rw [pow_add]; nlinarith
    have : τ * (1 / (4 * τ)) = 1 / 4 := by field_simp
    nlinarith
  have hMi' : ∑ jw ∈ pairs, ((Mi jw).card : ℝ) ≤ Om / 2 := by
    refine hMi.trans ?_
    rw [hOm]
    have h2 : (0 : ℝ) ≤ 2 ^ (n * n) := by positivity
    have h3 : (0 : ℝ) ≤ (s : ℝ) * n := by positivity
    calc (s : ℝ) * n * (2 ^ (n * n) * (τ - 1 / 4) ^ n)
        ≤ s * n * (2 ^ (n * n) * (τ ^ n * (1 - 1 / ((2 ^ (r + 2) : ℕ) : ℝ)) ^ n)) := by gcongr
      _ = 2 ^ (n * n) * τ ^ n * ((s : ℝ) * n * (1 - 1 / ((2 ^ (r + 2) : ℕ) : ℝ)) ^ n) := by ring
      _ ≤ 2 ^ (n * n) * τ ^ n * (1 / 2) :=
          mul_le_mul_of_nonneg_left hmiss0 (by positivity)
      _ = 2 ^ (n * n) * τ ^ n / 2 := by ring
  -- the congruences
  have hPl := s194_cong_count RF hu a (by omega) (by omega) h14
  have hk8 : (2 : ℝ) ^ (-(((r + n : ℕ) : ℝ) / 8)) ≤ 1 / 4 := by
    have hk' : (16 : ℝ) ≤ ((r + n : ℕ) : ℝ) / 8 := by
      have : (65536 : ℝ) ≤ ((r + n : ℕ) : ℝ) := by exact_mod_cast hk
      linarith
    calc (2 : ℝ) ^ (-(((r + n : ℕ) : ℝ) / 8)) ≤ 2 ^ (-(2 : ℝ)) :=
          rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 / 4 := by rw [rpow_neg (by norm_num)]; norm_num
  have hOm0 : 0 ≤ Om := Nat.cast_nonneg _
  have hPl' : ∑ ℓ ∈ s194L u, ((Pl ℓ).card : ℝ) ≤ Om / 4 := by
    refine hPl.trans ?_
    have := mul_le_mul_of_nonneg_left hk8 hOm0
    linarith
  have hGood : Om / 4 ≤ (Good.card : ℝ) := by linarith
  -- the final bound
  refine le_trans ?_ hGood
  rw [hOm]
  have hτ' : (2 : ℝ) ^ r * (1 / 2) ≤ τ := by linarith
  have e1 : (2 : ℝ) ^ ((n : ℝ) * (r + n) - n - 2) =
      2 ^ (n * n) * ((2 : ℝ) ^ r * (1 / 2)) ^ n / 4 := by
    have a1 : (2 : ℝ) ^ (-(n : ℝ)) = (1 / 2) ^ n := by
      rw [rpow_neg (by norm_num), rpow_natCast, one_div, inv_pow]
    have a2 : (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 := by rw [rpow_neg (by norm_num)]; norm_num
    rw [show (n : ℝ) * (r + n) - n - 2 = ((n * n + r * n : ℕ) : ℝ) + (-(n : ℝ)) + (-(2 : ℝ)) by
      push_cast; ring, rpow_add (by norm_num), rpow_add (by norm_num), rpow_natCast, a1, a2,
      pow_add, pow_mul, mul_pow]
    ring
  rw [e1]
  have : ((2 : ℝ) ^ r * (1 / 2)) ^ n ≤ τ ^ n := pow_le_pow_left₀ (by positivity) hτ' n
  have h0 : (0 : ℝ) ≤ 2 ^ (n * n) := by positivity
  nlinarith

/-- `s = ⌈log₂ k⌉ + 14`. -/
lemma s194s_eq (k : ℕ) : s194s k = ⌈logb 2 k⌉₊ + 14 := by
  unfold s194s
  congr 1
  exact_mod_cast (natCeil_logb_natCast 2 k).symm

/-- `r = ⌈log₂ s⌉ + 3`. -/
lemma s194r_eq (k : ℕ) : s194r k = ⌈logb 2 (s194s k)⌉₊ + 3 := by
  unfold s194r
  congr 1
  exact_mod_cast (natCeil_logb_natCast 2 (s194s k)).symm

open Classical in
/-- **Theorem 194(b)**, the book's form: `k ≥ 2^16`, `s = ⌈log₂ k⌉ + 14`, `r = ⌈log₂ s⌉ + 3`,
`n = k - r`, `V = Fin r`, `W = Fin n`: for every simple gadget with `|N(v)| ≥ r - 3`, all distinct
special points and all distinct patterns with at least four ones, none `𝟏`, at least
`2^{nk - 1.07n - 2}` frames of `𝒜` are simple. -/
theorem S194b {k : ℕ} (hk : 2 ^ 16 ≤ k)
    {RF : Option (Fin (s194r k)) → Option (Fin (s194r k)) → Prop}
    (hc : IsCentral RF none) (hs : S225Simple RF none)
    (hN : ∀ v, s194r k - 3 ≤ (univ.filter fun u => ¬ RF (some v) (some u)).card)
    {u : Fin (s194s k) → Fin (k - s194r k)} (hu : Function.Injective u)
    {a : Fin (s194s k) → Fin (s194r k) → Bool} (ha : Function.Injective a)
    (ha4 : ∀ j, 4 ≤ (univ.filter fun v => a j v = true).card)
    (ha1 : ∀ j, a j ≠ fun _ => true) :
    (2 : ℝ) ^ (((k - s194r k : ℕ) : ℝ) * k - 1.07 * ((k - s194r k : ℕ) : ℝ) - 2) ≤
      ((univ.filter fun e : Fin (k - s194r k) × (Fin (s194r k) ⊕ Fin (k - s194r k)) → Bool =>
        s194A u a e ∧ S225Simple (s189G RF e) none).card : ℝ) := by
  obtain ⟨-, -, -, -, h4r, -, -, -⟩ := s194_params hk
  have hsum : s194r k + (k - s194r k) = k := Nat.add_sub_cancel' (by omega)
  have h := S194b_general (V := Fin (s194r k)) (W := Fin (k - s194r k)) hc hs
    (by simpa using hN) hu ha ha4 ha1 (by simp only [Fintype.card_fin]; omega)
    (by simp only [Fintype.card_fin]; rw [hsum]) (by simp only [Fintype.card_fin]; rw [hsum])
  simp only [Fintype.card_fin] at h
  refine le_trans ?_ h
  refine rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have hk' : (k : ℝ) = (s194r k : ℝ) + ((k - s194r k : ℕ) : ℝ) := by
    rw [← Nat.cast_add, hsum]
  rw [hk']
  have : (0 : ℝ) ≤ ((k - s194r k : ℕ) : ℝ) := Nat.cast_nonneg _
  linarith

open Classical in
/-- **The patterns exist**: for `k ≥ 2^16` there are `s` distinct patterns on `r` points with at
least four ones, none `𝟏`. -/
lemma s194_patterns {k : ℕ} (hk : 2 ^ 16 ≤ k) :
    ∃ a : Fin (s194s k) → Fin (s194r k) → Bool, Function.Injective a ∧
      (∀ j, 4 ≤ (univ.filter fun v => a j v = true).card) ∧ ∀ j, a j ≠ fun _ => true := by
  obtain ⟨hs30, hr8, h8s, -, -, -, -, -⟩ := s194_params hk
  set r := s194r k
  set s := s194s k
  set G := univ.filter fun p : Fin r → Bool =>
    4 ≤ (univ.filter fun v => p v = true).card ∧ p ≠ fun _ => true
  have hG : s ≤ G.card := by
    have hB := s194_le3 (Fin r)
    rw [Fintype.card_fin] at hB
    have hC := s194_choose_le hr8
    have hPB := card_filter_add_card_filter_not (s := (univ : Finset (Fin r → Bool)))
      (fun p => 4 ≤ (univ.filter fun v => p v = true).card)
    rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hPB
    have e : (univ.filter fun p : Fin r → Bool => ¬ 4 ≤ (univ.filter fun v => p v = true).card) =
        univ.filter fun p : Fin r → Bool => (univ.filter fun v => p v = true).card ≤ 3 := by
      ext p; simp only [mem_filter, mem_univ, true_and]; omega
    rw [e] at hPB
    have hsplit : (univ.filter fun p : Fin r → Bool =>
        4 ≤ (univ.filter fun v => p v = true).card).card ≤ G.card + 1 := by
      have : (univ.filter fun p : Fin r → Bool =>
          4 ≤ (univ.filter fun v => p v = true).card) ⊆ insert (fun _ => true) G := by
        intro p hp
        by_cases h1 : p = fun _ => true
        · exact mem_insert.2 (Or.inl h1)
        · exact mem_insert_of_mem (mem_filter.2 ⟨mem_univ _, (mem_filter.1 hp).2, h1⟩)
      exact (card_le_card this).trans (card_insert_le _ _)
    omega
  refine ⟨fun j => (G.equivFin.symm (Fin.castLE hG j)).1, ?_, fun j => ?_, fun j => ?_⟩
  · intro i j h
    have := Subtype.ext h
    have := G.equivFin.symm.injective this
    exact Fin.castLE_injective hG this
  · exact (mem_filter.1 (G.equivFin.symm (Fin.castLE hG j)).2).2.1
  · exact (mem_filter.1 (G.equivFin.symm (Fin.castLE hG j)).2).2.2

end Modal
