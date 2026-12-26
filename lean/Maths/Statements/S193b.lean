import Maths.Statements.S193a
import Maths.Statements.S193Arith
import Maths.Statements.S189Bad

/-!
# S193(b) (monograph Theorem 10.35(b), `thm:gadget-log-k`): the count in `𝒲₄(𝓕, n)`

Notation of `Maths/Statements/S189Frame.lean` and `S193a.lean`: members of `𝒲(𝓕, n)` are the
maps `e : W × (V ⊕ W) → Bool`, `𝒲₄(𝓕, n)` is `s193E1`, `m = |V|`, `n = |W|`, `k = m + n`.

**Theorem 193(b).** Let `k ≥ 2^10`, `m = ⌈log₂ k⌉ + 14`, `n = k - m`, `𝓕` simple with
`|N(v)| ≥ m - 3`. Then `|𝒲₄(𝓕, n)| ≥ 2^{nk - m³/40960}`, and all but at most `2^{nk - k/8}`
frames of `𝒲₄(𝓕, n)` are simple. So at least `2^{nk - m³/40960 - 1}` frames of `𝒲(𝓕, n)` are
simple.

* `s193_card_W4`: `|𝒲₄| = (P · 2^n)^n`, `P` the number of maps `V → Bool` with at least four
  ones (the rows of the points of `W` are independent).
* `s193_W4_ge`: `|𝒲₄| ≥ 2^{nk - m³/40960}` when `2^14 n ≤ 2^m` and `m ≥ 18`.
* `s193_bad_count`: the frames of `𝒲₄` that are not simple are at most `2^{nk}` times the two
  terms of regime 1 of `s189_bad_count` with `K₁ = m`.
* `S193b_general`: the three statements for finite `V`, `W` (`W` linearly ordered) with
  `k = |V| + |W| ≥ 2^10` and `|V| = ⌈log₂ k⌉ + 14` (`Nat.clog 2 k + 14`);
  `S193b`: the book's form, `V = Fin m`, `W = Fin (k - m)`, `m = s193m k = ⌈log₂ k⌉₊ + 14`.

**Proof, and how it differs from the book's.** As in the book: a frame of `𝒲₄` that is not
simple gives, by the proof of Theorem 189(b) (`s189_bad`), a labelling of `W` by a proper
congruence; by (R2) and (E1) (`s193_meet`) no point of `W` is in the block of a gadget point, so
`|S| = m ≥ K₁` (this is (a) in the form needed here), and only regime 1 of the union bound is
used (`s189_E1_card`, `s189_wA`, `s189_wB`, `s189_sumA`, `s189_sumB`, which reorganise the
book's count by weights per point); its two terms are at most `2^{-k/8}` (`s193_regime1`).
The size of `𝒲₄`: the share of the rows with at most three ones is
`q ≤ (1 + m + m²/2 + m³/6) 2^{-m} ≤ m³/(5 · 2^m)` (the book: exactly
`(m³ + 5m + 6)/6 · 2^{-m}`), and `1 - q ≥ 2^{-2q}` (the book's `1 - q ≥ 4^{-q}`).
`m³/40960 + 1 ≤ k/8` from `m³ < 512 k`.

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Real Modal.S225

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [LinearOrder W]

open Classical in
/-- **The size of `𝒲₄`**: `(P · 2^n)^n`. -/
lemma s193_card_W4 :
    ((univ.filter fun e : W × (V ⊕ W) → Bool => s193E1 e).card : ℝ) =
      (((univ.filter fun p : V → Bool => 4 ≤ (univ.filter fun v => p v = true).card).card : ℝ) *
        2 ^ Fintype.card W) ^ Fintype.card W := by
  set P : (V ⊕ W → Bool) → Prop := fun r => 4 ≤ (univ.filter fun v => r (.inl v) = true).card
  have h1 : ((univ.filter fun e : W × (V ⊕ W) → Bool => s193E1 e).card : ℝ) =
      ∑ f : W → (V ⊕ W → Bool), ∏ w, (if P (f w) then (1 : ℝ) else 0) := by
    rw [← sum_boole]
    refine Fintype.sum_equiv (Equiv.curry W (V ⊕ W) Bool) _ _ fun e => ?_
    rw [Fintype.prod_boole]
    exact if_congr Iff.rfl rfl rfl
  rw [h1, s189_sum_prod (fun l => if P l then (1 : ℝ) else 0), sum_boole]
  congr 1
  have hc : (univ.filter P).card =
      ((univ.filter fun p : V → Bool => 4 ≤ (univ.filter fun v => p v = true).card) ×ˢ
        (univ : Finset (W → Bool))).card := by
    refine card_equiv (Equiv.sumArrowEquivProdArrow V W Bool) fun r => ?_
    simp [P, Equiv.sumArrowEquivProdArrow]
  rw [hc, card_product, card_univ, Fintype.card_fun, Fintype.card_bool]
  push_cast
  ring

/-- `m³ ≤ 2^m` for `m ≥ 10`. -/
lemma s193_cube_le2 {m : ℕ} (hm : 10 ≤ m) : m ^ 3 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h1 : 10 * (n * n) ≤ n * (n * n) := Nat.mul_le_mul_right _ hn
    have h2 : (n + 1) ^ 3 ≤ 2 * n ^ 3 := by
      have e1 : (n + 1) ^ 3 = n * (n * n) + 3 * (n * n) + 3 * n + 1 := by ring
      have e2 : 2 * n ^ 3 = n * (n * n) + n * (n * n) := by ring
      rw [e1, e2]
      nlinarith
    calc (n + 1) ^ 3 ≤ 2 * n ^ 3 := h2
      _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left _ ih
      _ = 2 ^ (n + 1) := by ring

open Classical in
/-- **`|𝒲₄| ≥ 2^{nk - m³/40960}`** when `2^14 n ≤ 2^m` and `m ≥ 18`. -/
lemma s193_W4_ge (hm18 : 18 ≤ Fintype.card V)
    (hmn : 2 ^ 14 * Fintype.card W ≤ 2 ^ Fintype.card V) :
    (2 : ℝ) ^ ((Fintype.card W : ℝ) * (Fintype.card V + Fintype.card W) -
        (Fintype.card V : ℝ) ^ 3 / 40960) ≤
      ((univ.filter fun e : W × (V ⊕ W) → Bool => s193E1 e).card : ℝ) := by
  set m := Fintype.card V
  set n := Fintype.card W
  rw [s193_card_W4]
  set P := ((univ.filter fun p : V → Bool => 4 ≤ (univ.filter fun v => p v = true).card).card
    : ℝ) with hPdef
  set B := ((univ.filter fun p : V → Bool =>
    (univ.filter fun v => p v = true).card ≤ 3).card : ℝ)
  have hPB : P + B = 2 ^ m := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (V → Bool)))
      (fun p => 4 ≤ (univ.filter fun v => p v = true).card)
    rw [card_univ, Fintype.card_fun, Fintype.card_bool] at this
    have e : (univ.filter fun p : V → Bool => ¬ 4 ≤ (univ.filter fun v => p v = true).card) =
        univ.filter fun p : V → Bool => (univ.filter fun v => p v = true).card ≤ 3 := by
      ext p; simp only [mem_filter, mem_univ, true_and]; omega
    rw [e] at this
    simp only [P, B]
    exact_mod_cast this
  have hm18' : (18 : ℝ) ≤ m := by exact_mod_cast hm18
  have hB : B ≤ (m : ℝ) ^ 3 / 5 := by
    convert (s193_le3 V).trans (s193_poly hm18') using 3
    ext p; simp
  set q : ℝ := (m : ℝ) ^ 3 / 5 / 2 ^ m with hq
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  have hq0 : 0 ≤ q := by positivity
  have hP : 2 ^ m * (1 - q) ≤ P := by
    rw [hq, mul_sub, mul_one, mul_div_cancel₀ _ h2m.ne']; linarith
  -- `2 n q ≤ m³/40960`
  have hmnr : (2 : ℝ) ^ 14 * n ≤ 2 ^ m := by exact_mod_cast hmn
  have hqn : 2 * q * n ≤ (m : ℝ) ^ 3 / 40960 := by
    rw [hq]
    have hm3 : (0 : ℝ) ≤ (m : ℝ) ^ 3 := by positivity
    rw [show 2 * ((m : ℝ) ^ 3 / 5 / 2 ^ m) * n = (m : ℝ) ^ 3 * (2 * n) / (5 * 2 ^ m) by ring,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  -- `q ≤ 1/2`
  have hq1 : q ≤ 1 / 2 := by
    have hc : ((m ^ 3 : ℕ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast s193_cube_le2 (by omega)
    push_cast at hc
    rw [hq, div_le_iff₀ h2m]
    linarith
  have hamgm := s193_amgm hq0 hq1
  have hP0 : (0 : ℝ) ≤ 2 ^ m * (1 - q) := by nlinarith
  calc (2 : ℝ) ^ ((n : ℝ) * (m + n) - (m : ℝ) ^ 3 / 40960)
      ≤ 2 ^ ((n : ℝ) * (m + n) - 2 * q * n) :=
        rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = (2 ^ m * 2 ^ (-(2 * q)) * 2 ^ n) ^ n := by
        rw [show (n : ℝ) * (m + n) - 2 * q * n = ((m : ℝ) + -(2 * q) + n) * (n : ℕ) by ring,
          rpow_mul_natCast (by norm_num), rpow_add (by norm_num), rpow_add (by norm_num),
          rpow_natCast, rpow_natCast]
    _ ≤ (P * 2 ^ n) ^ n := by
        gcongr
        calc (2 : ℝ) ^ m * 2 ^ (-(2 * q)) ≤ 2 ^ m * (1 - q) := by gcongr
          _ ≤ P := hP

open Classical in
/-- **The frames of `𝒲₄` that are not simple**: regime 1 only, with `K₁ = m`. -/
theorem s193_bad_count [Nonempty V] {RF : Option V → Option V → Prop} (hc : IsCentral RF none)
    (hs : S225Simple RF none)
    (hN : ∀ v, Fintype.card V - 3 ≤ (univ.filter fun u => ¬ RF (some v) (some u)).card)
    {c0 : ℝ} (hc0 : 0 ≤ c0) (hc1 : c0 ≤ 1) (hc4 : c0 ^ 4 = 1 / 2) :
    ((univ.filter fun e : W × (V ⊕ W) → Bool =>
        s193E1 e ∧ ¬ S225Simple (s189G RF e) none).card : ℝ) ≤
      2 ^ Fintype.card (W × (V ⊕ W)) *
        (((1 + (Fintype.card V + Fintype.card W + 2) * c0 ^ (Fintype.card V + Fintype.card W))
            ^ Fintype.card W - 1) +
          (1 / 2) ^ (Fintype.card V + Fintype.card W) *
            (1 + 1 / 8 + (Fintype.card V + Fintype.card W + 1) *
              (2 ^ 11 * (1 / 2) ^ Fintype.card V)) ^ Fintype.card W) := by
  set m := Fintype.card V
  set n := Fintype.card W
  set k := m + n
  set N := Fintype.card (W × (V ⊕ W))
  set b : ℝ := 2 ^ 11 * (1 / 2) ^ m
  set FA := (univ : Finset (W → s189Lab V W)).filter fun ℓ => 4 * s189d ℓ ≤ k
  set FB := (univ : Finset (W → s189Lab V W)).filter fun ℓ =>
    k < 4 * s189d ℓ ∧ m ≤ s189S ℓ
  set E1 := fun ℓ : W → s189Lab V W => univ.filter fun e => s189E1 RF ℓ e
  have hsub : (univ.filter fun e : W × (V ⊕ W) → Bool =>
      s193E1 e ∧ ¬ S225Simple (s189G RF e) none) ⊆ FA.biUnion E1 ∪ FB.biUnion E1 := by
    intro e he
    obtain ⟨hE, hns⟩ := (mem_filter.1 he).2
    obtain ⟨ℓ, h1, h2⟩ := s189_bad hc hs hns
    -- no mixed blocks
    have hmix : s189Mix ℓ = 0 := by
      unfold s189Mix
      rw [card_eq_zero, filter_eq_empty_iff]
      rintro w - ⟨v, hv⟩
      have hg : (fun w => s189Coarse (ℓ w)) w = some (some v) := by simp [hv, s189Coarse]
      obtain ⟨u, hvu, hwu⟩ := s193_meet hN (hE w) v
      have := (h2 w v hg).1 u hvu
      rw [hwu] at this
      exact Bool.noConfusion this
    have hS : m ≤ s189S ℓ := by have := s189_S_add_mix ℓ; omega
    by_cases hA : 4 * s189d ℓ ≤ k
    · exact mem_union_left _ (mem_biUnion.2 ⟨ℓ, by simp [FA, hA], by simp [E1, h1]⟩)
    · exact mem_union_right _ (mem_biUnion.2 ⟨ℓ,
        by simp only [FB, mem_filter, mem_univ, true_and]; exact ⟨by omega, hS⟩,
        by simp [E1, h1]⟩)
  have hcard := (card_le_card hsub).trans ((card_union_le _ _).trans
    (add_le_add card_biUnion_le card_biUnion_le))
  have hcard' : ((univ.filter fun e : W × (V ⊕ W) → Bool =>
      s193E1 e ∧ ¬ S225Simple (s189G RF e) none).card : ℝ) ≤
      ∑ ℓ ∈ FA, ((E1 ℓ).card : ℝ) + ∑ ℓ ∈ FB, ((E1 ℓ).card : ℝ) := by
    exact_mod_cast hcard
  -- regime 1, `4d ≤ k`
  have hA : ∑ ℓ ∈ FA, ((E1 ℓ).card : ℝ) ≤
      2 ^ N * ((1 + (m + n + 2) * c0 ^ k) ^ n - 1) := by
    calc ∑ ℓ ∈ FA, ((E1 ℓ).card : ℝ)
        ≤ ∑ ℓ ∈ FA, 2 ^ N * (if 1 ≤ s189d ℓ then (c0 ^ k) ^ s189d ℓ else 0) := by
          refine sum_le_sum fun ℓ hℓ => ?_
          have h4 := (mem_filter.1 hℓ).2
          by_cases hne : (E1 ℓ).Nonempty
          · obtain ⟨e, he⟩ := hne
            have he' : s189E1 RF ℓ e := (mem_filter.1 he).2
            have hd1 : 1 ≤ s189d ℓ := by
              obtain ⟨w, hw⟩ := he'.2.1
              unfold s189d
              exact card_pos.2 ⟨w, by simp [hw]⟩
            rw [ite_eq_left hd1]
            exact (s189_E1_card RF ℓ).trans (mul_le_mul_of_nonneg_left
              (s189_wA ℓ he'.1 h4 hc0 hc1 hc4) (by positivity))
          · rw [not_nonempty_iff_eq_empty.1 hne, card_empty, Nat.cast_zero]
            have : (0 : ℝ) ≤ if 1 ≤ s189d ℓ then (c0 ^ k) ^ s189d ℓ else 0 := by
              split_ifs <;> positivity
            positivity
      _ ≤ ∑ ℓ : W → s189Lab V W, 2 ^ N * (if 1 ≤ s189d ℓ then (c0 ^ k) ^ s189d ℓ else 0) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun ℓ _ _ => by
            have : (0 : ℝ) ≤ if 1 ≤ s189d ℓ then (c0 ^ k) ^ s189d ℓ else 0 := by
              split_ifs <;> positivity
            positivity
      _ = 2 ^ N * ((1 + (m + n + 2) * c0 ^ k) ^ n - 1) := by
          rw [← mul_sum, s189_sumA]
  -- regime 1, `4d > k`
  have hB : ∑ ℓ ∈ FB, ((E1 ℓ).card : ℝ) ≤
      2 ^ N * ((1 / 2) ^ k * (1 + 1 / 8 + (m + n + 1) * b) ^ n) := by
    calc ∑ ℓ ∈ FB, ((E1 ℓ).card : ℝ)
        ≤ ∑ ℓ ∈ FB, 2 ^ N * ((1 / 2) ^ k * ((1 / 8) ^ s189nr ℓ * b ^ s189na ℓ)) := by
          refine sum_le_sum fun ℓ hℓ => ?_
          obtain ⟨h4, hK⟩ := (mem_filter.1 hℓ).2
          by_cases hne : (E1 ℓ).Nonempty
          · obtain ⟨e, he⟩ := hne
            have he' : s189E1 RF ℓ e := (mem_filter.1 he).2
            refine (s189_E1_card RF ℓ).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
            have := s189_wB ℓ he'.1 h4 hK
            rw [← mul_assoc]
            exact this
          · rw [not_nonempty_iff_eq_empty.1 hne, card_empty, Nat.cast_zero]
            positivity
      _ ≤ ∑ ℓ : W → s189Lab V W, 2 ^ N * ((1 / 2) ^ k * ((1 / 8) ^ s189nr ℓ * b ^ s189na ℓ)) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun ℓ _ _ => by positivity
      _ = 2 ^ N * ((1 / 2) ^ k * (1 + 1 / 8 + (m + n + 1) * b) ^ n) := by
          rw [← mul_sum, ← mul_sum, s189_sumB]
  refine hcard'.trans ?_
  have := add_le_add hA hB
  refine this.trans (le_of_eq ?_)
  ring

open Classical in
/-- **Theorem 193(b)**, for any finite `V`, `W` with `k = |V| + |W| ≥ 2^10` and
`|V| = ⌈log₂ k⌉ + 14`: `|𝒲₄| ≥ 2^{nk - m³/40960}`, at most `2^{nk - k/8}` frames of `𝒲₄` are
not simple, and at least `2^{nk - m³/40960 - 1}` frames of `𝒲₄` (hence of `𝒲`) are simple. -/
theorem S193b_general {RF : Option V → Option V → Prop} (hc : IsCentral RF none)
    (hs : S225Simple RF none)
    (hN : ∀ v, Fintype.card V - 3 ≤ (univ.filter fun u => ¬ RF (some v) (some u)).card)
    (hk : 2 ^ 10 ≤ Fintype.card V + Fintype.card W)
    (hm : Fintype.card V = Nat.clog 2 (Fintype.card V + Fintype.card W) + 14) :
    (2 : ℝ) ^ ((Fintype.card W : ℝ) * (Fintype.card V + Fintype.card W) -
        (Fintype.card V : ℝ) ^ 3 / 40960) ≤
      ((univ.filter fun e : W × (V ⊕ W) → Bool => s193E1 e).card : ℝ) ∧
    ((univ.filter fun e : W × (V ⊕ W) → Bool =>
        s193E1 e ∧ ¬ S225Simple (s189G RF e) none).card : ℝ) ≤
      (2 : ℝ) ^ ((Fintype.card W : ℝ) * (Fintype.card V + Fintype.card W) -
        ((Fintype.card V + Fintype.card W : ℕ) : ℝ) / 8) ∧
    (2 : ℝ) ^ ((Fintype.card W : ℝ) * (Fintype.card V + Fintype.card W) -
        (Fintype.card V : ℝ) ^ 3 / 40960 - 1) ≤
      ((univ.filter fun e : W × (V ⊕ W) → Bool =>
        s193E1 e ∧ S225Simple (s189G RF e) none).card : ℝ) := by
  set m := Fintype.card V with hmdef
  set n := Fintype.card W with hndef
  set k := m + n with hkdef
  obtain ⟨h24, h14, h512, -⟩ := s193_m_props hk
  rw [← hm] at h24 h14 h512
  have : Nonempty V := by
    have : 0 < Fintype.card V := by omega
    exact Fintype.card_pos_iff.1 this
  -- the size of `𝒲₄`
  have hW4 := s193_W4_ge (V := V) (W := W) (by omega)
    (le_trans (Nat.mul_le_mul_left _ (by omega : n ≤ k)) h14)
  -- the bad frames
  have hbad := s193_bad_count (W := W) hc hs hN s189c0_nonneg s189c0_le_one s189c0_pow
  have hr := s193_regime1 (m := m) (n := n) (K1 := m) hk h14
  have hN' : Fintype.card (W × (V ⊕ W)) = n * k := by
    simp only [Fintype.card_prod, Fintype.card_sum]; rfl
  rw [hN'] at hbad
  have hbad2 : ((univ.filter fun e : W × (V ⊕ W) → Bool =>
      s193E1 e ∧ ¬ S225Simple (s189G RF e) none).card : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) * (m + n) - ((m + n : ℕ) : ℝ) / 8) := by
    refine hbad.trans ?_
    rw [show (n : ℝ) * (m + n) - ((m + n : ℕ) : ℝ) / 8 =
      ((n * k : ℕ) : ℝ) + -(((m + n : ℕ) : ℝ) / 8) by
        simp only [hkdef, Nat.cast_mul, Nat.cast_add]; ring,
      rpow_add (by norm_num), rpow_natCast]
    exact mul_le_mul_of_nonneg_left hr (by positivity)
  refine ⟨hW4, hbad2, ?_⟩
  -- the simple frames of `𝒲₄`
  have hsplit := card_filter_add_card_filter_not
    (s := univ.filter fun e : W × (V ⊕ W) → Bool => s193E1 e)
    (fun e => S225Simple (s189G RF e) none)
  rw [filter_filter, filter_filter] at hsplit
  have hsplit' : ((univ.filter fun e : W × (V ⊕ W) → Bool =>
      s193E1 e ∧ S225Simple (s189G RF e) none).card : ℝ) +
      ((univ.filter fun e : W × (V ⊕ W) → Bool =>
      s193E1 e ∧ ¬ S225Simple (s189G RF e) none).card : ℝ) =
      ((univ.filter fun e : W × (V ⊕ W) → Bool => s193E1 e).card : ℝ) := by
    exact_mod_cast hsplit
  -- `2^{X - k/8} ≤ 2^{X - m³/40960 - 1}`
  have hm3 : (m : ℝ) ^ 3 < 512 * k := by exact_mod_cast h512
  have hk1 : (1024 : ℝ) ≤ k := by exact_mod_cast hk
  set X : ℝ := (n : ℝ) * (m + n)
  have hle : (2 : ℝ) ^ (X - ((m + n : ℕ) : ℝ) / 8) ≤ 2 ^ (X - (m : ℝ) ^ 3 / 40960 - 1) := by
    refine rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have : ((m + n : ℕ) : ℝ) = k := rfl
    rw [this]
    nlinarith
  have hhalf : (2 : ℝ) ^ (X - (m : ℝ) ^ 3 / 40960) =
      2 * 2 ^ (X - (m : ℝ) ^ 3 / 40960 - 1) := by
    rw [show X - (m : ℝ) ^ 3 / 40960 = 1 + (X - (m : ℝ) ^ 3 / 40960 - 1) by ring,
      rpow_add (by norm_num), rpow_one]
    ring_nf
  linarith

/-- The size of the gadget of Theorem 193, `m = ⌈log₂ k⌉ + 14`. -/
noncomputable def s193m (k : ℕ) : ℕ := ⌈logb 2 k⌉₊ + 14

lemma s193m_eq (k : ℕ) : s193m k = Nat.clog 2 k + 14 := by
  unfold s193m
  congr 1
  exact_mod_cast natCeil_logb_natCast 2 k

open Classical in
/-- **Theorem 193(b)**, the book's form: `k ≥ 2^10`, `m = ⌈log₂ k⌉ + 14`, `n = k - m`, `𝓕`
simple with `m` non-central points and `|N(v)| ≥ m - 3`. -/
theorem S193b {k : ℕ} (hk : 2 ^ 10 ≤ k)
    {RF : Option (Fin (s193m k)) → Option (Fin (s193m k)) → Prop}
    (hc : IsCentral RF none) (hs : S225Simple RF none)
    (hN : ∀ v, s193m k - 3 ≤ (univ.filter fun u => ¬ RF (some v) (some u)).card) :
    (2 : ℝ) ^ (((k - s193m k : ℕ) : ℝ) * k - (s193m k : ℝ) ^ 3 / 40960) ≤
      ((univ.filter fun e : Fin (k - s193m k) × (Fin (s193m k) ⊕ Fin (k - s193m k)) → Bool =>
        s193E1 e).card : ℝ) ∧
    ((univ.filter fun e : Fin (k - s193m k) × (Fin (s193m k) ⊕ Fin (k - s193m k)) → Bool =>
        s193E1 e ∧ ¬ S225Simple (s189G RF e) none).card : ℝ) ≤
      (2 : ℝ) ^ (((k - s193m k : ℕ) : ℝ) * k - (k : ℝ) / 8) ∧
    (2 : ℝ) ^ (((k - s193m k : ℕ) : ℝ) * k - (s193m k : ℝ) ^ 3 / 40960 - 1) ≤
      ((univ.filter fun e : Fin (k - s193m k) × (Fin (s193m k) ⊕ Fin (k - s193m k)) → Bool =>
        S225Simple (s189G RF e) none).card : ℝ) := by
  have hmk := (s193_m_props hk).2.2.2
  rw [← s193m_eq] at hmk
  have hsum : s193m k + (k - s193m k) = k := Nat.add_sub_cancel' hmk
  have hk' : (k : ℝ) = (s193m k : ℝ) + ((k - s193m k : ℕ) : ℝ) := by
    rw [← Nat.cast_add, hsum]
  have := S193b_general (V := Fin (s193m k)) (W := Fin (k - s193m k)) hc hs
    (by simpa using hN) (by simp only [Fintype.card_fin]; omega)
    (by simp only [Fintype.card_fin]; rw [hsum, s193m_eq])
  simp only [Fintype.card_fin, hsum] at this
  obtain ⟨h1, h2, h3⟩ := this
  have hle : ((univ.filter fun e : Fin (k - s193m k) × (Fin (s193m k) ⊕ Fin (k - s193m k)) →
      Bool => s193E1 e ∧ S225Simple (s189G RF e) none).card : ℝ) ≤
      ((univ.filter fun e : Fin (k - s193m k) × (Fin (s193m k) ⊕ Fin (k - s193m k)) → Bool =>
        S225Simple (s189G RF e) none).card : ℝ) := by
    exact_mod_cast card_le_card (fun e he => by
      simp only [mem_filter, mem_univ, true_and] at he ⊢; exact he.2)
  rw [show ((k - s193m k : ℕ) : ℝ) * k = ((k - s193m k : ℕ) : ℝ) *
    (s193m k + (k - s193m k : ℕ)) by rw [hk']]
  exact ⟨h1, h2, h3.trans hle⟩

end Modal
