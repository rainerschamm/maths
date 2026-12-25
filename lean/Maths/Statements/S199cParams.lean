import Maths.Statements.S199cProb

/-!
# S199(c), the parameters (monograph Theorem 10.41(c) with Lemma 10.45(b))

The book's parameters, with `ℓ = ⌈log₂ k⌉` (`s199cL`, `Nat.clog 2 k`) in place of `log k`:
`K₀ = ℓ + 14` (`s199cK0`), `h = ⌈log₂(K₀ ℓ)⌉ + 2` (`s199cH`), `s = h + K₀` (`s199cS`). The
second-layer pattern of the special index `i` (`s199cB`) has `a 0 = 0`, `a 1 = 1` and the binary
digits of `i - h - 1` on the coordinates `2, …, h-1`.

* `s199c_master`: `180 (ℓ+14)² ℓ² (3ℓ+22) + 3ℓ + 50 ≤ 2^{ℓ-1}` for every `ℓ ≥ 38` (by induction);
  every arithmetic condition below follows from it.
* `s199c_params`: for `k ≥ 2^38`: `38 ≤ ℓ`, `2^{ℓ-1} < k ≤ 2^ℓ`, `2 ≤ h < ℓ`, `K₀ ℓ ≤ 2^{h-2}`,
  `4^h < 64 K₀² ℓ²`, `s ≤ 3ℓ`, `s ≤ k`.
* `s199cB_zero`, `s199cB_one`, `s199cB_inj`: the patterns `cvB i` have `a 0 = 0`, `a 1 = 1` and
  are distinct for `h < i < s` (as `K₀ - 1 ≤ 2^{h-2}`).

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset

/-- `ℓ = ⌈log₂ k⌉`. -/
def s199cL (k : ℕ) : ℕ := Nat.clog 2 k

/-- `K₀ = ℓ + 14`. -/
def s199cK0 (k : ℕ) : ℕ := s199cL k + 14

/-- `h = ⌈log₂(K₀ ℓ)⌉ + 2`. -/
def s199cH (k : ℕ) : ℕ := Nat.clog 2 (s199cK0 k * s199cL k) + 2

/-- `s = h + K₀`. -/
def s199cS (k : ℕ) : ℕ := s199cH k + s199cK0 k

/-- The second-layer patterns: `a 0 = 0`, `a 1 = 1`, and the binary digits of `i - h - 1`. -/
def s199cB (k : ℕ) (i : ℕ) : Fin (s199cH k) → Bool :=
  fun t => decide (t.val = 1) || (decide (2 ≤ t.val) && Nat.testBit (i - s199cH k - 1) (t.val - 2))

/-- **The master inequality**: `180 (ℓ+14)² ℓ² (3ℓ+22) + 3ℓ + 50 ≤ 2^{ℓ-1}` for `ℓ ≥ 38`. -/
lemma s199c_master {l : ℕ} (hl : 38 ≤ l) :
    180 * (l + 14) ^ 2 * l ^ 2 * (3 * l + 22) + 3 * l + 50 ≤ 2 ^ (l - 1) := by
  induction l, hl using Nat.le_induction with
  | base => norm_num
  | succ l hl ih =>
    have hstep : 180 * (l + 1 + 14) ^ 2 * (l + 1) ^ 2 * (3 * (l + 1) + 22) + 3 * (l + 1) + 50 ≤
        2 * (180 * (l + 14) ^ 2 * l ^ 2 * (3 * l + 22) + 3 * l + 50) := by
      obtain ⟨x, rfl⟩ : ∃ x, l = x + 38 := ⟨l - 38, by omega⟩
      ring_nf
      nlinarith [Nat.zero_le x, Nat.zero_le (x ^ 2), Nat.zero_le (x ^ 3), Nat.zero_le (x ^ 4),
        Nat.zero_le (x ^ 5)]
    have : 2 ^ (l + 1 - 1) = 2 * 2 ^ (l - 1) := by
      rw [show l + 1 - 1 = (l - 1) + 1 by omega, pow_succ]; ring
    rw [this]
    omega

/-- **The parameters** for `k ≥ 2^38`. -/
lemma s199c_params {k : ℕ} (hk : 2 ^ 38 ≤ k) :
    38 ≤ s199cL k ∧ 2 ^ (s199cL k - 1) < k ∧ k ≤ 2 ^ s199cL k ∧
    2 ≤ s199cH k ∧ s199cH k < s199cL k ∧ s199cK0 k * s199cL k ≤ 2 ^ (s199cH k - 2) ∧
    4 ^ s199cH k < 64 * (s199cK0 k) ^ 2 * (s199cL k) ^ 2 ∧
    s199cS k ≤ 3 * s199cL k ∧ s199cS k ≤ k := by
  set l := s199cL k with hl
  have hl38 : 38 ≤ l := by
    have := Nat.clog_mono_right 2 hk
    rwa [Nat.clog_pow 2 38 (by norm_num)] at this
  have hlow : 2 ^ (l - 1) < k := by
    have h0 : 2 ^ (Nat.clog 2 k - 1) < k := by
      simpa [Nat.pred_eq_sub_one] using Nat.pow_pred_clog_lt_self 2 (by omega : 1 < k)
    exact h0
  have hup : k ≤ 2 ^ l := Nat.le_pow_clog (by norm_num) k
  have hm := s199c_master hl38
  set K0 := s199cK0 k with hK0
  have hK0l : K0 = l + 14 := rfl
  set c := Nat.clog 2 (K0 * l) with hc
  have hH : s199cH k = c + 2 := rfl
  have hx : 1 < K0 * l := by rw [hK0l]; nlinarith
  have hc1 : K0 * l ≤ 2 ^ c := Nat.le_pow_clog (by norm_num) _
  have hc2 : 2 ^ (c - 1) < K0 * l := by
    have := Nat.pow_pred_clog_lt_self 2 hx
    simpa [Nat.pred_eq_sub_one] using this
  have hcpos : 1 ≤ c := by
    by_contra h0
    push Not at h0
    have : c = 0 := by omega
    rw [this] at hc1; omega
  have h2c : 2 ^ c < 2 * (K0 * l) := by
    rw [show c = (c - 1) + 1 by omega, pow_succ]; omega
  -- `2^h < 8 K₀ ℓ`
  have h2h : 2 ^ (c + 2) < 8 * (K0 * l) := by rw [pow_add]; norm_num; omega
  -- `8 K₀ ℓ ≤ 2^ℓ`, so `h < ℓ`
  have h8 : 8 * (K0 * l) < 2 ^ l := by
    have : 8 * ((l + 14) * l) ≤ 180 * (l + 14) ^ 2 * l ^ 2 * (3 * l + 22) := by
      have h1 : 1 ≤ (l + 14) * l * (3 * l + 22) := by
        have : 0 < (l + 14) * l * (3 * l + 22) := by positivity
        omega
      nlinarith
    have h2 : 2 ^ (l - 1) ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [hK0l]; omega
  have hhl : c + 2 < l := by
    have := lt_trans h2h h8
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 this
  refine ⟨hl38, hlow, hup, by rw [hH]; omega, by rw [hH]; exact hhl, ?_, ?_, ?_, ?_⟩
  · rw [hH, show c + 2 - 2 = c by omega]; exact hc1
  · rw [hH, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul,
      show 2 * (c + 2) = (c + 2) + (c + 2) by ring, pow_add]
    calc 2 ^ (c + 2) * 2 ^ (c + 2) < (8 * (K0 * l)) * (8 * (K0 * l)) :=
          Nat.mul_lt_mul'' h2h h2h
      _ = 64 * K0 ^ 2 * l ^ 2 := by ring
  · show s199cH k + K0 ≤ 3 * l
    rw [hH, hK0l]; omega
  · show s199cH k + K0 ≤ k
    have : 3 * l + 50 ≤ 2 ^ (l - 1) := by omega
    rw [hH, hK0l]; omega

lemma s199cB_zero (k : ℕ) (hh : 2 ≤ s199cH k) (i : ℕ) : s199cB k i ⟨0, by omega⟩ = false := by
  simp [s199cB]

lemma s199cB_one (k : ℕ) (hh : 2 ≤ s199cH k) (i : ℕ) : s199cB k i ⟨1, by omega⟩ = true := by
  simp [s199cB]

/-- The second-layer patterns are distinct. -/
lemma s199cB_inj {k : ℕ} (hk : 2 ^ 38 ≤ k) :
    ∀ i ∈ Ico (s199cH k + 1) (s199cS k), ∀ i' ∈ Ico (s199cH k + 1) (s199cS k),
      s199cB k i = s199cB k i' → i = i' := by
  obtain ⟨-, -, -, hh2, -, hK, -, -, -⟩ := s199c_params hk
  intro i hi i' hi' heq
  have hi1 := mem_Ico.1 hi
  have hi2 := mem_Ico.1 hi'
  set H := s199cH k
  have hS : s199cS k = H + s199cK0 k := rfl
  have hl : 1 ≤ s199cL k := by
    have := (s199c_params hk).1; omega
  have hK1 : s199cK0 k ≤ 2 ^ (H - 2) := le_trans (Nat.le_mul_of_pos_right _ hl) hK
  have ha : i - H - 1 < 2 ^ (H - 2) := by omega
  have ha' : i' - H - 1 < 2 ^ (H - 2) := by omega
  have hbits : ∀ j, Nat.testBit (i - H - 1) j = Nat.testBit (i' - H - 1) j := by
    intro j
    by_cases hj : j < H - 2
    · have := congr_fun heq ⟨j + 2, by omega⟩
      simpa [s199cB, H, show ¬ (j + 2 = 1) by omega] using this
    · push Not at hj
      rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) hj)),
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ha' (Nat.pow_le_pow_right (by norm_num) hj))]
  have := Nat.eq_of_testBit_eq hbits
  omega

end Modal
