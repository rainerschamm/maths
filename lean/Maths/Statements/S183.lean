import Maths.Statements.S182

/-!
# S183 (monograph Proposition 10.18, `prop:two-point-extensions`): the three frames without an
axiom one-point extension have simple two-point extensions

Frames by code (`s017codeFrame m c` on `Option (Fin m)`, central point `none`, `i → j` among the
non-central points iff bit `m i + j` of `c` is set). `S225Simple`: no sink and no proper
congruence (Theorem 175).

**A decision procedure for simplicity** (`s183Check m c`, proved correct in
`s183_simple_of_check`): no sink, and for every set `M ⊊ {0, …, m-1}` (as a number `< 2^m - 1`)
the coarsest refinement of the division `{x} ∪ M`, rest, computed by partition refinement with at
most `(m+1)²` rounds (`s183Iter`), is the division into single points. Correctness: a
congruence `θ` that is not the one with one block has its central block `{x} ∪ M` with `M ≠` all
points; every round keeps `θ` inside the current relation (`s183Inv`), so `θ` is the division into
single points. Relations on the `m + 1` points (`x` is index `m`) are bit patterns in a natural
number (bit `(m+1) u + v`).

**Proposition 183(a).** `S183a_29951`, `S183a_16241663`, `S183a_18841591`: the frames of the
book's table (by their codes `s183C1`, `s183C2`, `s183C3`, with `k + 2` non-central points,
computed from the lists of absent arrows) are simple, and the old frame (`s017codeFrame 4 29951`,
`s017codeFrame 5 16241663`, `s017codeFrame 5 18841591`) is their restriction to `x` and the points
listed in the last column (`s183e1`, `s183e2`, `s183e3`, injective, 0-based: the book's points
minus one). `S183a_axiom`: each is an axiom frame for every `0 < p < 1` (Theorem 175(a), via
`s197_axiom_of_rigid`). The simplicity checks are by `decide +kernel` (about 45 seconds for each
of the two frames with 7 non-central points).

**Not formalised.** Part (b), the counts at `p = 1/2` of the table, which rest on the classifier.

Verified, no `sorry`, no `native_decide`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Modal.Random Modal.S225

/-! ## The checker -/

/-- The number with bits `g i, g (i+1), …, g (i+k-1)`. -/
def s183Bits (g : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, i => Nat.bit (g i) (s183Bits g k (i + 1))

/-- The arrows of `s017codeFrame m c` on the indices `0, …, m` (`m` is `x`). -/
def s183Arr (m c u v : ℕ) : Bool := !(decide (u < m)) || !(decide (v < m)) || c.testBit (m * u + v)

/-- A relation on `0, …, m` coded by bits. -/
def s183Get (m E u v : ℕ) : Bool := E.testBit ((m + 1) * u + v)

/-- `u → v` implies `u' → v'` for some `v'` related to `v`. -/
def s183Fwd (m c E u u' : ℕ) : Bool :=
  (List.range (m + 1)).all fun v => !(s183Arr m c u v) ||
    (List.range (m + 1)).any fun v' => s183Arr m c u' v' && s183Get m E v v'

/-- One round of partition refinement. -/
def s183Step (m c E : ℕ) : ℕ :=
  s183Bits (fun i => s183Get m E (i / (m + 1)) (i % (m + 1)) &&
    s183Fwd m c E (i / (m + 1)) (i % (m + 1)) && s183Fwd m c E (i % (m + 1)) (i / (m + 1)))
    ((m + 1) * (m + 1)) 0

/-- At most `k` rounds, stopping at a fixed point. -/
def s183Iter (m c : ℕ) : ℕ → ℕ → ℕ
  | 0, E => E
  | k + 1, E => if s183Step m c E == E then E else s183Iter m c k (s183Step m c E)

/-- The division into `{x} ∪ M` and the rest. -/
def s183E0 (m M : ℕ) : ℕ :=
  s183Bits (fun i => ((i / (m + 1) == m) || M.testBit (i / (m + 1))) ==
    ((i % (m + 1) == m) || M.testBit (i % (m + 1)))) ((m + 1) * (m + 1)) 0

/-- The relation relates only equal indices. -/
def s183Discrete (m E : ℕ) : Bool :=
  (List.range (m + 1)).all fun u => (List.range (m + 1)).all fun v =>
    !(s183Get m E u v) || u == v

/-- No non-central point is a sink. -/
def s183NoSink (m c : ℕ) : Bool :=
  (List.range m).all fun v => (List.range m).any fun u => !(c.testBit (m * u + v))

/-- The check of simplicity. -/
def s183Check (m c : ℕ) : Bool :=
  s183NoSink m c && (List.range (2 ^ m - 1)).all fun M =>
    s183Discrete m (s183Iter m c ((m + 1) * (m + 1)) (s183E0 m M))

/-! ## Correctness -/

lemma s183_testBit_bits (g : ℕ → Bool) :
    ∀ k i j, (s183Bits g k i).testBit j = (decide (j < k) && g (i + j)) := by
  intro k
  induction k with
  | zero => intro i j; simp [s183Bits]
  | succ k ih =>
    intro i j
    cases j with
    | zero => simp [s183Bits]
    | succ j =>
      rw [s183Bits, Nat.testBit_bit_succ, ih]
      simp only [show i + 1 + j = i + (j + 1) by omega, Nat.add_lt_add_iff_right]

/-- The index of a point (`x` is `m`). -/
def s183Idx {m : ℕ} : Option (Fin m) → ℕ
  | none => m
  | some i => i.val

/-- The point of an index. -/
def s183Pt (m u : ℕ) : Option (Fin m) := if h : u < m then some ⟨u, h⟩ else none

lemma s183_idx_lt {m : ℕ} (a : Option (Fin m)) : s183Idx a < m + 1 := by
  rcases a with _ | a
  · simp [s183Idx]
  · simp only [s183Idx]; omega

lemma s183_pt_idx {m : ℕ} (a : Option (Fin m)) : s183Pt m (s183Idx a) = a := by
  rcases a with _ | a
  · simp [s183Pt, s183Idx]
  · simp [s183Pt, s183Idx]

lemma s183_idx_inj {m : ℕ} {a b : Option (Fin m)} (h : s183Idx a = s183Idx b) : a = b := by
  rw [← s183_pt_idx a, ← s183_pt_idx b, h]

lemma s183_arr {m c : ℕ} (a b : Option (Fin m)) :
    s017codeFrame m c a b ↔ s183Arr m c (s183Idx a) (s183Idx b) = true := by
  rcases a with _ | a <;> rcases b with _ | b <;>
    simp [s017codeFrame, s017codeB, s183Arr, s183Idx]

lemma s183_get_bits {m : ℕ} (g : ℕ → Bool) {u v : ℕ} (hu : u < m + 1) (hv : v < m + 1) :
    s183Get m (s183Bits g ((m + 1) * (m + 1)) 0) u v = g ((m + 1) * u + v) := by
  rw [s183Get, s183_testBit_bits]
  have h1 : (m + 1) * u + v < (m + 1) * (m + 1) := by nlinarith
  simp [h1]

lemma s183_div {m u v : ℕ} (hv : v < m + 1) : ((m + 1) * u + v) / (m + 1) = u := by
  rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hv, zero_add]

lemma s183_mod {m u v : ℕ} (hv : v < m + 1) : ((m + 1) * u + v) % (m + 1) = v := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]

section sound

variable {m c : ℕ} {θ : Setoid (Option (Fin m))}

/-- The invariant: `θ` lies inside the relation. -/
def s183Inv (m : ℕ) (θ : Setoid (Option (Fin m))) (E : ℕ) : Prop :=
  ∀ a b, θ a b → s183Get m E (s183Idx a) (s183Idx b) = true

lemma s183_fwd (hθ : IsCongruence (s017codeFrame m c) θ) {E : ℕ} (hE : s183Inv m θ E)
    {a b : Option (Fin m)} (hab : θ a b) : s183Fwd m c E (s183Idx a) (s183Idx b) = true := by
  simp only [s183Fwd, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    List.any_eq_true, Bool.and_eq_true]
  intro v hv
  by_cases hav : s183Arr m c (s183Idx a) v = true
  · right
    have hR : s017codeFrame m c a (s183Pt m v) := by
      rw [s183_arr]
      have : s183Idx (s183Pt m v) = v := by
        unfold s183Pt; split_ifs with h
        · rfl
        · simp [s183Idx]; omega
      rw [this]; exact hav
    obtain ⟨q, hq, hθq⟩ := hθ a b (s183Pt m v) hab hR
    refine ⟨s183Idx q, s183_idx_lt q, (s183_arr b q).1 hq, ?_⟩
    have := hE _ _ hθq
    have h' : s183Idx (s183Pt m v) = v := by
      unfold s183Pt; split_ifs with h
      · rfl
      · simp [s183Idx]; omega
    rwa [h'] at this
  · left; simpa using hav

lemma s183_inv_step (hθ : IsCongruence (s017codeFrame m c) θ) {E : ℕ} (hE : s183Inv m θ E) :
    s183Inv m θ (s183Step m c E) := by
  intro a b hab
  rw [s183Step, s183_get_bits _ (s183_idx_lt a) (s183_idx_lt b)]
  simp only [s183_div (s183_idx_lt b), s183_mod (s183_idx_lt b), Bool.and_eq_true]
  exact ⟨⟨hE a b hab, s183_fwd hθ hE hab⟩, s183_fwd hθ hE (θ.symm hab)⟩

lemma s183_inv_iter (hθ : IsCongruence (s017codeFrame m c) θ) :
    ∀ k E, s183Inv m θ E → s183Inv m θ (s183Iter m c k E) := by
  intro k
  induction k with
  | zero => intro E hE; exact hE
  | succ k ih =>
    intro E hE
    simp only [s183Iter]
    split_ifs
    · exact hE
    · exact ih _ (s183_inv_step hθ hE)

/-- **Correctness of the checker.** -/
theorem s183_simple_of_check (h : s183Check m c = true) : S225Simple (s017codeFrame m c) none := by
  classical
  simp only [s183Check, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨hsink, hall⟩ := h
  refine ⟨fun y hy => ?_, fun θ hθ => ?_⟩
  · rcases y with _ | v
    · exact absurd rfl hy
    simp only [s183NoSink, List.all_eq_true, List.mem_range, List.any_eq_true,
      Bool.not_eq_true'] at hsink
    obtain ⟨u, hu, hn⟩ := hsink v v.isLt
    refine ⟨some ⟨u, hu⟩, by simp, ?_⟩
    simp [s017codeFrame, s017codeB, hn]
  by_cases htot : ∀ a, θ a none
  · left; exact fun u v => θ.trans (htot u) (θ.symm (htot v))
  right
  push Not at htot
  obtain ⟨a0, ha0⟩ := htot
  let g : ℕ → Bool := fun j => decide (θ (s183Pt m j) none)
  let M := s183Bits g m 0
  have hMbit : ∀ j, M.testBit j = (decide (j < m) && g j) := fun j => by
    simp [M, s183_testBit_bits]
  have hM : M < 2 ^ m - 1 := by
    have hlt : M < 2 ^ m := Nat.lt_pow_two_of_testBit _ fun j hj => by
      rw [hMbit]; simp; omega
    have hne : M ≠ 2 ^ m - 1 := by
      intro heq
      rcases a0 with _ | i
      · exact ha0 (θ.refl _)
      have h1 := hMbit i
      rw [heq, Nat.testBit_two_pow_sub_one] at h1
      simp only [i.isLt, decide_true, Bool.true_and, g] at h1
      have : s183Pt m i = some i := by simp [s183Pt]
      rw [this] at h1
      exact ha0 (of_decide_eq_true h1.symm)
    omega
  have hinv0 : s183Inv m θ (s183E0 m M) := by
    intro a b hab
    rw [s183E0, s183_get_bits _ (s183_idx_lt a) (s183_idx_lt b)]
    simp only [s183_div (s183_idx_lt b), s183_mod (s183_idx_lt b)]
    have key : ∀ a : Option (Fin m), ((s183Idx a == m) || M.testBit (s183Idx a)) =
        decide (θ a none) := by
      intro a
      rcases a with _ | i
      · simp [s183Idx]
      · have hi : (i.val == m) = false := by simp; omega
        simp only [s183Idx, hi, Bool.false_or, hMbit, i.isLt, decide_true, Bool.true_and, g]
        simp [s183Pt]
    rw [key a, key b]
    simp only [beq_iff_eq, decide_eq_decide]
    exact ⟨fun h => θ.trans (θ.symm hab) h, fun h => θ.trans hab h⟩
  have hfin := s183_inv_iter hθ ((m + 1) * (m + 1)) _ hinv0
  have hd := hall M hM
  intro a b hab
  have h1 := hfin a b hab
  simp only [s183Discrete, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', beq_iff_eq] at hd
  rcases hd _ (s183_idx_lt a) _ (s183_idx_lt b) with h2 | h2
  · rw [h1] at h2; exact absurd h2 (by simp)
  · exact s183_idx_inj h2

end sound

/-! ## The three frames -/

/-- The extension of 29951 (absent arrows 11 12 13 14 15 16 23 24 26 33 35 41 45 52 61). -/
def s183C1 : ℕ := 67607639232
/-- The extension of 16241663 (absent 11 … 17 22 25 34 36 37 41 45 53 62 71). -/
def s183C2 : ℕ := 558482076333696
/-- The extension of 18841591 (absent 11 … 17 25 26 32 34 37 41 45 53 62 71). -/
def s183C3 : ℕ := 558482076821376

/-- The old points `4, 6, 2, 3` (0-based `3, 5, 1, 2`). -/
def s183e1 : Fin 4 → Fin 6 := ![3, 5, 1, 2]
/-- The old points `4, 7, 3, 6, 2`. -/
def s183e2 : Fin 5 → Fin 7 := ![3, 6, 2, 5, 1]
/-- The old points `6, 4, 7, 2, 3`. -/
def s183e3 : Fin 5 → Fin 7 := ![5, 3, 6, 1, 2]

/-- The codes are those of the lists of absent arrows (`m × m` bits, all set but the listed). -/
theorem s183_codes :
    s183C1 = 2 ^ 36 - 1 - ([(1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (2, 3), (2, 4),
      (2, 6), (3, 3), (3, 5), (4, 1), (4, 5), (5, 2), (6, 1)].map
        fun p : ℕ × ℕ => 2 ^ (6 * (p.1 - 1) + (p.2 - 1))).sum ∧
    s183C2 = 2 ^ 49 - 1 - ([(1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (2, 2),
      (2, 5), (3, 4), (3, 6), (3, 7), (4, 1), (4, 5), (5, 3), (6, 2), (7, 1)].map
        fun p : ℕ × ℕ => 2 ^ (7 * (p.1 - 1) + (p.2 - 1))).sum ∧
    s183C3 = 2 ^ 49 - 1 - ([(1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (2, 5),
      (2, 6), (3, 2), (3, 4), (3, 7), (4, 1), (4, 5), (5, 3), (6, 2), (7, 1)].map
        fun p : ℕ × ℕ => 2 ^ (7 * (p.1 - 1) + (p.2 - 1))).sum := by
  decide

set_option maxRecDepth 100000 in
theorem s183_check1 : s183Check 6 s183C1 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem s183_check2 : s183Check 7 s183C2 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem s183_check3 : s183Check 7 s183C3 = true := by decide +kernel

/-- **Proposition 183(a)** for 29951. -/
theorem S183a_29951 : S225Simple (s017codeFrame 6 s183C1) none ∧ Function.Injective s183e1 ∧
    ∀ a b, s017codeFrame 4 29951 a b ↔
      s017codeFrame 6 s183C1 (a.map s183e1) (b.map s183e1) :=
  ⟨s183_simple_of_check s183_check1, by decide, by decide +kernel⟩

/-- **Proposition 183(a)** for 16241663. -/
theorem S183a_16241663 : S225Simple (s017codeFrame 7 s183C2) none ∧ Function.Injective s183e2 ∧
    ∀ a b, s017codeFrame 5 16241663 a b ↔
      s017codeFrame 7 s183C2 (a.map s183e2) (b.map s183e2) :=
  ⟨s183_simple_of_check s183_check2, by decide, by decide +kernel⟩

/-- **Proposition 183(a)** for 18841591. -/
theorem S183a_18841591 : S225Simple (s017codeFrame 7 s183C3) none ∧ Function.Injective s183e3 ∧
    ∀ a b, s017codeFrame 5 18841591 a b ↔
      s017codeFrame 7 s183C3 (a.map s183e3) (b.map s183e3) :=
  ⟨s183_simple_of_check s183_check3, by decide, by decide +kernel⟩

/-- **Proposition 183(a)**: the three extensions are axiom frames for every `0 < p < 1`. -/
theorem S183a_axiom {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    s168Axiom p (s017codeFrame 6 s183C1) ∧ s168Axiom p (s017codeFrame 7 s183C2) ∧
      s168Axiom p (s017codeFrame 7 s183C3) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    refine s197_axiom_of_rigid hp0 hp1 (s017codeFrame_central _ _) ⟨some 0, by simp⟩
      (s182_rigid_of_simple ?_)
  · exact S183a_29951.1
  · exact S183a_16241663.1
  · exact S183a_18841591.1

end Modal
