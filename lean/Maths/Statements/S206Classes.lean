import Maths.Statements.S206

/-!
# S206(d), the computation (monograph Proposition 12.7(d)): `t` on the 772 classes

`t = (1, {(0, {g₀, g₁, d₁})})` (`s206t`); frames with `m` non-central points by code,
`s017codeFrame m c` (points `Option (Fin m)`, `none` the central point; bit `m·i + j` of `c` is
the arrow `yᵢ → yⱼ`), the coding of `CentralFrames` in `java/`.

**Statement (book).** At `p = 1/2`, `t` is realised on none of the 772 classes of frames with one
to five non-central points that are not absent (a computation over the classification of
chapter 7).

**Formal statement.** `s206cClasses` is an explicit list of 772 pairs `(m, c)`, `1 ≤ m ≤ 5`
(`s206c_length`; 1, 3, 12, 78 and 678 codes for `m = 1, …, 5`). `S206d_classes`: for every
`(m, c)` in the list, every valuation `V` and every point `w`, `tp₃(w) ≠ t` on
`s017codeFrame m c`.

**What is not verified.** That the list consists exactly of the representatives (smallest codes)
of the classes that are not absent: it is the output of `CentralFrames m all` (Java, `m = 2..6`
points) filtered to the statuses that are not absence statuses (ANCHOR, JOIN, SOURCE, SEED,
MOMENT, ANCHORED, CHAIN, OSCILLATING; no ALMOST_ABSENT or OPEN occurs at these sizes), copied
here as data. Neither the presence (or oscillation) of these classes nor the absence of the
others is proved here; the statement is about the listed frames only. Since realising `t` is
invariant under isomorphism, checking one representative per class suffices for the book's claim,
given the list.

**Proof.** A Boolean checker `s206cCheck m c` with bit masks (successor sets, colourings and the
sets of points of type `g₀`, `g₁`, `d₁` as natural numbers), run over the `2^m` colourings in
which the central point has colour `0` (it is a successor of a point of type `t`, so it must),
is proved correct (`s206c_spec`: if it returns `true`, no point has type `t` under any
valuation), and evaluated on the list by `decide +kernel` in 16 parts of 50 frames
(`s206cPart0_ok`, …; kernel reduction, not `native_decide`). The file compiles in about 35 s
with a peak of about 4 GB. The checker returns `false` on `K₅ = s017codeFrame 2 1` (`s206c_K5`,
a test that it is not vacuous). As a cross-check outside Lean, a Python copy of the checker run
on all 295,128 classes with one to five non-central points finds `t` on 3, 45, 1,443 and 142,142
classes with 2 to 5 non-central points, the numbers recorded in the statement file.

Verified, no `sorry`, no `native_decide`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal.S206C

open Modal Modal.S236 Modal.S206 Finset

/-! ## Bit masks -/

/-- The mask of the `b < k` with `p b`. -/
def s206cMask (p : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if p k then s206cMask p k ||| 2 ^ k else s206cMask p k

lemma s206c_testBit_mask (p : ℕ → Bool) (k b : ℕ) :
    (s206cMask p k).testBit b = (decide (b < k) && p b) := by
  induction k with
  | zero => simp [s206cMask]
  | succ k ih =>
    by_cases hb : b = k
    · subst hb
      by_cases h : p b
      · simp [s206cMask, h, Nat.testBit_or]
      · simp [s206cMask, h, ih]
    · have e : decide (b < k + 1) = decide (b < k) := by
        simp only [decide_eq_decide]; omega
      by_cases h : p k
      · simp only [s206cMask, h, ite_true, Nat.testBit_or, ih, Nat.testBit_two_pow, e]
        simp [Ne.symm hb]
      · simp only [s206cMask, h, Bool.false_eq_true, ite_false, ih, e]

lemma s206c_mask_lt (p : ℕ → Bool) (k : ℕ) : s206cMask p k < 2 ^ k := by
  induction k with
  | zero => simp [s206cMask]
  | succ k ih =>
    have h2 : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    unfold s206cMask
    split_ifs
    · exact Nat.or_lt_two_pow (ih.trans h2) h2
    · exact ih.trans h2

lemma s206c_ne_zero_iff (x : ℕ) : x ≠ 0 ↔ ∃ i, x.testBit i = true :=
  ⟨Nat.exists_testBit_of_ne_zero, fun ⟨i, hi⟩ h => by simp [h] at hi⟩

lemma s206c_and_eq_iff (x y : ℕ) : x &&& y = x ↔ ∀ i, x.testBit i = true → y.testBit i = true := by
  constructor
  · intro h i hi
    have := congrArg (·.testBit i) h
    simp only [Nat.testBit_and, hi, Bool.true_and] at this
    exact this
  · intro h
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.testBit_and]
    cases hx : x.testBit i
    · rfl
    · simp [h i hx]

/-! ## The checker -/

/-- The successors of the point with index `a` (`0` the central point, `i + 1` for `yᵢ`). -/
def s206cS (m c a : ℕ) : ℕ :=
  if a = 0 then 2 ^ (m + 1) - 1 else 1 ||| ((c >>> (m * (a - 1)) &&& (2 ^ m - 1)) <<< 1)

/-- The point with index `a` sees a point of colour `1` (`v` the mask of colour 1). -/
def s206cSees1 (m c v a : ℕ) : Bool := s206cS m c a &&& v != 0
/-- The point with index `a` sees a point of colour `0`. -/
def s206cSees0 (m c v a : ℕ) : Bool := s206cS m c a &&& (2 ^ (m + 1) - 1 ^^^ v) != 0

/-- Some point has type `t` under the colouring `v`. -/
def s206cTAny (m c v : ℕ) : Bool :=
  let S := s206cS m c
  let co := 2 ^ (m + 1) - 1 ^^^ v
  let G := s206cMask (fun a => s206cSees0 m c v a && s206cSees1 m c v a) (m + 1)
  let D := s206cMask (fun a => v.testBit a && s206cSees0 m c v a && !s206cSees1 m c v a) (m + 1)
  let G2 := s206cMask (fun w => !v.testBit w && (S w &&& (G ||| D) == S w) &&
    (S w &&& G &&& co != 0) && (S w &&& G &&& v != 0) && (S w &&& D != 0)) (m + 1)
  (List.range (m + 1)).any fun u => v.testBit u && S u != 0 && (S u &&& G2 == S u)

/-- No colouring with the central point of colour `0` gives a point of type `t` (the central
point is a successor of a point of type `t`, so it has colour `0`). -/
def s206cCheck (m c : ℕ) : Bool :=
  (List.range (2 ^ m)).all fun v => !s206cTAny m c (2 * v)

/-! ## Correctness -/

/-- The index of a point. -/
def s206cIdx {m : ℕ} : Option (Fin m) → ℕ
  | none => 0
  | some i => i.val + 1

lemma s206c_idx_le {m : ℕ} (a : Option (Fin m)) : s206cIdx a ≤ m := by
  cases a with
  | none => simp [s206cIdx]
  | some i => simp only [s206cIdx]; omega

lemma s206c_idx_inj {m : ℕ} {a b : Option (Fin m)} (h : s206cIdx a = s206cIdx b) : a = b := by
  cases a <;> cases b <;> simp_all [s206cIdx, Fin.ext_iff]

lemma s206c_idx_surj {m b : ℕ} (hb : b ≤ m) : ∃ a : Option (Fin m), s206cIdx a = b := by
  rcases b with _ | b
  · exact ⟨none, rfl⟩
  · exact ⟨some ⟨b, by omega⟩, rfl⟩

lemma s206c_S_idx (m c : ℕ) (a b : Option (Fin m)) :
    (s206cS m c (s206cIdx a)).testBit (s206cIdx b) = s017codeB m c a b := by
  cases a with
  | none =>
      cases b with
      | none => simp [s206cIdx, s206cS, s017codeB]
      | some j => simp [s206cIdx, s206cS, s017codeB, Nat.testBit_two_pow_sub_one, j.isLt]
  | some i =>
      cases b with
      | none => simp [s206cIdx, s206cS, s017codeB]
      | some j =>
          have hj := j.isLt
          simp only [s206cIdx, s206cS, Nat.add_one_ne_zero, ite_false, Nat.testBit_or,
            Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftRight,
            Nat.testBit_two_pow_sub_one, s017codeB, Nat.add_sub_cancel]
          have e1 : decide (j.val + 1 ≥ 1) = true := by simp
          have e2 : decide (j.val < m) = true := by simp [hj]
          have e3 : (1 : ℕ).testBit (j.val + 1) = false := by
            simp [Nat.testBit_succ]
          rw [e1, e2, e3]
          simp

lemma s206c_S_le (m c a b : ℕ) (h : (s206cS m c a).testBit b = true) : b ≤ m := by
  unfold s206cS at h
  split_ifs at h
  · simp only [Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at h; omega
  · simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftRight,
      Nat.testBit_two_pow_sub_one, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨h1, -, h2⟩
    · rcases b with _ | b
      · omega
      · simp [Nat.testBit_succ] at h
    · omega

section spec

variable {m c : ℕ} {V : ℕ → Set (Option (Fin m))}

/-- The arrows of `s017codeFrame m c` read from the masks. -/
lemma s206c_rel (a b : Option (Fin m)) :
    s017codeFrame m c a b ↔ (s206cS m c (s206cIdx a)).testBit (s206cIdx b) = true := by
  rw [s206c_S_idx]; rfl

lemma s206c_sees (v : ℕ) (hv : ∀ a : Option (Fin m), v.testBit (s206cIdx a) = col V a)
    (a : Option (Fin m)) (b : Bool) :
    (if b then s206cSees1 m c v (s206cIdx a) else s206cSees0 m c v (s206cIdx a)) = true ↔
      ∃ z, s017codeFrame m c a z ∧ col V z = b := by
  have key : ∀ x : ℕ, (∀ i, i ≤ m → ∀ z : Option (Fin m), s206cIdx z = i →
      (x.testBit i = (b == col V z))) →
      ((s206cS m c (s206cIdx a) &&& x != 0) = true ↔
        ∃ z, s017codeFrame m c a z ∧ col V z = b) := by
    intro x hx
    rw [bne_iff_ne, s206c_ne_zero_iff]
    simp only [Nat.testBit_and, Bool.and_eq_true]
    constructor
    · rintro ⟨i, h1, h2⟩
      obtain ⟨z, rfl⟩ := s206c_idx_surj (s206c_S_le m c _ _ h1)
      refine ⟨z, (s206c_rel a z).2 h1, ?_⟩
      rw [hx _ (s206c_idx_le z) z rfl] at h2
      exact (beq_iff_eq.1 h2).symm
    · rintro ⟨z, hz, hc⟩
      refine ⟨s206cIdx z, (s206c_rel a z).1 hz, ?_⟩
      rw [hx _ (s206c_idx_le z) z rfl, hc]
      simp
  cases b
  · refine key _ fun i hi z hz => ?_
    rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, ← hz, hv z]
    have : s206cIdx z < m + 1 := by rw [hz]; omega
    simp only [this, decide_true]
    cases col V z <;> rfl
  · refine key _ fun i hi z hz => ?_
    rw [← hz, hv z]
    cases col V z <;> rfl

lemma s206c_sees1 (v : ℕ) (hv : ∀ a : Option (Fin m), v.testBit (s206cIdx a) = col V a)
    (a : Option (Fin m)) :
    s206cSees1 m c v (s206cIdx a) = true ↔ ∃ z, s017codeFrame m c a z ∧ col V z = true :=
  s206c_sees v hv a true

lemma s206c_sees0 (v : ℕ) (hv : ∀ a : Option (Fin m), v.testBit (s206cIdx a) = col V a)
    (a : Option (Fin m)) :
    s206cSees0 m c v (s206cIdx a) = true ↔ ∃ z, s017codeFrame m c a z ∧ col V z = false :=
  s206c_sees v hv a false

/-- `tp₁ = g₀` or `g₁`: the point sees both colours. -/
lemma s206c_tp1_g {y : Option (Fin m)} {b : Bool}
    (h : tp1 (s017codeFrame m c) V y = (b, {false, true})) :
    (∃ z, s017codeFrame m c y z ∧ col V z = false) ∧
      (∃ z, s017codeFrame m c y z ∧ col V z = true) := by
  refine ⟨(mem_tp1 y false).1 ?_, (mem_tp1 y true).1 ?_⟩ <;> rw [h] <;> simp

lemma s206c_tp1_d {y : Option (Fin m)} (h : tp1 (s017codeFrame m c) V y = d1) :
    col V y = true ∧ (∃ z, s017codeFrame m c y z ∧ col V z = false) ∧
      ¬ ∃ z, s017codeFrame m c y z ∧ col V z = true := by
  refine ⟨?_, (mem_tp1 y false).1 ?_, fun h' => ?_⟩
  · rw [← tp1_fst (R := s017codeFrame m c), h]; rfl
  · rw [h]; simp [d1]
  · have := (mem_tp1 y true).2 h'
    rw [h] at this
    simp [d1] at this

/-- **The checker is correct.** -/
theorem s206c_spec (hc : s206cCheck m c = true) (V : ℕ → Set (Option (Fin m)))
    (w : Option (Fin m)) : tp3 (s017codeFrame m c) V w ≠ s206t := by
  classical
  intro ht
  set R := s017codeFrame m c
  let f : ℕ → Bool := fun b => decide (∃ a : Option (Fin m), s206cIdx a = b ∧ a ∈ V 0)
  set v := s206cMask f (m + 1) with hvdef
  have hv : ∀ a : Option (Fin m), v.testBit (s206cIdx a) = col V a := by
    intro a
    rw [hvdef, s206c_testBit_mask]
    have : s206cIdx a < m + 1 := Nat.lt_succ_of_le (s206c_idx_le a)
    simp only [this, decide_true, Bool.true_and, f, col]
    congr 1
    exact propext ⟨fun ⟨a', h1, h2⟩ => s206c_idx_inj h1 ▸ h2, fun h => ⟨a, rfl, h⟩⟩
  have hvlt : v < 2 ^ (m + 1) := s206c_mask_lt _ _
  -- the semantic facts
  set σt : T2 := (false, {g0, g1, d1})
  have hcolw : col V w = true := by
    have := congrArg Prod.fst ht
    exact this
  have hsucc : ∀ z, R w z → tp2 R V z = σt := by
    intro z hz
    have := (mem_tp3 w (tp2 R V z)).2 ⟨z, hz, rfl⟩
    rw [ht] at this
    exact Finset.mem_singleton.1 this
  have hex : ∃ z, R w z := by
    have : σt ∈ (tp3 R V w).2 := by rw [ht]; simp [s206t, σt]
    obtain ⟨z, hz, -⟩ := (mem_tp3 w σt).1 this
    exact ⟨z, hz⟩
  have hcx : col V (none : Option (Fin m)) = false :=
    congrArg Prod.fst (hsucc none ((s206c_rel w none).2 (by rw [s206c_S_idx]; cases w <;> rfl)))
  have hno : s206cTAny m c v = false := by
    have h0 : v.testBit 0 = false := hv none ▸ hcx
    rw [Nat.testBit_zero, decide_eq_false_iff_not] at h0
    have hv2 : v = 2 * (v / 2) := by omega
    have hlt : v / 2 < 2 ^ m := by rw [pow_succ] at hvlt; omega
    have := List.all_eq_true.1 hc (v / 2) (List.mem_range.2 hlt)
    rw [← hv2] at this
    simpa using this
  -- the masks
  set S := s206cS m c
  set G := s206cMask (fun a => s206cSees0 m c v a && s206cSees1 m c v a) (m + 1) with hG
  set D := s206cMask (fun a => v.testBit a && s206cSees0 m c v a && !s206cSees1 m c v a)
    (m + 1) with hD
  have hGb : ∀ y : Option (Fin m), (∃ b, tp1 R V y = (b, {false, true})) →
      G.testBit (s206cIdx y) = true := by
    rintro y ⟨b, hy⟩
    obtain ⟨h0, h1⟩ := s206c_tp1_g hy
    rw [hG, s206c_testBit_mask]
    simp [Nat.lt_succ_of_le (s206c_idx_le y), (s206c_sees0 v hv y).2 h0,
      (s206c_sees1 v hv y).2 h1]
  have hDb : ∀ y : Option (Fin m), tp1 R V y = d1 → D.testBit (s206cIdx y) = true := by
    intro y hy
    obtain ⟨hc1, h0, h1⟩ := s206c_tp1_d hy
    have h1' : s206cSees1 m c v (s206cIdx y) = false := by
      by_contra hh
      exact h1 ((s206c_sees1 v hv y).1 (by simpa using hh))
    rw [hD, s206c_testBit_mask]
    simp [Nat.lt_succ_of_le (s206c_idx_le y), (s206c_sees0 v hv y).2 h0, h1', hv y, hc1]
  have hco : ∀ y : Option (Fin m),
      (2 ^ (m + 1) - 1 ^^^ v).testBit (s206cIdx y) = !col V y := by
    intro y
    rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hv y]
    simp [Nat.lt_succ_of_le (s206c_idx_le y)]
  -- a successor of `w` passes the test of `G2`
  have hz2 : ∀ z, R w z → (!v.testBit (s206cIdx z) && (S (s206cIdx z) &&& (G ||| D) ==
      S (s206cIdx z)) && (S (s206cIdx z) &&& G &&& (2 ^ (m + 1) - 1 ^^^ v) != 0) &&
      (S (s206cIdx z) &&& G &&& v != 0) && (S (s206cIdx z) &&& D != 0)) = true := by
    intro z hz
    have h2 := hsucc z hz
    have hcz : col V z = false := congrArg Prod.fst h2
    have hmem : ∀ ρ, ρ ∈ (tp2 R V z).2 ↔ ρ = g0 ∨ ρ = g1 ∨ ρ = d1 := by
      intro ρ; rw [h2]; simp [σt]
    have hall : ∀ y, R z y → tp1 R V y = g0 ∨ tp1 R V y = g1 ∨ tp1 R V y = d1 :=
      fun y hy => (hmem _).1 ((mem_tp2 z _).2 ⟨y, hy, rfl⟩)
    have hfind : ∀ ρ, (ρ = g0 ∨ ρ = g1 ∨ ρ = d1) → ∃ y, R z y ∧ tp1 R V y = ρ :=
      fun ρ hρ => (mem_tp2 z ρ).1 ((hmem ρ).2 hρ)
    obtain ⟨y0, hy0, ty0⟩ := hfind g0 (Or.inl rfl)
    obtain ⟨y1, hy1, ty1⟩ := hfind g1 (Or.inr (Or.inl rfl))
    obtain ⟨y2, hy2, ty2⟩ := hfind d1 (Or.inr (Or.inr rfl))
    have hcy0 : col V y0 = false := by rw [← tp1_fst (R := R), ty0]; rfl
    have hcy1 : col V y1 = true := by rw [← tp1_fst (R := R), ty1]; rfl
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, bne_iff_ne,
      s206c_ne_zero_iff, Nat.testBit_and]
    refine ⟨⟨⟨⟨by rw [hv z, hcz], ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · refine (s206c_and_eq_iff _ _).2 fun i hi => ?_
      obtain ⟨y, rfl⟩ := s206c_idx_surj (s206c_S_le m c _ _ hi)
      have hy : R z y := (s206c_rel z y).2 hi
      rw [Nat.testBit_or, Bool.or_eq_true]
      rcases hall y hy with h | h | h
      · exact Or.inl (hGb y ⟨false, h⟩)
      · exact Or.inl (hGb y ⟨true, h⟩)
      · exact Or.inr (hDb y h)
    · refine ⟨s206cIdx y0, ?_⟩
      rw [(s206c_rel z y0).1 hy0, hGb y0 ⟨false, ty0⟩, hco y0, hcy0]
      simp
    · refine ⟨s206cIdx y1, ?_⟩
      rw [(s206c_rel z y1).1 hy1, hGb y1 ⟨true, ty1⟩, hv y1, hcy1]
      simp
    · exact ⟨s206cIdx y2, by rw [(s206c_rel z y2).1 hy2, hDb y2 ty2]; simp⟩
  -- so `s206cTAny` is true
  refine absurd hno ?_
  simp only [s206cTAny, Bool.not_eq_false, List.any_eq_true, List.mem_range]
  refine ⟨s206cIdx w, Nat.lt_succ_of_le (s206c_idx_le w), ?_⟩
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, s206c_ne_zero_iff]
  obtain ⟨z0, hz0⟩ := hex
  refine ⟨⟨by rw [hv w, hcolw], s206cIdx z0, (s206c_rel w z0).1 hz0⟩, ?_⟩
  refine (s206c_and_eq_iff _ _).2 fun i hi => ?_
  obtain ⟨z, rfl⟩ := s206c_idx_surj (s206c_S_le m c _ _ hi)
  rw [s206c_testBit_mask]
  simp only [Nat.lt_succ_of_le (s206c_idx_le z), decide_true, Bool.true_and]
  exact hz2 z ((s206c_rel w z).2 hi)

end spec

/-- The checker finds `t` on `K₅` (frame 1 with two non-central points). -/
lemma s206c_K5 : s206cCheck 2 1 = false := by decide +kernel

/-! ## The 772 classes -/

/-! The list in chunks of 50, each checked in its own declaration (this keeps the kernel's
caches, and so the memory, small). -/

/-- Part 0 of the list. -/
def s206cPart0 : List (ℕ × ℕ) := [
  (1, 1), (2, 5), (2, 11), (2, 15), (3, 91), (3, 123), (3, 215), (3, 219), (3, 221), (3, 223),
  (3, 319), (3, 347), (3, 375), (3, 381), (3, 383), (3, 511), (4, 5495), (4, 5623), (4, 6007),
  (4, 6071), (4, 6135), (4, 7671), (4, 8183), (4, 13111), (4, 13687), (4, 13815), (4, 14135),
  (4, 14139), (4, 14199), (4, 14203), (4, 14207), (4, 15159), (4, 15163), (4, 15227), (4, 15735),
  (4, 15831), (4, 15863), (4, 16183), (4, 16187), (4, 16239), (4, 16247), (4, 16251), (4, 16253),
  (4, 16255), (4, 30071), (4, 30077), (4, 30139), (4, 30167), (4, 30191), (4, 30199)]

set_option maxRecDepth 100000 in
lemma s206cPart0_ok : s206cPart0.all (fun q => s206cCheck q.1 q.2) = true := by decide +kernel

/-- Part 1 of the list. -/
def s206cPart1 : List (ℕ × ℕ) := [
  (4, 30203), (4, 30205), (4, 30207), (4, 30583), (4, 30587), (4, 30591), (4, 30639), (4, 30651),
  (4, 30653), (4, 30655), (4, 30685), (4, 30703), (4, 30719), (4, 36863), (4, 38263), (4, 38391),
  (4, 38775), (4, 38839), (4, 38843), (4, 38903), (4, 38907), (4, 40379), (4, 40439), (4, 40443),
  (4, 40445), (4, 40699), (4, 40703), (4, 40951), (4, 40955), (4, 40959), (4, 46967), (4, 46971),
  (4, 46973), (4, 46975), (4, 48503), (4, 48623), (4, 48635), (4, 48637), (4, 48639), (4, 49083),
  (4, 49087), (4, 49135), (4, 49151), (4, 65535), (5, 1359343), (5, 1359855), (5, 1376239),
  (5, 1422831), (5, 1423343), (5, 1424751)]

set_option maxRecDepth 100000 in
lemma s206cPart1_ok : s206cPart1.all (fun q => s206cCheck q.1 q.2) = true := by decide +kernel

/-- Part 2 of the list. -/
def s206cPart2 : List (ℕ × ℕ) := [
  (5, 1424879), (5, 1425135), (5, 1425263), (5, 1425391), (5, 1439215), (5, 1439727), (5, 1441135),
  (5, 1441263), (5, 1441519), (5, 1441647), (5, 1441775), (5, 1555951), (5, 1556079), (5, 1556207),
  (5, 1556463), (5, 1562607), (5, 1564399), (5, 1564527), (5, 1564655), (5, 1570799), (5, 1572847),
  (5, 1900527), (5, 1964015), (5, 1965935), (5, 1966063), (5, 2097135), (5, 3382775), (5, 3390703),
  (5, 3398895), (5, 3398903), (5, 3407087), (5, 3407095), (5, 3456495), (5, 3457007), (5, 3472879),
  (5, 3473391), (5, 3519983), (5, 3520495), (5, 3521775), (5, 3521903), (5, 3522031), (5, 3522039),
  (5, 3522043), (5, 3522047), (5, 3534331), (5, 3536367), (5, 3536879), (5, 3538159), (5, 3538287),
  (5, 3538415)]

set_option maxRecDepth 100000 in
lemma s206cPart2_ok : s206cPart2.all (fun q => s206cCheck q.1 q.2) = true := by decide +kernel

/-- Part 3 of the list. -/
def s206cPart3 : List (ℕ × ℕ) := [
  (5, 3538423), (5, 3538427), (5, 3538431), (5, 3585519), (5, 3586031), (5, 3587439), (5, 3587567),
  (5, 3587951), (5, 3588079), (5, 3595759), (5, 3596271), (5, 3601839), (5, 3601903), (5, 3602351),
  (5, 3602415), (5, 3603823), (5, 3603951), (5, 3604335), (5, 3604463), (5, 3652719), (5, 3652847),
  (5, 3653103), (5, 3653107), (5, 3653111), (5, 3653119), (5, 3657211), (5, 3659247), (5, 3659759),
  (5, 3661039), (5, 3661047), (5, 3661167), (5, 3661295), (5, 3661303), (5, 3661307), (5, 3661311),
  (5, 3665263), (5, 3665403), (5, 3667183), (5, 3667439), (5, 3667695), (5, 3667887), (5, 3667951),
  (5, 3669103), (5, 3669231), (5, 3669239), (5, 3669359), (5, 3669487), (5, 3669491), (5, 3669495),
  (5, 3669499)]

set_option maxRecDepth 100000 in
lemma s206cPart3_ok : s206cPart3.all (fun q => s206cCheck q.1 q.2) = true := by decide +kernel

/-- Part 4 of the list. -/
def s206cPart4 : List (ℕ × ℕ) := [
  (5, 3669503), (5, 3792119), (5, 3792375), (5, 3800311), (5, 3800567), (5, 3923183), (5, 3923191),
  (5, 3923447), (5, 3931375), (5, 3931383), (5, 3931639), (5, 3997167), (5, 3997679), (5, 4054263),
  (5, 4054519), (5, 4060655), (5, 4061167), (5, 4062447), (5, 4062455), (5, 4062575), (5, 4062587),
  (5, 4062703), (5, 4062711), (5, 4062715), (5, 4062719), (5, 4126191), (5, 4126703), (5, 4128111),
  (5, 4128239), (5, 4128559), (5, 4128623), (5, 4128687), (5, 4128751), (5, 4193391), (5, 4193519),
  (5, 4193527), (5, 4193759), (5, 4193775), (5, 4193779), (5, 4193783), (5, 4193789), (5, 4193791),
  (5, 7577071), (5, 7577079), (5, 7577087), (5, 7650799), (5, 7651311), (5, 7667695), (5, 7708151),
  (5, 7712111)]

set_option maxRecDepth 100000 in
lemma s206cPart4_ok : s206cPart4.all (fun q => s206cCheck q.1 q.2) = true := by decide +kernel

/-- Part 5 of the list. -/
def s206cPart5 : List (ℕ × ℕ) := [
  (5, 7712251), (5, 7714287), (5, 7714799), (5, 7716079), (5, 7716087), (5, 7716207), (5, 7716335),
  (5, 7716343), (5, 7716347), (5, 7716351), (5, 7724279), (5, 7724535), (5, 7728495), (5, 7728635),
  (5, 7730671), (5, 7731183), (5, 7732463), (5, 7732471), (5, 7732591), (5, 7732719), (5, 7732727),
  (5, 7732731), (5, 7732735), (5, 7837167), (5, 7837679), (5, 7838959), (5, 7839087), (5, 7839215),
  (5, 7839223), (5, 7839227), (5, 7839231), (5, 7839479), (5, 7839487), (5, 7843183), (5, 7843323),
  (5, 7845359), (5, 7845551), (5, 7845615), (5, 7845807), (5, 7845871), (5, 7847407), (5, 7847411),
  (5, 7847415), (5, 7847419), (5, 7847423), (5, 7847613), (5, 7847647), (5, 7847671), (5, 7847677),
  (5, 7847679)]

set_option maxRecDepth 100000 in
lemma s206cPart5_ok : s206cPart5.all (fun q => s206cCheck q.1 q.2) = true := by decide +kernel

/-- Part 6 of the list. -/
def s206cPart6 : List (ℕ × ℕ) := [
  (5, 7847869), (5, 7847903), (5, 7847935), (5, 7978223), (5, 7978231), (5, 7978487), (5, 7994607),
  (5, 7994615), (5, 7994871), (5, 8101111), (5, 8101359), (5, 8101367), (5, 8101375), (5, 8101623),
  (5, 8101631), (5, 8108023), (5, 8109559), (5, 8109791), (5, 8109815), (5, 8109819), (5, 8109821),
  (5, 8109823), (5, 8166903), (5, 8175087), (5, 8175599), (5, 8187887), (5, 8191983), (5, 8232183),
  (5, 8232439), (5, 8232443), (5, 8238575), (5, 8239087), (5, 8240367), (5, 8240375), (5, 8240495),
  (5, 8240507), (5, 8240623), (5, 8240631), (5, 8240635), (5, 8240639), (5, 8248567), (5, 8248699),
  (5, 8248823), (5, 8248827), (5, 8250863), (5, 8251375), (5, 8252783), (5, 8252795), (5, 8252911),
  (5, 8252919)]

set_option maxRecDepth 100000 in
lemma s206cPart6_ok : s206cPart6.all (fun q => s206cCheck q.1 q.2) = true := by decide +kernel

/-- Part 7 of the list. -/
def s206cPart7 : List (ℕ × ℕ) := [
  (5, 8252923), (5, 8252927), (5, 8254959), (5, 8254971), (5, 8255343), (5, 8255407), (5, 8255471),
  (5, 8256751), (5, 8256759), (5, 8256879), (5, 8256891), (5, 8256991), (5, 8257007), (5, 8257015),
  (5, 8257019), (5, 8257021), (5, 8257023), (5, 8361455), (5, 8361967), (5, 8363247), (5, 8363255),
  (5, 8363375), (5, 8363503), (5, 8363511), (5, 8363515), (5, 8363519), (5, 8363767), (5, 8363775),
  (5, 8369647), (5, 8369661), (5, 8369839), (5, 8369903), (5, 8369917), (5, 8370043), (5, 8370095),
  (5, 8370109), (5, 8370143), (5, 8370159), (5, 8370167), (5, 8370171), (5, 8370173), (5, 8370175),
  (5, 8371695), (5, 8371699), (5, 8371703), (5, 8371707), (5, 8371711), (5, 8371837), (5, 8371901),
  (5, 8371934)]

set_option maxRecDepth 100000 in
lemma s206cPart7_ok : s206cPart7.all (fun q => s206cCheck q.1 q.2) = true := by decide +kernel

/-- Part 8 of the list. -/
def s206cPart8 : List (ℕ × ℕ) := [
  (5, 8371935), (5, 8371959), (5, 8371963), (5, 8371965), (5, 8371967), (5, 8372063), (5, 8372091),
  (5, 8372093), (5, 8372095), (5, 8372157), (5, 8372191), (5, 8372223), (5, 16039407),
  (5, 16039919), (5, 16045815), (5, 16046071), (5, 16047863), (5, 16047991), (5, 16048119),
  (5, 16052207), (5, 16054263), (5, 16056303), (5, 16056311), (5, 16056315), (5, 16096495),
  (5, 16096759), (5, 16102895), (5, 16102907), (5, 16103279), (5, 16103291), (5, 16103407),
  (5, 16103419), (5, 16104815), (5, 16104943), (5, 16104951), (5, 16104955), (5, 16104959),
  (5, 16105339), (5, 16105343), (5, 16111099), (5, 16111351), (5, 16111607), (5, 16113007),
  (5, 16113019), (5, 16113143), (5, 16113147), (5, 16113271), (5, 16113399), (5, 16113403),
  (5, 16113407)]

set_option maxRecDepth 100000 in
lemma s206cPart8_ok : s206cPart8.all (fun q => s206cCheck q.1 q.2) = true := by decide +kernel

/-- Part 9 of the list. -/
def s206cPart9 : List (ℕ × ℕ) := [
  (5, 16117103), (5, 16117231), (5, 16117239), (5, 16117243), (5, 16117247), (5, 16119279),
  (5, 16119291), (5, 16119543), (5, 16119663), (5, 16119675), (5, 16119727), (5, 16119741),
  (5, 16119775), (5, 16119791), (5, 16119799), (5, 16119803), (5, 16119805), (5, 16119807),
  (5, 16121199), (5, 16121211), (5, 16121311), (5, 16121327), (5, 16121335), (5, 16121339),
  (5, 16121341), (5, 16121343), (5, 16121463), (5, 16121567), (5, 16121591), (5, 16121595),
  (5, 16121597), (5, 16121599), (5, 16121695), (5, 16121723), (5, 16121725), (5, 16121727),
  (5, 16121789), (5, 16121823), (5, 16121855), (5, 16236015), (5, 16236019), (5, 16236023),
  (5, 16236031), (5, 16236255), (5, 16236279), (5, 16236283), (5, 16236285), (5, 16236287),
  (5, 16236477), (5, 16236511)]

set_option maxRecDepth 100000 in
lemma s206cPart9_ok : s206cPart9.all (fun q => s206cCheck q.1 q.2) = true := by decide +kernel

/-- Part 10 of the list. -/
def s206cPart10 : List (ℕ × ℕ) := [
  (5, 16236543), (5, 16242423), (5, 16242555), (5, 16242655), (5, 16242679), (5, 16242683),
  (5, 16242685), (5, 16242687), (5, 16244471), (5, 16244475), (5, 16244479), (5, 16244575),
  (5, 16244603), (5, 16244605), (5, 16244607), (5, 16244669), (5, 16244703), (5, 16244735),
  (5, 16248703), (5, 16249855), (5, 16250747), (5, 16250847), (5, 16250877), (5, 16250879),
  (5, 16252927), (5, 17825791), (5, 18136559), (5, 18137071), (5, 18153455), (5, 18200047),
  (5, 18200559), (5, 18201967), (5, 18202095), (5, 18202351), (5, 18202479), (5, 18202607),
  (5, 18210551), (5, 18210807), (5, 18216431), (5, 18216943), (5, 18218351), (5, 18218479),
  (5, 18218735), (5, 18218743), (5, 18218863), (5, 18218991), (5, 18218999), (5, 18333167),
  (5, 18333295), (5, 18333423)]

set_option maxRecDepth 100000 in
lemma s206cPart10_ok : s206cPart10.all (fun q => s206cCheck q.1 q.2) = true := by decide +kernel

/-- Part 11 of the list. -/
def s206cPart11 : List (ℕ × ℕ) := [
  (5, 18333679), (5, 18339823), (5, 18341615), (5, 18341623), (5, 18341743), (5, 18341871),
  (5, 18341879), (5, 18348015), (5, 18350063), (5, 18350071), (5, 18669303), (5, 18669559),
  (5, 18677743), (5, 18677751), (5, 18734839), (5, 18735095), (5, 18741231), (5, 18741243),
  (5, 18743151), (5, 18743163), (5, 18743279), (5, 18743287), (5, 18743291), (5, 18841599),
  (5, 18874351), (5, 18874359), (5, 18874367), (5, 20297199), (5, 20297711), (5, 20298991),
  (5, 20299119), (5, 20299247), (5, 20299255), (5, 20299259), (5, 20299263), (5, 20313583),
  (5, 20314095), (5, 20315375), (5, 20315503), (5, 20315515), (5, 20315631), (5, 20315639),
  (5, 20315643), (5, 20315647), (5, 20362735), (5, 20363247), (5, 20364655), (5, 20364783),
  (5, 20365167), (5, 20365295)]

set_option maxRecDepth 100000 in
lemma s206cPart11_ok : s206cPart11.all (fun q => s206cCheck q.1 q.2) = true := by decide +kernel

/-- Part 12 of the list. -/
def s206cPart12 : List (ℕ × ℕ) := [
  (5, 20371447), (5, 20372975), (5, 20373367), (5, 20373487), (5, 20373495), (5, 20379631),
  (5, 20379639), (5, 20381679), (5, 20430063), (5, 20430319), (5, 20430323), (5, 20430327),
  (5, 20430335), (5, 20436463), (5, 20436727), (5, 20436975), (5, 20436983), (5, 20438255),
  (5, 20438263), (5, 20438383), (5, 20438511), (5, 20438519), (5, 20438523), (5, 20438527),
  (5, 20438647), (5, 20438775), (5, 20438779), (5, 20438783), (5, 20444399), (5, 20444655),
  (5, 20444911), (5, 20444919), (5, 20445039), (5, 20445167), (5, 20445175), (5, 20446447),
  (5, 20446455), (5, 20446575), (5, 20446587), (5, 20446687), (5, 20446703), (5, 20446707),
  (5, 20446711), (5, 20446715), (5, 20446717), (5, 20446719), (5, 20446839), (5, 20446843),
  (5, 20446943), (5, 20446967)]

set_option maxRecDepth 100000 in
lemma s206cPart12_ok : s206cPart12.all (fun q => s206cCheck q.1 q.2) = true := by decide +kernel

/-- Part 13 of the list. -/
def s206cPart13 : List (ℕ × ℕ) := [
  (5, 20446971), (5, 20446973), (5, 20446975), (5, 20772731), (5, 20772855), (5, 20772859),
  (5, 20774383), (5, 20774391), (5, 20774775), (5, 20774779), (5, 20774895), (5, 20774903),
  (5, 20774907), (5, 20831735), (5, 20831863), (5, 20831991), (5, 20831995), (5, 20831999),
  (5, 20837871), (5, 20837883), (5, 20838135), (5, 20838139), (5, 20838267), (5, 20838383),
  (5, 20838391), (5, 20838395), (5, 20839903), (5, 20839919), (5, 20839927), (5, 20839931),
  (5, 20839933), (5, 20839935), (5, 20840055), (5, 20840059), (5, 20840159), (5, 20840183),
  (5, 20840187), (5, 20840189), (5, 20840191), (5, 20840287), (5, 20840315), (5, 20840317),
  (5, 20840319), (5, 20873215), (5, 20903407), (5, 20903421), (5, 20903671), (5, 20903677),
  (5, 20903919), (5, 20903927)]

set_option maxRecDepth 100000 in
lemma s206cPart13_ok : s206cPart13.all (fun q => s206cCheck q.1 q.2) = true := by decide +kernel

/-- Part 14 of the list. -/
def s206cPart14 : List (ℕ × ℕ) := [
  (5, 20903933), (5, 20904703), (5, 20904959), (5, 20905455), (5, 20905463), (5, 20905469),
  (5, 20905711), (5, 20905719), (5, 20905723), (5, 20905725), (5, 20905727), (5, 20905839),
  (5, 20905847), (5, 20905851), (5, 20905853), (5, 20905943), (5, 20905949), (5, 20905951),
  (5, 20905967), (5, 20905975), (5, 20905979), (5, 20905981), (5, 20905983), (5, 20970991),
  (5, 20970995), (5, 20970999), (5, 20971005), (5, 20971007), (5, 20971127), (5, 20971231),
  (5, 20971255), (5, 20971259), (5, 20971261), (5, 20971263), (5, 20971487), (5, 20971519),
  (5, 24624623), (5, 24624631), (5, 24624635), (5, 24624639), (5, 24624891), (5, 24624895),
  (5, 24625019), (5, 24625021), (5, 24625023), (5, 24625119), (5, 24625151), (5, 25017839),
  (5, 25017847), (5, 25017853)]

set_option maxRecDepth 100000 in
lemma s206cPart14_ok : s206cPart14.all (fun q => s206cCheck q.1 q.2) = true := by decide +kernel

/-- Part 15 of the list. -/
def s206cPart15 : List (ℕ × ℕ) := [
  (5, 25017855), (5, 25032175), (5, 25032671), (5, 25032695), (5, 25032699), (5, 25032701),
  (5, 25032703), (5, 25034487), (5, 25034491), (5, 25034495), (5, 25034619), (5, 25034621),
  (5, 25034623), (5, 25034719), (5, 25034751), (5, 25157367), (5, 25157375), (5, 25157599),
  (5, 25157631), (5, 25163775), (5, 25165823), (5, 33554431)]

set_option maxRecDepth 100000 in
lemma s206cPart15_ok : s206cPart15.all (fun q => s206cCheck q.1 q.2) = true := by decide +kernel

/-- The 772 classes that are not absent, as `(m, c)`: data from `CentralFrames m all`. -/
def s206cClasses : List (ℕ × ℕ) :=
  s206cPart0 ++ s206cPart1 ++ s206cPart2 ++ s206cPart3 ++ s206cPart4 ++ s206cPart5 ++ s206cPart6 ++
    s206cPart7 ++ s206cPart8 ++ s206cPart9 ++ s206cPart10 ++ s206cPart11 ++ s206cPart12 ++
    s206cPart13 ++ s206cPart14 ++ s206cPart15

lemma s206c_length : s206cClasses.length = 772 := by decide +kernel

/-- **The check on all 772 classes.** -/
lemma s206c_all : s206cClasses.all (fun q => s206cCheck q.1 q.2) = true := by
  simp only [s206cClasses, List.all_append, s206cPart0_ok, s206cPart1_ok, s206cPart2_ok,
    s206cPart3_ok, s206cPart4_ok, s206cPart5_ok, s206cPart6_ok, s206cPart7_ok, s206cPart8_ok,
    s206cPart9_ok, s206cPart10_ok, s206cPart11_ok, s206cPart12_ok, s206cPart13_ok, s206cPart14_ok,
    s206cPart15_ok, Bool.and_self]

/-- **S206(d), the computation**: `t` is realised on none of the listed frames, under any
valuation and at any point. -/
theorem S206d_classes : ∀ q ∈ s206cClasses, ∀ (V : ℕ → Set (Option (Fin q.1))) w,
    tp3 (s017codeFrame q.1 q.2) V w ≠ s206t := fun q hq V w =>
  s206c_spec (List.all_eq_true.1 s206c_all q hq) V w

end Modal.S206C
