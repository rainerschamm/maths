import Maths.Statements.S219
import Maths.Random.S225Simple

/-!
# S225(c): the executable checker of the certificate, proved correct (no `native_decide` here)

Types are those of `Maths/Random/S236Types.lean`; the criterion `s219Crit` of Proposition 219(b).

* `s225E0`: an explicit list of 3-types with one variable. `s225_mem_E0`: every 3-type `τ` that a
  frame with a central point realises (`s219Crit τ`, by S219(b)) and whose point has colour `0`
  (`τ.1 = false`) is in it. (Every realised type has colour `0` or its exchange has; the list is
  the enumeration of Proposition 219(b): `σ_x`, then `T ⊆ {σ : t_x ∈ S_σ ⊆ Π, (c_σ, col S_σ) ∈ Π}`
  with `σ_x ∈ T`, then condition (4).)
* `s225Kernel` (the two kernel types of the book and their exchanges) and `s225Complete` (the two
  complete types); `s225Exc τ`: `τ` is one of these six.
* Frames of the family `T_k` of Theorem 175(d) are coded by numbers: points `0, …, m`, `0` the
  central point `x`; a non-central point `i` sees `j` (`1 ≤ j ≤ i`, `j = i` the loop) iff bit
  `i(i-1)/2 + j - 1` of `code` is set; no non-central point sees a later one; the colour of `i` is
  bit `i` of `c` (`s225Rb`, `s225Frame`, `s225Col`).
* `s225ChainOK m code`: point `1` has no loop (so points `0, 1` form `K₂`), and every later point
  `k` misses some earlier non-central point (`O ≠ ∅`) and is not a twin of an earlier non-central
  point (in the frame on `0, …, k`). `s225_chain_simple`: such a frame is simple (Theorem 175(b),
  `s225_ext_simple`, by induction; Theorem 175(d)).
* `s225Check τ l`: `τ` is exceptional, or `l = [m, c, r, code]` codes a frame with `m ≥ 6`
  non-central points that passes `s225ChainOK`, with `1 ≤ r ≤ m`, whose 3-type at `r` (computed by
  `s206ctp`) is `τ`. `s225_check_spec`: then `τ` is exceptional or it is realised at a non-central
  point of a simple frame on `Fin k`, `k ≥ 7` (6 non-central points), with a central point.

Verified, no `sorry`, no `native_decide`.
-/

namespace Modal.S225

open Modal Modal.S236 Modal.S206 Modal.S219 Finset

/-! ## The enumeration -/

/-- The eight 1-types. -/
def s225AllT1 : List T1 :=
  [(false, ∅), (false, {false}), (false, {true}), (false, {false, true}),
   (true, ∅), (true, {false}), (true, {true}), (true, {false, true})]

lemma s225_mem_allT1 : ∀ t : T1, t ∈ s225AllT1 := by decide

/-- The 512 2-types. -/
def s225AllT2 : List T2 :=
  [false, true].flatMap fun c => s225AllT1.sublists.map fun l => (c, l.toFinset)

lemma s225_mem_allT2 (σ : T2) : σ ∈ s225AllT2 := by
  obtain ⟨c, S⟩ := σ
  simp only [s225AllT2, List.mem_flatMap, List.mem_map, List.mem_sublists]
  refine ⟨c, by cases c <;> simp, s225AllT1.filter (fun t => decide (t ∈ S)),
    List.filter_sublist, ?_⟩
  congr 1
  ext t
  simp [s225_mem_allT1]

/-- The candidates for the 2-types of `T`, given `σ_x` (condition (3) of Proposition 219(b)). -/
def s225Cand (σx : T2) : List T2 :=
  s225AllT2.filter fun σ => decide (t1of σx ∈ σ.2 ∧ σ.2 ⊆ σx.2 ∧ t1of σ ∈ σx.2)

/-- The 3-types `(0, T)` satisfying the criterion of Proposition 219(b) (with repetitions). -/
def s225E0 : List T3 :=
  s225AllT2.flatMap fun σx =>
    if s206PiCond σx.1 σx.2 then
      (s225Cand σx).sublists.filterMap fun l =>
        if σx ∈ l.toFinset ∧ t1of ((false, l.toFinset) : T3) ∈ σx.2 then
          some ((false, l.toFinset) : T3) else none
    else []

/-- **Every realised 3-type of colour 0 is in `s225E0`.** -/
theorem s225_mem_E0 {τ : T3} (h : s219Crit τ) (h0 : τ.1 = false) : τ ∈ s225E0 := by
  obtain ⟨c, T⟩ := τ
  simp only at h0
  subst h0
  obtain ⟨σx, hσx, hpi, h3, h4⟩ := h
  simp only [s225E0, List.mem_flatMap]
  refine ⟨σx, s225_mem_allT2 σx, ?_⟩
  rw [ite_eq_left_of_eq_true _ _ (eq_true hpi), List.mem_filterMap]
  have hT : ((s225Cand σx).filter fun σ => decide (σ ∈ T)).toFinset = T := by
    ext σ
    simp only [List.mem_toFinset, List.mem_filter, s225Cand, s225_mem_allT2, true_and,
      decide_eq_true_eq]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨h3 σ h, h⟩
  refine ⟨(s225Cand σx).filter fun σ => decide (σ ∈ T),
    List.mem_sublists.2 List.filter_sublist, ?_⟩
  rw [hT, ite_eq_left_of_eq_true _ _ (eq_true ⟨hσx, h4⟩)]

/-! ## The exceptional types -/

/-- `σ_x = (0, {g₀, d₁})`. -/
def s225σk : T2 := (false, {g0, d1})

/-- The two kernel types of the book, `(1, {σ_x})` and `(0, {σ_x, (1, {g₀})})`. -/
def s225k1 : T3 := (true, {s225σk})
def s225k2 : T3 := (false, {s225σk, (true, {g0})})

/-- The kernel types and their exchanges. -/
def s225Kernel : Finset T3 := {s225k1, s225k2, s206ex3 s225k1, s206ex3 s225k2}

/-- The two complete types `(c, {(0, {g₀, g₁}), (1, {g₀, g₁})})`. -/
def s225Complete : Finset T3 :=
  {(false, {(false, {g0, g1}), (true, {g0, g1})}), (true, {(false, {g0, g1}), (true, {g0, g1})})}

/-- Exceptional: a kernel type (or the exchange of one) or a complete type. -/
def s225Exc (τ : T3) : Bool := decide (τ ∈ s225Kernel) || decide (τ ∈ s225Complete)

/-! ## Frames coded by numbers -/

/-- The arrows: `0` sees and is seen by every point; a non-central `i` sees `j` with `1 ≤ j ≤ i`
iff bit `i(i-1)/2 + j - 1` of `code` is set; it sees no later point. -/
def s225Rb (code i j : ℕ) : Bool :=
  i == 0 || j == 0 || (decide (j ≤ i) && code.testBit (i * (i - 1) / 2 + j - 1))

/-- `w = k` is a twin of `z` in the frame on `0, …, k`. -/
def s225Twin (code k z : ℕ) : Bool :=
  ((List.range k).all fun a => a == 0 || a == z || (s225Rb code k a == s225Rb code z a)) &&
    (s225Rb code z z == (s225Rb code k z || s225Rb code k k))

/-- The new point `k` misses an earlier non-central point and is a twin of none. -/
def s225NewOK (code k : ℕ) : Bool :=
  ((List.range k).any fun a => a != 0 && !(s225Rb code k a)) &&
    (List.range k).all fun z => z == 0 || !(s225Twin code k z)

/-- The chain of one-point extensions from `K₂` (Theorem 175(d)). -/
def s225ChainOK (m code : ℕ) : Bool :=
  !(s225Rb code 1 1) && (List.range (m + 1)).all fun k => decide (k < 2) || s225NewOK code k

/-- The frame on `Fin n`. -/
def s225Frame (n code : ℕ) : Fin n → Fin n → Prop := fun i j => s225Rb code i j = true

/-- The colours. -/
def s225Col (n c : ℕ) : Fin n → Bool := fun i => c.testBit i

/-- The 3-type at `r`, computed. -/
def s225TypeAt (m c code r : ℕ) : T3 :=
  if h : r < m + 1 then
    s206ctp (fun i j : Fin (m + 1) => s225Rb code i j) (s225Col (m + 1) c)
      (s206ctp (fun i j : Fin (m + 1) => s225Rb code i j) (s225Col (m + 1) c)
        (s206ctp (fun i j : Fin (m + 1) => s225Rb code i j) (s225Col (m + 1) c)
          (s225Col (m + 1) c))) ⟨r, h⟩
  else default

/-- One entry of the certificate. -/
def s225Entry (τ : T3) (m c r code : ℕ) : Bool :=
  decide (6 ≤ m) && decide (1 ≤ r) && decide (r ≤ m) && s225ChainOK m code &&
    decide (s225TypeAt m c code r = τ)

/-- The check of a type against an entry `[m, c, r, code]`. -/
def s225Check (τ : T3) (l : List ℕ) : Bool :=
  s225Exc τ || match l with
    | [m, c, r, code] => s225Entry τ m c r code
    | _ => false

/-! ## Correctness of the checker -/

lemma s225_frame_central (n code : ℕ) (h : 0 < n) : IsCentral (s225Frame n code) ⟨0, h⟩ := by
  refine ⟨by simp [s225Frame, s225Rb], fun u => ⟨by simp [s225Frame, s225Rb], ?_⟩⟩
  simp [s225Frame, s225Rb]

/-- The frames on `0, …, m'` along a chain are simple (Theorem 175(b), (d)). -/
lemma s225_chain_simple {m code : ℕ} (hc : s225ChainOK m code = true) :
    ∀ m', 1 ≤ m' → m' ≤ m → S225Simple (s225Frame (m' + 1) code) 0 := by
  simp only [s225ChainOK, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_range,
    Bool.or_eq_true, decide_eq_true_eq] at hc
  obtain ⟨h11, hk⟩ := hc
  intro m' h1 hm
  induction m', h1 using Nat.le_induction with
  | base => exact s225_simple_two (by simp [s225Frame, h11])
  | succ m' h1 ih =>
    have hnew := (hk (m' + 1) (by omega)).resolve_left (by omega)
    simp only [s225NewOK, Bool.and_eq_true, List.any_eq_true, List.all_eq_true, List.mem_range,
      Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', bne_iff_ne, ne_eq] at hnew
    obtain ⟨⟨a, ha, ha0, hwa⟩, htw⟩ := hnew
    have := s225_ext_simple (W := Fin (m' + 2)) (W0 := Fin (m' + 1))
      (R := s225Frame (m' + 2) code) (R0 := s225Frame (m' + 1) code) (e := Fin.castSucc)
      (Fin.castSucc_injective _) (w := Fin.last (m' + 1))
      (fun u => by
        by_cases hu : u.val < m' + 1
        · exact Or.inr ⟨⟨u.val, hu⟩, Fin.ext rfl⟩
        · exact Or.inl (Fin.ext (by simp; omega)))
      (fun a => (Fin.castSucc_lt_last a).ne)
      (fun _ _ => Iff.rfl) (x0 := 0)
      (by simpa using s225_frame_central (m' + 2) code (by omega))
      (fun b hb => by
        have hb' : b.val ≠ 0 := fun h => hb (Fin.ext h)
        have := b.isLt
        simp [s225Frame, s225Rb, hb']
        omega)
      ⟨⟨a, ha⟩, fun h => ha0 (congrArg Fin.val h), by simpa [s225Frame] using hwa⟩
      (fun z hz ⟨hall, hloop⟩ => by
        have hz' : z.val ≠ 0 := fun h => hz (Fin.ext h)
        have hf : ¬ s225Twin code (m' + 1) z.val = true := by
          simpa using (htw z.val z.isLt).resolve_left hz'
        apply hf
        simp only [s225Twin, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
          beq_iff_eq]
        refine ⟨fun b hb => ?_, ?_⟩
        · by_cases hb0 : b = 0
          · exact Or.inl (Or.inl hb0)
          by_cases hbz : b = z.val
          · exact Or.inl (Or.inr hbz)
          right
          have := hall ⟨b, hb⟩ (fun h => hb0 (congrArg Fin.val h))
            (fun h => hbz (congrArg Fin.val h))
          simp only [s225Frame, Fin.val_castSucc, Fin.val_last] at this
          exact Bool.eq_iff_iff.2 this
        · simp only [s225Frame, Fin.val_castSucc, Fin.val_last] at hloop
          rw [Bool.eq_iff_iff, Bool.or_eq_true]
          exact hloop)
      (ih (by omega))
    simpa using this

/-- **Correctness of the checker**: a passing entry gives a simple frame with a central point and
at least 7 points (6 non-central) realising `τ` at a non-central point. -/
theorem s225_check_spec {τ : T3} {l : List ℕ} (h : s225Check τ l = true) :
    s225Exc τ = true ∨ ∃ (k : ℕ) (G : Fin k → Fin k → Prop) (V : ℕ → Set (Fin k)) (x r : Fin k),
      IsCentral G x ∧ S225Simple G x ∧ r ≠ x ∧ 7 ≤ k ∧ tp3 G V r = τ := by
  unfold s225Check at h
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact Or.inl h
  right
  match l, h with
  | [m, c, r, code], h =>
    simp only [s225Entry, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hm, hr1⟩, hrm⟩, hch⟩, hty⟩ := h
    refine ⟨m + 1, s225Frame (m + 1) code, s206vOf (s225Col (m + 1) c), 0, ⟨r, by omega⟩,
      s225_frame_central (m + 1) code (by omega), s225_chain_simple hch m (by omega) le_rfl,
      fun h => by have := congrArg Fin.val h; simp at this; omega, by omega, ?_⟩
    rw [s206_tp3_eq (R := s225Frame (m + 1) code) (Rb := fun i j : Fin (m + 1) => s225Rb code i j)
      (fun _ _ => Iff.rfl), ← hty,
      s225TypeAt, dite_eq_left_of_eq_true (eq_true (by omega))]

/-- The check of a list of types against a list of entries, position by position. -/
def s225ListOK (E : List T3) (D : List (List ℕ)) : Bool :=
  E.length == D.length && (E.zip D).all fun p => s225Check p.1 p.2

/-- If the lists pass, every type of `E` passes the check with some entry. -/
theorem s225_of_allOK {E : List T3} {D : List (List ℕ)} (h : s225ListOK E D = true) :
    ∀ τ ∈ E, ∃ l, s225Check τ l = true := by
  simp only [s225ListOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨hlen, hall⟩ := h
  intro τ hτ
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ
  have hi' : i < D.length := hlen ▸ hi
  refine ⟨D[i]'hi', hall (E[i]'hi, D[i]'hi') ?_⟩
  have hz : i < (E.zip D).length := by simp [List.length_zip, hi, hi']
  have := List.getElem_mem hz
  rwa [List.getElem_zip] at this

end Modal.S225
