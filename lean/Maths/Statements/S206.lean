import Maths.Statements.S219
import Maths.Statements.S205
import Maths.Statements.S005

/-!
# S206 (monograph Proposition 12.7, `prop:global-depth-three`): one variable at depth three, the
global formulae, and the test case `t`

Letters of the 1-types as in statement 219 and the monograph (`d_c` sees only the other colour,
`e_c` only its own; statement file 206 uses the opposite letters for `d` and `e`). Types,
colours and the variable `p = var 0` as in `Maths/Random/S236Types.lean`; profiles, exchange and
the thirteen profiles in `Maths/Random/S206Prof.lean`. `𝒞`: finite frames with a central point;
`L = s097LA p`, `Λ = s203Lam p ℕ`, `κ = s205kappa 0`; `ML^r ⊕ κ` is `Derives (ML^r ∪ {κ})`.
`𝒰₁` (`s206Glob`): the Boolean combinations of `A α = □□α` with `α` of depth at most 1 in the
one variable `p`.

**Statement (book).**
* (a) Thirteen profiles occur on frames of `𝒞` (listed); a valuation on a 2-step complete frame has
  the profile `{g₀, d₁}` iff its set of points of colour 1 is a kernel.
* (b) Eleven of them occur on anchor frames, which are present for every `p`: all but `{g₀, d₁}`
  and `{g₁, d₀}`. These two occur on no frame of `𝒞_na`.
* (c) For every `p` and `φ ∈ 𝒰₁`: `φ ∈ ML^as ⟺ φ ∈ L ⟺ φ ∈ Λ ⟺ φ ∈ ML^r ⊕ κ ⟺ φ` holds for
  each of the eleven profiles; the same for `ML^d` and every `ML^as_A`.
* (d) `t = (1, {(0, {g₀, g₁, d₁})})` is realised on `K₅`, which has no kernel and is absent; `t` is
  realised on no anchor frame, under any valuation and at any point; at `p = 1/2`, `t` is
  realised on none of the 772 classes with one to five non-central points that are not absent.

**Formal statements.**
* (a) `S206a_thirteen` (any frame with a central point, finite or not), `S206a_occur` (each of the
  thirteen occurs on a frame `s017codeFrame m c`, by `decide`), `S206a_kernel`.
* (b) `S206b_anchor`: for each of the eleven an anchor frame (`IsAnchorSet`, S10) with a valuation
  of that profile, present for `0 < p < 1` (S10); the frames are those of the book (complete with
  one non-central point, frames 11, 10, 434 and 65447647004; checked by `decide`).
  `S206b_not_Cna`: on a frame of `𝒞_na` (on `Fin k`, `0 < p < 1`) no valuation has the profile
  `{g₀, d₁}` or `{g₁, d₀}`.
* (c) `S206c` (`0 < p < 1`, `φ ∈ 𝒰₁`): `φ ∈ ML^as ↔ φ ∈ L`, `φ ∈ L ↔ φ ∈ Λ`,
  `φ ∈ Λ ↔ φ ∈ ML^r ⊕ κ`, `φ ∈ ML^r ⊕ κ ↔ ∀ Q ∈ eleven, s206Holds Q φ`, `φ ∈ ML^as ↔ φ ∈ ML^d`,
  and `φ ∈ ML^as ↔ φ ∈ ML^as_A` for every infinite `A`. `s206Holds Q φ` evaluates each `□□α` as
  "`α` holds at every 1-type of `Q`" (`s206ev1`); `s206_sat_glob`: on a 2-step complete frame `φ`
  holds at a point iff it holds for the profile (so "`A α` holds at a point iff `α` holds at all
  points"). Also `s206_kappa_mem_L`: `κ ∈ L`.
* (d) `s206t`, `S206d_K5` (`t` at `y₂` of `K₅ = s017codeFrame 2 1` with `p` true at `y₁, y₂`),
  `S206d_K5_noKernel`, `S206d_K5_absent` (S5), `S206d_anchor` (no anchor frame realises `t`:
  any frame with an anchor set, without a central point or finiteness).

**Proof and differences from the book.**
* (a) The book lists the profiles by a case analysis; here every set of 1-types satisfying
  conditions (1), (2) of Proposition 219(b) is shown by `decide` to be one of the thirteen, and the
  profile of a frame with a central point satisfies them (`s206_profile_piCond`). The kernel
  equivalence is the book's argument.
* (c) The book derives `φ ∈ ML^r ⊕ κ` from three syntactic facts about `ML^r` (the disjunction of
  the `desc_Q`, the evaluation of `A α` under `desc_Q`, `κ ≡ ¬desc_{g₀,d₁}`). Here instead
  `(κ ∧ κ') → φ ∈ ML^r` is shown semantically through the finite frame property of `ML^r`
  (S097's `s097_ffp`): on a frame of `𝒞`, `κ` (resp. `κ' = κ[¬p/p]`) fails exactly when the
  profile is `{g₀, d₁}` (resp. `{g₁, d₀}`), and otherwise the profile is one of the eleven, at
  which `φ` holds. `κ' ` is a substitution instance of `κ`. For `κ ∈ L` the book cites
  Proposition 205(b); here `χ_{K₂}[p₀ := p, p₁ := ¬p] → κ ∈ ML^r` is proved semantically
  (`K₂` on `Fin 2`, absent by S3). The facts "`κ`, `κ'` and the depth-3 form of `χ_ℱ` for
  two-point frames are in `𝒰₁` up to `ML^r`-equivalence" (before the proposition) and the
  decidability of membership ("a table of eleven lines") are not formalised; `s206Holds` is a
  `Prop`-valued evaluation.
* (d) The 772-class computation at `p = 1/2` is **not verified** (it rests on the classifier).

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal.S206

open Modal Modal.S236 Modal.Random Modal.S008 Finset Filter Topology Formula

/-! ## Concrete frames by code -/

/-- Colours of `x, y₁, y₂, …` read from a list. -/
def s206cols {m : ℕ} (l : List Bool) : Option (Fin m) → Bool
  | none => l.getD 0 false
  | some i => l.getD (i.val + 1) false

lemma s206_prof (m c : ℕ) (l : List Bool) :
    s206profile (s017codeFrame m c) (s206vOf (s206cols l)) =
      univ.image (s206ctp (s017codeB m c) (s206cols l) (s206cols l)) :=
  s206_profile_eq_ctp fun _ _ => Iff.rfl

/-! ## (a) The thirteen profiles -/

section partA

variable {W : Type*} {R : W → W → Prop} {V : ℕ → Set W}

/-- **S206(a)**: on a frame with a central point every valuation has one of the thirteen
profiles. -/
theorem S206a_thirteen {x : W} (hx : IsCentral R x) : s206profile R V ∈ s206thirteen :=
  s206_profile_thirteen hx

/-- **S206(a)**: each of the thirteen profiles occurs on a frame of `𝒞` (`decide`). -/
theorem S206a_occur : ∀ Q ∈ s206thirteen, ∃ (m c : ℕ) (l : List Bool),
    s206profile (s017codeFrame m c) (s206vOf (s206cols l)) = Q := by
  intro Q hQ
  simp only [s206thirteen, List.mem_cons, List.not_mem_nil, or_false] at hQ
  rcases hQ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, 1, [false, false], by rw [s206_prof]; decide +kernel⟩
  · exact ⟨1, 1, [true, true], by rw [s206_prof]; decide +kernel⟩
  · exact ⟨1, 1, [false, true], by rw [s206_prof]; decide +kernel⟩
  · exact ⟨1, 0, [false, true], by rw [s206_prof]; decide +kernel⟩
  · exact ⟨3, 434, [false, true, false, true], by rw [s206_prof]; decide +kernel⟩
  · exact ⟨2, 11, [false, true, false], by rw [s206_prof]; decide +kernel⟩
  · exact ⟨2, 10, [false, true, false], by rw [s206_prof]; decide +kernel⟩
  · exact ⟨6, 65447647004, [false, true, false, false, false, false, true],
      by rw [s206_prof]; decide +kernel⟩
  · exact ⟨1, 0, [true, false], by rw [s206_prof]; decide +kernel⟩
  · exact ⟨3, 434, [true, false, true, false], by rw [s206_prof]; decide +kernel⟩
  · exact ⟨2, 11, [true, false, true], by rw [s206_prof]; decide +kernel⟩
  · exact ⟨2, 10, [true, false, true], by rw [s206_prof]; decide +kernel⟩
  · exact ⟨6, 65447647004, [true, false, true, true, true, true, false],
      by rw [s206_prof]; decide +kernel⟩

lemma s206_tp1_eq_d1 {u : W} : tp1 R V u = d1 ↔ u ∈ V 0 ∧ (∃ v, R u v) ∧ ∀ v, R u v → v ∉ V 0 := by
  constructor
  · intro h
    have h1 : col V u = true := by rw [← tp1_fst (R := R), h]; rfl
    have h2 : ∀ b, b ∈ (tp1 R V u).2 ↔ b = false := fun b => by rw [h]; simp [d1]
    refine ⟨col_eq_true.1 h1, ?_, fun v huv hv => ?_⟩
    · obtain ⟨v, huv, -⟩ := (mem_tp1 u false).1 ((h2 false).2 rfl)
      exact ⟨v, huv⟩
    · have := (h2 true).1 ((mem_tp1 u true).2 ⟨v, huv, col_eq_true.2 hv⟩)
      simp at this
  · rintro ⟨hu, ⟨v₀, hv₀⟩, hall⟩
    refine Prod.ext (col_eq_true.2 hu) ?_
    ext b
    rw [mem_tp1]
    simp only [d1, Finset.mem_singleton]
    constructor
    · rintro ⟨v, huv, rfl⟩
      exact col_eq_false.2 (hall v huv)
    · rintro rfl
      exact ⟨v₀, hv₀, col_eq_false.2 (hall v₀ hv₀)⟩

lemma s206_tp1_eq_g0 {u : W} :
    tp1 R V u = g0 ↔ u ∉ V 0 ∧ (∃ v, R u v ∧ v ∉ V 0) ∧ ∃ v, R u v ∧ v ∈ V 0 := by
  constructor
  · intro h
    have h1 : col V u = false := by rw [← tp1_fst (R := R), h]; rfl
    have h2 : ∀ b, b ∈ (tp1 R V u).2 := fun b => by rw [h]; cases b <;> simp [g0]
    obtain ⟨v, huv, hv⟩ := (mem_tp1 u false).1 (h2 false)
    obtain ⟨v', huv', hv'⟩ := (mem_tp1 u true).1 (h2 true)
    exact ⟨col_eq_false.1 h1, ⟨v, huv, col_eq_false.1 hv⟩, ⟨v', huv', col_eq_true.1 hv'⟩⟩
  · rintro ⟨hu, ⟨v, huv, hv⟩, ⟨v', huv', hv'⟩⟩
    refine Prod.ext (col_eq_false.2 hu) ?_
    ext b
    rw [mem_tp1]
    simp only [g0, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro _; cases b <;> simp
    · rintro (rfl | rfl)
      · exact ⟨v, huv, col_eq_false.2 hv⟩
      · exact ⟨v', huv', col_eq_true.2 hv'⟩

/-- **S206(a), the kernel profile**: on a 2-step complete frame a valuation has the profile
`{g₀, d₁}` iff its set of points of colour 1 is a kernel. -/
theorem S206a_kernel (h2 : TwoStepComplete R) :
    s206profile R V = {g0, d1} ↔ IsKernel R (V 0) := by
  have hmem : ∀ ρ, ρ ∈ s206profile R V ↔ ∃ u, tp1 R V u = ρ := s206_mem_profile
  constructor
  · intro hP
    have hall : ∀ u, tp1 R V u = g0 ∨ tp1 R V u = d1 := fun u => by
      have := s206_tp1_mem_profile (R := R) (V := V) u
      rw [hP] at this; simpa using this
    obtain ⟨u₁, hu₁⟩ := (hmem d1).1 (by rw [hP]; simp)
    refine ⟨⟨u₁, (s206_tp1_eq_d1.1 hu₁).1⟩, fun u hu v hv huv => ?_, fun u hu => ?_⟩
    · rcases hall u with h | h
      · exact (s206_tp1_eq_g0.1 h).1 hu
      · exact (s206_tp1_eq_d1.1 h).2.2 v huv hv
    · rcases hall u with h | h
      · obtain ⟨-, -, v, huv, hv⟩ := s206_tp1_eq_g0.1 h
        exact ⟨v, hv, huv⟩
      · exact absurd (s206_tp1_eq_d1.1 h).1 hu
  · rintro ⟨⟨c, hc⟩, hind, hsee⟩
    -- every point has a successor outside the kernel
    have out : ∀ u, ∃ z, R u z ∧ z ∉ V 0 := fun u => by
      obtain ⟨z, huz, hzc⟩ := h2 u c
      exact ⟨z, huz, fun hz => hind z hz c hc hzc⟩
    have htp : ∀ u, (u ∈ V 0 → tp1 R V u = d1) ∧ (u ∉ V 0 → tp1 R V u = g0) := fun u => by
      refine ⟨fun hu => s206_tp1_eq_d1.2 ⟨hu, ?_, fun v huv hv => hind u hu v hv huv⟩,
        fun hu => s206_tp1_eq_g0.2 ⟨hu, out u, ?_⟩⟩
      · obtain ⟨z, huz, -⟩ := out u; exact ⟨z, huz⟩
      · obtain ⟨v, hv, huv⟩ := hsee u hu; exact ⟨v, huv, hv⟩
    ext ρ
    rw [hmem]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨u, rfl⟩
      by_cases hu : u ∈ V 0
      · exact Or.inr ((htp u).1 hu)
      · exact Or.inl ((htp u).2 hu)
    · rintro (rfl | rfl)
      · obtain ⟨z, -, hz⟩ := out c; exact ⟨z, (htp z).2 hz⟩
      · exact ⟨c, (htp c).1 hc⟩

end partA

/-! ## (b) Eleven profiles on anchor frames -/

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
-- `decide` on `IsAnchorSet` needs a large `Decidable` instance (as in S008).
lemma s206_anc1 : IsAnchorSet (s017codeFrame 1 1) ∅ := by
  unfold IsAnchorSet; decide +kernel

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
-- `decide` on `IsAnchorSet` needs a large `Decidable` instance (as in S008).
lemma s206_anc11 : IsAnchorSet (s017codeFrame 2 11) {some 0} := by
  unfold IsAnchorSet; decide +kernel

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
-- `decide` on `IsAnchorSet` needs a large `Decidable` instance (as in S008).
lemma s206_anc10 : IsAnchorSet (s017codeFrame 2 10) {some 0} := by
  unfold IsAnchorSet; decide +kernel

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
-- `decide` on `IsAnchorSet` needs a large `Decidable` instance (as in S008).
lemma s206_anc434 : IsAnchorSet (s017codeFrame 3 434) {some 0} := by
  unfold IsAnchorSet; decide +kernel

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
-- `decide` on `IsAnchorSet` needs a large `Decidable` instance (as in S008).
lemma s206_anc6 : IsAnchorSet (s017codeFrame 6 65447647004) {some 0, some 1} := by
  unfold IsAnchorSet; decide +kernel

/-- **S206(b)**: each of the eleven profiles occurs on an anchor frame (the frames of the book),
and these frames are present for every `0 < p < 1` (S10). -/
theorem S206b_anchor {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ Q ∈ s206eleven, ∃ (m c : ℕ) (S : Finset (Option (Fin m))) (l : List Bool),
      IsAnchorSet (s017codeFrame m c) S ∧
      s206profile (s017codeFrame m c) (s206vOf (s206cols l)) = Q ∧
      Present p (s017codeFrame m c) := by
  intro Q hQ
  simp only [s206eleven, List.mem_cons, List.not_mem_nil, or_false] at hQ
  rcases hQ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, 1, ∅, [false, false], s206_anc1, by rw [s206_prof]; decide +kernel,
      S010 hp0 hp1 s206_anc1⟩
  · exact ⟨1, 1, ∅, [true, true], s206_anc1, by rw [s206_prof]; decide +kernel,
      S010 hp0 hp1 s206_anc1⟩
  · exact ⟨1, 1, ∅, [false, true], s206_anc1, by rw [s206_prof]; decide +kernel,
      S010 hp0 hp1 s206_anc1⟩
  · exact ⟨3, 434, {some 0}, [false, true, false, true], s206_anc434,
      by rw [s206_prof]; decide +kernel, S010 hp0 hp1 s206_anc434⟩
  · exact ⟨2, 11, {some 0}, [false, true, false], s206_anc11,
      by rw [s206_prof]; decide +kernel, S010 hp0 hp1 s206_anc11⟩
  · exact ⟨2, 10, {some 0}, [false, true, false], s206_anc10,
      by rw [s206_prof]; decide +kernel, S010 hp0 hp1 s206_anc10⟩
  · exact ⟨6, 65447647004, {some 0, some 1}, [false, true, false, false, false, false, true],
      s206_anc6, by rw [s206_prof]; decide +kernel, S010 hp0 hp1 s206_anc6⟩
  · exact ⟨3, 434, {some 0}, [true, false, true, false], s206_anc434,
      by rw [s206_prof]; decide +kernel, S010 hp0 hp1 s206_anc434⟩
  · exact ⟨2, 11, {some 0}, [true, false, true], s206_anc11,
      by rw [s206_prof]; decide +kernel, S010 hp0 hp1 s206_anc11⟩
  · exact ⟨2, 10, {some 0}, [true, false, true], s206_anc10,
      by rw [s206_prof]; decide +kernel, S010 hp0 hp1 s206_anc10⟩
  · exact ⟨6, 65447647004, {some 0, some 1}, [true, false, true, true, true, true, false],
      s206_anc6, by rw [s206_prof]; decide +kernel, S010 hp0 hp1 s206_anc6⟩

lemma s206_exch_kernel : ({g1, d0} : Finset T1).image s206ex1 = {g0, d1} := by decide +kernel

/-- **S206(b), last sentence**: the two kernel profiles occur on no frame of `𝒞_na`. -/
theorem S206b_not_Cna {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {k : ℕ}
    {G : Fin k → Fin k → Prop} {x : Fin k} (hx : IsCentral G x) (hna : ¬ Absent p G)
    (V : ℕ → Set (Fin k)) : s206profile G V ≠ {g0, d1} ∧ s206profile G V ≠ {g1, d0} := by
  have h2 := hx.twoStepComplete
  refine ⟨fun h => hna (S003 hp0 hp1 ((S206a_kernel h2).1 h)).1, fun h => ?_⟩
  have h' : s206profile G (s206exV V) = {g0, d1} := by
    rw [s206_profile_exV, h, s206_exch_kernel]
  exact hna (S003 hp0 hp1 ((S206a_kernel h2).1 h')).1

/-! ## (c) The global formulae -/

/-- The formula uses only the variable `0`. -/
def s206OneVar : Formula ℕ → Prop
  | .var a => a = 0
  | .falsum => True
  | .neg φ => s206OneVar φ
  | .conj φ ψ => s206OneVar φ ∧ s206OneVar ψ
  | .disj φ ψ => s206OneVar φ ∧ s206OneVar ψ
  | .imp φ ψ => s206OneVar φ ∧ s206OneVar ψ
  | .box φ => s206OneVar φ
  | .dia φ => s206OneVar φ

/-- Value of a formula of depth 0 at a colour. -/
def s206ev0 (c : Bool) : Formula ℕ → Prop
  | .var _ => c = true
  | .falsum => False
  | .neg φ => ¬ s206ev0 c φ
  | .conj φ ψ => s206ev0 c φ ∧ s206ev0 c ψ
  | .disj φ ψ => s206ev0 c φ ∨ s206ev0 c ψ
  | .imp φ ψ => s206ev0 c φ → s206ev0 c ψ
  | .box _ => True
  | .dia _ => True

/-- Value of a formula of depth at most 1 at a 1-type. -/
def s206ev1 (ρ : T1) : Formula ℕ → Prop
  | .var _ => ρ.1 = true
  | .falsum => False
  | .neg φ => ¬ s206ev1 ρ φ
  | .conj φ ψ => s206ev1 ρ φ ∧ s206ev1 ρ ψ
  | .disj φ ψ => s206ev1 ρ φ ∨ s206ev1 ρ ψ
  | .imp φ ψ => s206ev1 ρ φ → s206ev1 ρ ψ
  | .box φ => ∀ b ∈ ρ.2, s206ev0 b φ
  | .dia φ => ∃ b ∈ ρ.2, s206ev0 b φ

/-- `𝒰₁`: Boolean combinations of `□□α`, `α` of depth at most 1 in the one variable. -/
inductive s206Glob : Formula ℕ → Prop
  | A {α : Formula ℕ} : α.depth ≤ 1 → s206OneVar α → s206Glob (.box (.box α))
  | falsum : s206Glob .falsum
  | neg {φ : Formula ℕ} : s206Glob φ → s206Glob (.neg φ)
  | conj {φ ψ : Formula ℕ} : s206Glob φ → s206Glob ψ → s206Glob (.conj φ ψ)
  | disj {φ ψ : Formula ℕ} : s206Glob φ → s206Glob ψ → s206Glob (.disj φ ψ)
  | imp {φ ψ : Formula ℕ} : s206Glob φ → s206Glob ψ → s206Glob (.imp φ ψ)

/-- "`φ` holds for the profile `Q`": each `□□α` is true iff `α` holds at every 1-type of `Q`. -/
def s206Holds (Q : Finset T1) : Formula ℕ → Prop
  | .box (.box α) => ∀ ρ ∈ Q, s206ev1 ρ α
  | .falsum => False
  | .neg φ => ¬ s206Holds Q φ
  | .conj φ ψ => s206Holds Q φ ∧ s206Holds Q ψ
  | .disj φ ψ => s206Holds Q φ ∨ s206Holds Q ψ
  | .imp φ ψ => s206Holds Q φ → s206Holds Q ψ
  | _ => False

section semantics

variable {W : Type*} {R : W → W → Prop} {V : ℕ → Set W}

lemma s206_sat_ev0 : ∀ (φ : Formula ℕ) (w : W), s206OneVar φ → φ.depth = 0 →
    (Sat R V φ w ↔ s206ev0 (col V w) φ)
  | .var a, w, h1, _ => by
    simp only [s206OneVar] at h1; subst h1
    simp [s206ev0, col_eq_true]
  | .falsum, _, _, _ => by simp [s206ev0]
  | .neg φ, w, h1, h0 => by
    simp only [s206OneVar, Formula.depth] at h1 h0
    simp [s206ev0, s206_sat_ev0 φ w h1 h0]
  | .conj φ ψ, w, h1, h0 => by
    simp only [s206OneVar, Formula.depth, Nat.max_eq_zero_iff] at h1 h0
    simp [s206ev0, s206_sat_ev0 φ w h1.1 h0.1, s206_sat_ev0 ψ w h1.2 h0.2]
  | .disj φ ψ, w, h1, h0 => by
    simp only [s206OneVar, Formula.depth, Nat.max_eq_zero_iff] at h1 h0
    simp [s206ev0, s206_sat_ev0 φ w h1.1 h0.1, s206_sat_ev0 ψ w h1.2 h0.2]
  | .imp φ ψ, w, h1, h0 => by
    simp only [s206OneVar, Formula.depth, Nat.max_eq_zero_iff] at h1 h0
    simp [s206ev0, s206_sat_ev0 φ w h1.1 h0.1, s206_sat_ev0 ψ w h1.2 h0.2]
  | .box _, _, _, h0 => by simp [Formula.depth] at h0
  | .dia _, _, _, h0 => by simp [Formula.depth] at h0

lemma s206_sat_ev1 : ∀ (φ : Formula ℕ) (u : W), s206OneVar φ → φ.depth ≤ 1 →
    (Sat R V φ u ↔ s206ev1 (tp1 R V u) φ)
  | .var a, u, h1, _ => by
    simp only [s206OneVar] at h1; subst h1
    simp [s206ev1, tp1_fst, col_eq_true]
  | .falsum, _, _, _ => by simp [s206ev1]
  | .neg φ, u, h1, h0 => by
    simp only [s206OneVar, Formula.depth] at h1 h0
    simp [s206ev1, s206_sat_ev1 φ u h1 h0]
  | .conj φ ψ, u, h1, h0 => by
    simp only [s206OneVar, Formula.depth, max_le_iff] at h1 h0
    simp [s206ev1, s206_sat_ev1 φ u h1.1 h0.1, s206_sat_ev1 ψ u h1.2 h0.2]
  | .disj φ ψ, u, h1, h0 => by
    simp only [s206OneVar, Formula.depth, max_le_iff] at h1 h0
    simp [s206ev1, s206_sat_ev1 φ u h1.1 h0.1, s206_sat_ev1 ψ u h1.2 h0.2]
  | .imp φ ψ, u, h1, h0 => by
    simp only [s206OneVar, Formula.depth, max_le_iff] at h1 h0
    simp [s206ev1, s206_sat_ev1 φ u h1.1 h0.1, s206_sat_ev1 ψ u h1.2 h0.2]
  | .box φ, u, h1, h0 => by
    simp only [s206OneVar, Formula.depth] at h1 h0
    have hd : φ.depth = 0 := by omega
    simp only [sat_box, s206ev1]
    constructor
    · intro h b hb
      obtain ⟨v, huv, rfl⟩ := (mem_tp1 u b).1 hb
      exact (s206_sat_ev0 φ v h1 hd).1 (h v huv)
    · intro h v huv
      exact (s206_sat_ev0 φ v h1 hd).2 (h _ ((mem_tp1 u _).2 ⟨v, huv, rfl⟩))
  | .dia φ, u, h1, h0 => by
    simp only [s206OneVar, Formula.depth] at h1 h0
    have hd : φ.depth = 0 := by omega
    simp only [sat_dia, s206ev1]
    constructor
    · rintro ⟨v, huv, hv⟩
      exact ⟨_, (mem_tp1 u _).2 ⟨v, huv, rfl⟩, (s206_sat_ev0 φ v h1 hd).1 hv⟩
    · rintro ⟨b, hb, hev⟩
      obtain ⟨v, huv, rfl⟩ := (mem_tp1 u b).1 hb
      exact ⟨v, huv, (s206_sat_ev0 φ v h1 hd).2 hev⟩

/-- **The global formulae depend only on the profile**: on a 2-step complete frame a formula of
`𝒰₁` holds at a point iff it holds for the profile of the valuation. -/
theorem s206_sat_glob (h2 : TwoStepComplete R) {φ : Formula ℕ} (hφ : s206Glob φ) (w : W) :
    Sat R V φ w ↔ s206Holds (s206profile R V) φ := by
  induction hφ with
  | @A α hd h1 =>
    simp only [sat_box, s206Holds]
    constructor
    · intro h ρ hρ
      obtain ⟨u, rfl⟩ := (s206_mem_profile ρ).1 hρ
      obtain ⟨m, hwm, hmu⟩ := h2 w u
      exact (s206_sat_ev1 α u h1 hd).1 (h m hwm u hmu)
    · intro h m _ u _
      exact (s206_sat_ev1 α u h1 hd).2 (h _ (s206_tp1_mem_profile u))
  | falsum => simp [s206Holds]
  | neg _ ih => simp [s206Holds, ih]
  | conj _ _ ih1 ih2 => simp [s206Holds, ih1, ih2]
  | disj _ _ ih1 ih2 => simp [s206Holds, ih1, ih2]
  | imp _ _ ih1 ih2 => simp [s206Holds, ih1, ih2]

/-- `κ` fails at every point under a valuation whose `p`-points form a kernel. -/
lemma s206_kappa_false (h2 : TwoStepComplete R) (hk : IsKernel R (V 0)) (w : W) :
    ¬ Sat R V (s205kappa 0) w := by
  obtain ⟨⟨c, hc⟩, hind, hsee⟩ := hk
  have out : ∀ u, ∃ z, R u z ∧ z ∉ V 0 := fun u => by
    obtain ⟨z, huz, hzc⟩ := h2 u c
    exact ⟨z, huz, fun hz => hind z hz c hc hzc⟩
  simp only [s205kappa, sat_neg, sat_conj, sat_dia, sat_box, sat_imp, sat_var, not_not]
  refine ⟨?_, ?_, fun m _ u _ => ⟨fun hu => ⟨out u, ?_⟩, fun hu => ⟨out u, ?_⟩⟩⟩
  · obtain ⟨m, hwm, hmc⟩ := h2 w c
    exact ⟨m, hwm, c, hmc, hc⟩
  · obtain ⟨z, -, hz⟩ := out c
    obtain ⟨m, hwm, hmz⟩ := h2 w z
    exact ⟨m, hwm, z, hmz, hz⟩
  · obtain ⟨v, hv, huv⟩ := hsee u hu
    exact ⟨v, huv, hv⟩
  · exact fun v huv hvC => hind u hu v hvC huv

end semantics

/-- The substitution `p ↦ ¬p`. -/
def s206negσ : ℕ → Formula ℕ := fun a => if a = 0 then neg (var 0) else var a

/-- `κ' = κ[¬p/p]`. -/
def s206kappa' : Formula ℕ := (s205kappa 0).subst s206negσ

lemma s206_sat_kappa' {W : Type*} {R : W → W → Prop} {V : ℕ → Set W} (w : W) :
    Sat R V s206kappa' w ↔ Sat R (s206exV V) (s205kappa 0) w := by
  rw [s206kappa', sat_subst]
  have : (fun a => {u | Sat R V (s206negσ a) u}) = s206exV V := by
    funext a
    by_cases ha : a = 0
    · subst ha; ext u; simp [s206negσ, s206exV]
    · ext u; simp [s206negσ, s206exV, ha]
  rw [this]

set_option maxRecDepth 100000 in
lemma s206_thirteen_eleven : ∀ P ∈ s206thirteen, P ≠ {g0, d1} → P ≠ {g1, d0} →
    P ∈ s206eleven := by decide +kernel

/-- **(c), first step**: if `φ ∈ 𝒰₁` holds for each of the eleven profiles, then
`(κ ∧ κ') → φ ∈ ML^r`. -/
lemma s206_imp_MLr {φ : Formula ℕ} (hφ : s206Glob φ) (h11 : ∀ Q ∈ s206eleven, s206Holds Q φ) :
    imp (conj (s205kappa 0) s206kappa') φ ∈ MLr ℕ := by
  refine s097_ffp.2 fun k RF ⟨x, hx⟩ V w => ?_
  have h2 := hx.twoStepComplete
  rintro ⟨hk, hk'⟩
  have hP := s206_profile_thirteen (V := V) hx
  have hne1 : s206profile RF V ≠ {g0, d1} := fun h =>
    s206_kappa_false h2 ((S206a_kernel h2).1 h) w hk
  have hne2 : s206profile RF V ≠ {g1, d0} := fun h => by
    have h' : s206profile RF (s206exV V) = {g0, d1} := by
      rw [s206_profile_exV, h, s206_exch_kernel]
    exact s206_kappa_false h2 ((S206a_kernel h2).1 h') w ((s206_sat_kappa' w).1 hk')
  exact (s206_sat_glob h2 hφ w).2 (h11 _ (s206_thirteen_eleven _ hP hne1 hne2))

/-! ### `κ ∈ L` -/

/-- `K₂` on `Fin 2`: the central point `1` and the point `0` without a loop. -/
def s206K2 : Fin 2 → Fin 2 → Prop := fun i j => i = 1 ∨ j = 1

lemma s206_K2_central : IsCentral s206K2 1 := ⟨Or.inl rfl, fun _ => ⟨Or.inl rfl, Or.inr rfl⟩⟩

lemma s206_K2_absent {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : Absent p s206K2 := by
  refine (S003 hp0 hp1 (C := {0}) ⟨⟨0, rfl⟩, ?_, ?_⟩).1
  · intro u hu v hv h
    simp only [Set.mem_singleton_iff] at hu hv
    subst hu hv
    simp [s206K2] at h
  · intro u hu
    refine ⟨0, rfl, Or.inl ?_⟩
    simp only [Set.mem_singleton_iff] at hu
    omega

/-- The substitution `p₀ ↦ p`, `p₁ ↦ ¬p`. -/
def s206σK : ℕ → Formula ℕ := fun a => if a = 1 then neg (var 0) else var a

/-- `χ_{K₂}[p₀ := p, p₁ := ¬p] → κ ∈ ML^r`. -/
lemma s206_chiK2_imp_kappa : imp ((chiNat s206K2).subst s206σK) (s205kappa 0) ∈ MLr ℕ := by
  refine s097_ffp.2 fun k RF ⟨x, hx⟩ V w => ?_
  have h2 := hx.twoStepComplete
  intro hχ
  by_contra hκ
  simp only [s205kappa, sat_neg, sat_conj, sat_dia, sat_box, sat_imp, sat_var, not_not] at hκ
  obtain ⟨⟨m1, -, c1, -, hc1⟩, ⟨m2, -, c0, -, hc0⟩, hB⟩ := hκ
  have hB' : ∀ u, (u ∉ V 0 → (∃ v, RF u v ∧ v ∉ V 0) ∧ ∃ v, RF u v ∧ v ∈ V 0) ∧
      (u ∈ V 0 → (∃ v, RF u v ∧ v ∉ V 0) ∧ ∀ v, RF u v → v ∉ V 0) := fun u => by
    obtain ⟨m, hwm, hmu⟩ := h2 w u
    exact hB m hwm u hmu
  rw [chiNat, s205_subst_subst, sat_subst] at hχ
  set V' : Fin 2 → Set (Fin k) := fun i => {u | Sat RF V ((var (Fin.val i)).subst s206σK) u}
  have hV0 : ∀ u, u ∈ V' 0 ↔ u ∈ V 0 := fun u => by simp [V', s206σK, Formula.subst]
  have hV1 : ∀ u, u ∈ V' 1 ↔ u ∉ V 0 := fun u => by simp [V', s206σK, Formula.subst]
  have hfin : ∀ i : Fin 2, i = 0 ∨ i = 1 := fun i => by omega
  have hχ' : Sat RF V' (chi s206K2) w := hχ
  refine (not_sat_chi_iff h2 s206K2 w).2 (fun u => ?_) hχ'
  rw [sat_delta]
  refine ⟨fun i => ?_, ?_, fun i j hij hi => ?_, fun i j hij hi => ?_, fun i j hij hi => ?_⟩
  · rcases hfin i with rfl | rfl
    · obtain ⟨m, hum, hmc⟩ := h2 u c1
      exact ⟨m, hum, c1, hmc, (hV0 c1).2 hc1⟩
    · obtain ⟨m, hum, hmc⟩ := h2 u c0
      exact ⟨m, hum, c0, hmc, (hV1 c0).2 hc0⟩
  · by_cases hu : u ∈ V 0
    · exact ⟨0, (hV0 u).2 hu⟩
    · exact ⟨1, (hV1 u).2 hu⟩
  · rcases hfin i with rfl | rfl <;> rcases hfin j with rfl | rfl
    · exact absurd rfl hij
    · rw [hV1, not_not]; exact (hV0 u).1 hi
    · rw [hV0]; exact (hV1 u).1 hi
    · exact absurd rfl hij
  · rcases hfin i with rfl | rfl <;> rcases hfin j with rfl | rfl
    · simp [s206K2] at hij
    · obtain ⟨v, huv, hv⟩ := ((hB' u).2 ((hV0 u).1 hi)).1
      exact ⟨v, huv, (hV1 v).2 hv⟩
    · obtain ⟨v, huv, hv⟩ := ((hB' u).1 ((hV1 u).1 hi)).2
      exact ⟨v, huv, (hV0 v).2 hv⟩
    · obtain ⟨v, huv, hv⟩ := ((hB' u).1 ((hV1 u).1 hi)).1
      exact ⟨v, huv, (hV1 v).2 hv⟩
  · rcases hfin i with rfl | rfl <;> rcases hfin j with rfl | rfl
    · intro v huv hv
      exact ((hB' u).2 ((hV0 u).1 hi)).2 v huv ((hV0 v).1 hv)
    all_goals exact absurd (by simp [s206K2]) hij

/-- **`κ ∈ L`** (for `0 < p < 1`): `κ` follows over `ML^r` from a substitution instance of
`χ_{K₂}`, and `K₂` is absent (S3). -/
theorem s206_kappa_mem_L {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : s205kappa 0 ∈ s097LA p := by
  have hχ : Derives (MLr ℕ ∪ {ψ | ∃ F ∈ s097A p, ψ = chiNat F.2}) (chiNat s206K2) :=
    Derives.ax (Or.inr ⟨⟨2, s206K2⟩, ⟨⟨1, s206_K2_central⟩, s206_K2_absent hp0 hp1⟩, rfl⟩)
  exact Derives.mp (Derives.ax (Or.inl s206_chiK2_imp_kappa)) (Derives.subst s206σK hχ)

/-! ### The equivalences -/

/-- A formula refuted on a present frame with a central point is not in `Λ`. -/
lemma s206_notMem_Lam {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {S : Type*} [Finite S]
    {RF : S → S → Prop} {x : S} (hx : IsCentral RF x) (hP : Present p RF) {φ : Formula ℕ}
    (hnv : ¬ ValidOn RF φ) : φ ∉ s203Lam p ℕ := by
  intro hΛ
  have := Fintype.ofFinite S
  let e := Fintype.equivFin S
  let G := Modal.S219.s219tR RF e
  have h1 : MapsOnto RF G := ⟨e, e.surjective, ⟨fun u v h => by
    simpa [G, Modal.S219.s219tR] using h,
    fun u t ht => ⟨e.symm t, by simpa [G, Modal.S219.s219tR] using ht, by simp⟩⟩⟩
  have h2 : MapsOnto G RF := ⟨e.symm, e.symm.surjective, ⟨fun u v h => by
    simpa [G, Modal.S219.s219tR] using h, fun u t ht => ⟨e t, by
      simpa [G, Modal.S219.s219tR] using ht, by simp⟩⟩⟩
  have hPG : Present p G := s205_present_image hp0.le hp1.le hP h1
  have hna : ¬ Absent p G := fun hA => by
    have := tendsto_nhds_unique hPG hA
    norm_num at this
  exact hnv (ValidOn.of_mapsOnto h2 (hΛ _ G ⟨e x, Modal.S219.s219_central_t hx⟩ hna))

/-- If `φ ∈ 𝒰₁` fails for one of the eleven profiles, it is refuted on a present frame with a
central point. -/
lemma s206_refuted {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {φ : Formula ℕ} (hφ : s206Glob φ)
    {Q : Finset T1} (hQ : Q ∈ s206eleven) (hn : ¬ s206Holds Q φ) :
    ∃ (m c : ℕ), Present p (s017codeFrame m c) ∧ ¬ ValidOn (s017codeFrame m c) φ := by
  obtain ⟨m, c, S, l, -, hprof, hP⟩ := S206b_anchor hp0 hp1 Q hQ
  refine ⟨m, c, hP, fun hv => hn ?_⟩
  have h2 := (s017codeFrame_central m c).twoStepComplete
  rw [← hprof]
  exact (s206_sat_glob h2 hφ none).1 (hv _ _)

/-- **S206(c)**: on the global formulae with one variable all the logics agree, and membership is
decided by the eleven profiles (`0 < p < 1`). -/
theorem S206c {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {φ : Formula ℕ} (hφ : s206Glob φ) :
    (φ ∈ MLas p ℕ ↔ φ ∈ s097LA p) ∧ (φ ∈ s097LA p ↔ φ ∈ s203Lam p ℕ) ∧
      (φ ∈ s203Lam p ℕ ↔ Derives (MLr ℕ ∪ {s205kappa 0}) φ) ∧
      (Derives (MLr ℕ ∪ {s205kappa 0}) φ ↔ ∀ Q ∈ s206eleven, s206Holds Q φ) ∧
      (φ ∈ MLas p ℕ ↔ φ ∈ MLd p ℕ) ∧
      (∀ A : Set ℕ, A.Infinite → (φ ∈ MLas p ℕ ↔ φ ∈ MLasA p A ℕ)) := by
  obtain ⟨hLas, hasLam⟩ := S203b_sub (p := p) hp0 hp1.le
  -- the eleven profiles give `ML^r ⊕ κ`
  have hK : (∀ Q ∈ s206eleven, s206Holds Q φ) → Derives (MLr ℕ ∪ {s205kappa 0}) φ := by
    intro h11
    have hM := s206_imp_MLr hφ h11
    have hk : Derives (MLr ℕ ∪ {s205kappa 0}) (s205kappa 0) := Derives.ax (Or.inr rfl)
    refine Derives.of_bool [imp (conj (s205kappa 0) s206kappa') φ, s205kappa 0, s206kappa']
      ?_ fun e he hall => ?_
    · intro ψ hψ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl
      · exact Derives.ax (Or.inl hM)
      · exact hk
      · exact Derives.subst s206negσ hk
    · have h1 := hall (imp (conj (s205kappa 0) s206kappa') φ) (by simp)
      have h2 := hall (s205kappa 0) (by simp)
      have h3 := hall s206kappa' (by simp)
      exact (he.imp _ _).1 h1 ((he.conj _ _).2 ⟨h2, h3⟩)
  -- `ML^r ⊕ κ ⊆ L`
  have hKL : Derives (MLr ℕ ∪ {s205kappa 0}) φ → φ ∈ s097LA p := fun h =>
    s203_derives_trans (fun ψ hψ => by
      rcases hψ with hψ | rfl
      · exact Derives.ax (Or.inl hψ)
      · exact s206_kappa_mem_L hp0 hp1) h
  -- outside the eleven: refuted on a present frame
  have hout : ¬ (∀ Q ∈ s206eleven, s206Holds Q φ) →
      φ ∉ s203Lam p ℕ ∧ Tendsto (fun n => Pn p n φ) atTop (𝓝 0) := by
    intro hn
    push Not at hn
    obtain ⟨Q, hQ, hnQ⟩ := hn
    obtain ⟨m, c, hP, hnv⟩ := s206_refuted hp0 hp1 hφ hQ hnQ
    exact ⟨s206_notMem_Lam hp0 hp1 (s017codeFrame_central m c) hP hnv,
      s205_tendsto_zero hp0.le hp1.le hP hnv⟩
  have hΛ11 : φ ∈ s203Lam p ℕ → ∀ Q ∈ s206eleven, s206Holds Q φ := fun h => by
    by_contra hn; exact (hout hn).1 h
  have hall : φ ∈ s203Lam p ℕ → φ ∈ s097LA p := fun h => hKL (hK (hΛ11 h))
  refine ⟨⟨fun h => hall (hasLam h), fun h => hLas h⟩, ⟨fun h => hasLam (hLas h), hall⟩,
    ⟨fun h => hK (hΛ11 h), fun h => hasLam (hLas (hKL h))⟩,
    ⟨fun h => hΛ11 (hasLam (hLas (hKL h))), hK⟩, ⟨fun h => MLas_subset_MLd hp0.le hp1.le h,
    fun h => ?_⟩, fun A hA => ⟨fun h => MLas_subset_MLasA A h, fun h => ?_⟩⟩
  · by_contra hn
    have h11 : ¬ ∀ Q ∈ s206eleven, s206Holds Q φ := fun h11 => hn (hLas (hKL (hK h11)))
    have := s205_densityFilter_neBot
    rw [MLd_eq hp0.le hp1.le] at h
    exact s205_notMem_MLF densityFilter_le_atTop (hout h11).2 h
  · by_contra hn
    have h11 : ¬ ∀ Q ∈ s206eleven, s206Holds Q φ := fun h11 => hn (hLas (hKL (hK h11)))
    have : (atTop ⊓ 𝓟 A).NeBot := by
      rw [← Filter.frequently_iff_neBot]
      exact Nat.frequently_atTop_iff_infinite.2 hA
    rw [MLasA_eq] at h
    exact s205_notMem_MLF inf_le_left (hout h11).2 h

/-! ## (d) The test case `t` -/

/-- `t = (1, {(0, {g₀, g₁, d₁})})`. -/
def s206t : T3 := (true, {(false, {g0, g1, d1})})

/-- **S206(d)**: `t` is realised on `K₅` at `y₂`, with `p` true at `y₁` and `y₂`. -/
theorem S206d_K5 : tp3 K5 (s206vOf (s206cols (m := 2) [false, true, true])) (some 1) = s206t := by
  rw [K5_eq_pattern, ← s017codeFrame_two,
    s206_tp3_eq (R := s017codeFrame 2 1) (Rb := s017codeB 2 1) fun _ _ => Iff.rfl]
  decide +kernel

/-- `K₅` has no kernel. -/
theorem S206d_K5_noKernel : ¬ ∃ C, IsKernel K5 C := by
  rintro ⟨C, ⟨c, hc⟩, hind, hsee⟩
  have hloop : ∀ u, K5 u u → u ∉ C := fun u hu huC => hind u huC u huC hu
  have hx : none ∉ C := hloop none trivial
  have h0 : some 0 ∉ C := hloop (some 0) ⟨rfl, rfl⟩
  obtain ⟨v, hv, h⟩ := hsee (some 0) h0
  rcases v with _ | i
  · exact hx hv
  · have : i = 0 := h.2
    subst this
    exact h0 hv

/-- `K₅` is absent (S5). -/
theorem S206d_K5_absent {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : Absent p K5 := S005 hp0 hp1

/-- **S206(d)**: no anchor frame realises `t`, under any valuation and at any point. -/
theorem S206d_anchor {W : Type*} {R : W → W → Prop} {S : Finset W} (hA : IsAnchorSet R S)
    (V : ℕ → Set W) (w : W) : tp3 R V w ≠ s206t := by
  intro ht
  obtain ⟨c, hcS, hcα, hSc⟩ := hA.2 ∅ (Finset.empty_mem_powerset S)
  have hwc : R w c := by
    by_cases hw : w ∈ S
    · exact hSc w hw
    · exact hA.1 w c hw hcS
  have hσ : tp2 R V c ∈ (tp3 R V w).2 := (mem_tp3 w _).2 ⟨c, hwc, rfl⟩
  rw [ht] at hσ
  have hσ' : tp2 R V c = (false, {g0, g1, d1}) := Finset.mem_singleton.1 hσ
  have hd : d1 ∈ (tp2 R V c).2 := by rw [hσ']; simp
  obtain ⟨v, hcv, hv⟩ := (mem_tp2 c d1).1 hd
  have hvS : v ∉ S := fun hvS => by
    have := (hcα v hvS).1 hcv
    simp at this
  have hvv : R v v := hA.1 v v hvS hvS
  have h1 : col V v = true := by rw [← tp1_fst (R := R), hv]; rfl
  have : true ∈ (tp1 R V v).2 := (mem_tp1 v true).2 ⟨v, hvv, h1⟩
  rw [hv] at this
  simp [d1] at this

end Modal.S206
