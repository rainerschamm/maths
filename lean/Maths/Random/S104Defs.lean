import Maths.Random.S143Eng
import Maths.Random.GenSM30191

/-!
# S104, part 1: frame 16119775, its configurations and the good event

Theorem 104 of the statements (book: Theorem A.5, appendix A1): at `p = 1/2` frame 16119775 is
present. Statement file `104-frame-16119775-present.md`.

Frame 16119775 (`s017codeFrame 5 16119775`) has, among `y₁, …, y₅` (`some 0, …, some 4`), all
arrows except `y₂ → y₁`, `y₃ → y₂`, `y₄ → y₃`, `y₄ → y₅`, `y₅ → y₅`. With `s = y₅`, `c = y₄`,
`t = y₃`, `u = y₂`, `v = y₁` the clusters `S, C, P, D, E, A` satisfy `S` independent,
`Z(S) = S ∪ C`, `Z(C) = ∅`, `Z(P) = C`, `Z(D) = P`, `Z(E) = D`, `Z(A) = ∅`.

A **configuration** is `ω = (S, C, P, Q, D, T, E)` (`ω 0, …, ω 6`, pairwise disjoint, sizes
`k, c, m, b - m, d, r - d, e`; the book's `|P| = p` is `m` here). `B = P ∪ Q`, `R = D ∪ T`.
Its forbidden arrows are `S×S ∪ C×S ∪ C×B ∪ P×R ∪ D×E` (`s104A`), and its eight requirements
(g1)–(g8) are `s104req` (exempt sets as in the book). `s104G ω` is the book's event `G_ω` with
`S` independent, written as a `GenSM` specification (`s104Spec`).

**Deviation from the book.** The good event used for the count is `s104Good`: `G_ω` together
with four *exclusion* conditions that make the pairs the book treats by its two-level same-seed
estimate and by the Cauchy–Schwarz inequality impossible:
* `s104N1`: no `k`-set `S'` with `k - 4 ≤ |S ∩ S'| < k` is independent;
* `s104N2`: for every `P' ⊆ B` with `|P'| = m` and `1 ≤ |P \ P'| ≤ m₀` some point outside the
  configuration sends no arrow into `P'`;
* `s104N3`: the same for `D' ⊆ R` with `|D'| = d`, `1 ≤ |D \ D'| ≤ m₀`;
* `s104N4`: for every `P' ⊆ B`, `|P'| = m`, `|P \ P'| > m₀` and every `j₀`-set `J ⊆ R`, some
  outside point sends no arrow into `P'` or some arrow goes from `P'` into `J`.
They are defined in `S104Good.lean`. Their cost in the first moment is not yet bounded in Lean
(this is part of what remains; see below).

**Status.** Not verified: the presence of the frame. Verified so far: the combinatorics of the
configurations (this file), the exclusions and the engine data (`S104Good.lean`) and the
second moment at a fixed `n` (`S104Eng.lean`). Missing: the first-moment lower bound with the
exclusions, the same-seed sum, the coinciding lemma for seven classes, the windows of the sizes
and the asymptotics.

Here (every `p` unless stated):
* `s104_mapsOnto_of_good`: a good configuration and the degree event give a partition.
* `s104_determined`, `s104_unique`, `s104_mult`: `S` determines `C` and `B`, `P` determines `R`,
  `D` determines `E`; at most `C(b,m) C(r,d)` good configurations have first set `S`.
-/

namespace Modal.S104

open Finset Modal Modal.Random Modal.S045 Modal.GenSM

variable {n : ℕ} {p : ℝ}

/-! ## The frame -/

/-- Frame 16119775. -/
abbrev frame104 : Option (Fin 5) → Option (Fin 5) → Prop := s017codeFrame 5 16119775

lemma frame104_none_left (b : Option (Fin 5)) : frame104 none b := by
  cases b with
  | none => decide
  | some b => fin_cases b <;> decide

lemma frame104_none_right (a : Option (Fin 5)) : frame104 a none := by
  cases a with
  | none => decide
  | some a => fin_cases a <;> decide

/-- The absent arrows are exactly `y₂ ↛ y₁`, `y₃ ↛ y₂`, `y₄ ↛ y₃`, `y₄ ↛ y₅`, `y₅ ↛ y₅`. -/
lemma frame104_some (a b : Fin 5) :
    frame104 (some a) (some b) ↔
      ¬ ((a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 1) ∨ (a = 3 ∧ b = 2) ∨ (a = 3 ∧ b = 4) ∨
        (a = 4 ∧ b = 4)) := by
  fin_cases a <;> fin_cases b <;> decide

/-! ## Configurations and the specification -/

/-- The sizes `(k, c, m, b - m, d, r - d, e)` of `(S, C, P, Q, D, T, E)`. -/
def s104sz (k c m b d r e : ℕ) : Fin 7 → ℕ := ![k, c, m, b - m, d, r - d, e]

/-- The forbidden arrows `S×S ∪ C×S ∪ C×(P∪Q) ∪ P×(D∪T) ∪ D×E`. -/
def s104A (ω : Fin 7 → Finset (Fin n)) : Finset (Fin n × Fin n) :=
  ω 0 ×ˢ ω 0 ∪ ω 1 ×ˢ ω 0 ∪ ω 1 ×ˢ (ω 2 ∪ ω 3) ∪ ω 2 ×ˢ (ω 4 ∪ ω 5) ∪ ω 4 ×ˢ ω 6

/-- The eight requirements (g1)–(g8). -/
def s104req (ω : Fin 7 → Finset (Fin n)) : Fin 8 → Req n :=
  ![⟨true, ω 0, ω 0 ∪ ω 1⟩, ⟨true, ω 1, ∅⟩, ⟨false, ω 1, ω 0 ∪ ω 1 ∪ ω 2 ∪ ω 3⟩,
    ⟨true, ω 2, ω 1⟩, ⟨false, ω 2, ω 0 ∪ ω 1 ∪ ω 2 ∪ ω 4 ∪ ω 5⟩, ⟨true, ω 4, ω 2⟩,
    ⟨false, ω 4, s062U ω⟩, ⟨true, ω 6, ω 4⟩]

/-- The specification of `G_ω`. -/
def s104Spec (ω : Fin 7 → Finset (Fin n)) : Spec n where
  U := s062U ω
  Pos := ∅
  Neg := s104A ω
  R := 8
  req := s104req ω

lemma s104_valid (ω : Fin 7 → Finset (Fin n)) : (s104Spec ω).Valid where
  pos_sub := empty_subset _
  neg_sub := by
    have h := s062_sub_U ω
    intro i hi
    simp only [s104Spec, s104A, mem_union, mem_product] at hi ⊢
    rcases hi with ((((⟨a, b⟩ | ⟨a, b⟩) | ⟨a, b | b⟩) | ⟨a, b | b⟩) | ⟨a, b⟩) <;>
      exact ⟨h _ a, h _ b⟩
  X_sub r := by
    have h := s062_sub_U ω
    fin_cases r <;> simp [s104Spec, s104req, h]
  disj := disjoint_empty_left _

/-- The event `G_ω` (with `S` independent). -/
def s104G (ω : Fin 7 → Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  (s104Spec ω).Holds x

lemma s104_req {ω : Fin 7 → Finset (Fin n)} {x : Fin n × Fin n → Bool} (h : s104G ω x)
    (r : Fin 8) (v : Fin n) (hv : v ∉ (s104req ω r).O) :
    ∃ i ∈ (s104req ω r).H v, x i = true :=
  h.2 v r (mem_filter.2 ⟨mem_univ _, hv⟩)

lemma s104_neg {ω : Fin 7 → Finset (Fin n)} {x : Fin n × Fin n → Bool} (h : s104G ω x)
    {u v : Fin n} (hi : (u, v) ∈ s104A ω) : x (u, v) = false :=
  h.1.2 _ hi

lemma s104_mem_A {ω : Fin 7 → Finset (Fin n)} {u v : Fin n} :
    (u, v) ∈ s104A ω ↔ (u ∈ ω 0 ∧ v ∈ ω 0) ∨ (u ∈ ω 1 ∧ v ∈ ω 0) ∨
      (u ∈ ω 1 ∧ (v ∈ ω 2 ∨ v ∈ ω 3)) ∨ (u ∈ ω 2 ∧ (v ∈ ω 4 ∨ v ∈ ω 5)) ∨
      (u ∈ ω 4 ∧ v ∈ ω 6) := by
  simp only [s104A, mem_union, mem_product]
  tauto

/-- The facts of a good configuration used below. -/
structure S104Facts (ω : Fin 7 → Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop where
  SS : ∀ u ∈ ω 0, ∀ v ∈ ω 0, x (u, v) = false
  CS : ∀ u ∈ ω 1, ∀ v ∈ ω 0, x (u, v) = false
  g1 : ∀ u, u ∉ ω 0 → u ∉ ω 1 → ∃ v ∈ ω 0, x (u, v) = true
  g2 : ∀ u, ∃ v ∈ ω 1, x (u, v) = true
  CB : ∀ u ∈ ω 1, ∀ v, v ∈ ω 2 ∨ v ∈ ω 3 → x (u, v) = false
  g3 : ∀ u, u ∉ ω 0 → u ∉ ω 1 → u ∉ ω 2 → u ∉ ω 3 → ∃ v ∈ ω 1, x (v, u) = true
  g4 : ∀ u, u ∉ ω 1 → ∃ v ∈ ω 2, x (u, v) = true
  PR : ∀ u ∈ ω 2, ∀ v, v ∈ ω 4 ∨ v ∈ ω 5 → x (u, v) = false
  g5 : ∀ u, u ∉ ω 0 → u ∉ ω 1 → u ∉ ω 2 → u ∉ ω 4 → u ∉ ω 5 → ∃ v ∈ ω 2, x (v, u) = true
  g6 : ∀ u, u ∉ ω 2 → ∃ v ∈ ω 4, x (u, v) = true
  DE : ∀ u ∈ ω 4, ∀ v ∈ ω 6, x (u, v) = false
  g7 : ∀ u, u ∉ s062U ω → ∃ v ∈ ω 4, x (v, u) = true
  g8 : ∀ u, u ∉ ω 4 → ∃ v ∈ ω 6, x (u, v) = true

theorem s104_facts {ω : Fin 7 → Finset (Fin n)} {x : Fin n × Fin n → Bool} (h : s104G ω x) :
    S104Facts ω x where
  SS u hu v hv := s104_neg h (s104_mem_A.2 (Or.inl ⟨hu, hv⟩))
  CS u hu v hv := s104_neg h (s104_mem_A.2 (Or.inr (Or.inl ⟨hu, hv⟩)))
  g1 u h0 h1 := s186_out rfl (s104_req h 0 u (by simp [s104req, h0, h1]))
  g2 u := s186_out rfl (s104_req h 1 u (by simp [s104req]))
  CB u hu v hv := s104_neg h (s104_mem_A.2 (Or.inr (Or.inr (Or.inl ⟨hu, hv⟩))))
  g3 u h0 h1 h2 h3 := s186_in rfl (s104_req h 2 u (by simp [s104req, h0, h1, h2, h3]))
  g4 u hC := s186_out rfl (s104_req h 3 u (by simp [s104req, hC]))
  PR u hu v hv := s104_neg h (s104_mem_A.2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨hu, hv⟩)))))
  g5 u h0 h1 h2 h4 h5 := s186_in rfl (s104_req h 4 u (by simp [s104req, h0, h1, h2, h4, h5]))
  g6 u hP := s186_out rfl (s104_req h 5 u (by simp [s104req, hP]))
  DE u hu v hv := s104_neg h (s104_mem_A.2 (Or.inr (Or.inr (Or.inr (Or.inr ⟨hu, hv⟩)))))
  g7 u hU := s186_in rfl (s104_req h 6 u (by simp [s104req, hU]))
  g8 u hD := s186_out rfl (s104_req h 7 u (by simp [s104req, hD]))

/-! ## The partition -/

/-- The map onto frame 16119775: `S ↦ y₅`, `C ↦ y₄`, `P ↦ y₃`, `D ↦ y₂`, `E ↦ y₁`, the rest
to the central point. -/
def toF104 (ω : Fin 7 → Finset (Fin n)) (v : Fin n) : Option (Fin 5) :=
  if v ∈ ω 0 then some 4 else if v ∈ ω 1 then some 3 else if v ∈ ω 2 then some 2
  else if v ∈ ω 4 then some 1 else if v ∈ ω 6 then some 0 else none

/-- **A good configuration gives a partition.** -/
theorem s104_mapsOnto_of_good {ω : Fin 7 → Finset (Fin n)} {x : Fin n × Fin n → Bool}
    (hd : ∀ a b : Fin 7, a ≠ b → Disjoint (ω a) (ω b)) (hS : (ω 0).Nonempty)
    (hG : s104G ω x) (hdeg : Deg (ω 0 ∪ ω 1 ∪ ω 2 ∪ ω 4 ∪ ω 6).card x) :
    MapsOnto (rel fun u v => x (u, v)) frame104 := by
  have F := s104_facts hG
  have dj : ∀ a b : Fin 7, a ≠ b → ∀ u, u ∈ ω a → u ∉ ω b :=
    fun a b hab u hu hu' => Finset.disjoint_left.1 (hd a b hab) hu hu'
  set f := toF104 ω with hf
  have fS : ∀ v ∈ ω 0, f v = some 4 := fun v hv => by simp [hf, toF104, hv]
  have fC : ∀ v ∈ ω 1, f v = some 3 := fun v hv => by
    simp [hf, toF104, hv, dj 1 0 (by decide) v hv]
  have fP : ∀ v ∈ ω 2, f v = some 2 := fun v hv => by
    simp [hf, toF104, hv, dj 2 0 (by decide) v hv, dj 2 1 (by decide) v hv]
  have fD : ∀ v ∈ ω 4, f v = some 1 := fun v hv => by
    simp [hf, toF104, hv, dj 4 0 (by decide) v hv, dj 4 1 (by decide) v hv,
      dj 4 2 (by decide) v hv]
  have fE : ∀ v ∈ ω 6, f v = some 0 := fun v hv => by
    simp [hf, toF104, hv, dj 6 0 (by decide) v hv, dj 6 1 (by decide) v hv,
      dj 6 2 (by decide) v hv, dj 6 4 (by decide) v hv]
  have fA : ∀ v, v ∉ ω 0 ∪ ω 1 ∪ ω 2 ∪ ω 4 ∪ ω 6 → f v = none := fun v hv => by
    simp only [mem_union, not_or] at hv
    simp [hf, toF104, hv.1.1.1.1, hv.1.1.1.2, hv.1.1.2, hv.1.2, hv.2]
  have f4 : ∀ v, f v = some 4 → v ∈ ω 0 := fun v h => by
    simp only [hf, toF104] at h; split_ifs at h <;> first | assumption | simp at h
  have f3 : ∀ v, f v = some 3 → v ∈ ω 1 := fun v h => by
    simp only [hf, toF104] at h; split_ifs at h <;> first | assumption | simp at h
  have f2 : ∀ v, f v = some 2 → v ∈ ω 2 := fun v h => by
    simp only [hf, toF104] at h; split_ifs at h <;> first | assumption | simp at h
  have f1 : ∀ v, f v = some 1 → v ∈ ω 4 := fun v h => by
    simp only [hf, toF104] at h; split_ifs at h <;> first | assumption | simp at h
  have f0 : ∀ v, f v = some 0 → v ∈ ω 6 := fun v h => by
    simp only [hf, toF104] at h; split_ifs at h <;> first | assumption | simp at h
  have hdeg' : ∀ u, ∃ v ∉ ω 0 ∪ ω 1 ∪ ω 2 ∪ ω 4 ∪ ω 6, x (u, v) = true := fun u =>
    hdeg u _ (mem_powersetCard.2 ⟨subset_univ _, rfl⟩)
  obtain ⟨s0, hs0⟩ := hS
  refine ⟨f, fun t => ?_, ⟨fun u v huv => ?_, fun u t ht => ?_⟩⟩
  · rcases t with _ | t
    · obtain ⟨v, hv, _⟩ := hdeg' s0
      exact ⟨v, fA v hv⟩
    · fin_cases t
      · obtain ⟨v, hv, _⟩ := F.g8 s0 (dj 0 4 (by decide) s0 hs0)
        exact ⟨v, fE v hv⟩
      · obtain ⟨v, hv, _⟩ := F.g6 s0 (dj 0 2 (by decide) s0 hs0)
        exact ⟨v, fD v hv⟩
      · obtain ⟨v, hv, _⟩ := F.g4 s0 (dj 0 1 (by decide) s0 hs0)
        exact ⟨v, fP v hv⟩
      · obtain ⟨v, hv, _⟩ := F.g2 s0
        exact ⟨v, fC v hv⟩
      · exact ⟨s0, fS s0 hs0⟩
  · simp only [rel] at huv
    rcases hfu : f u with _ | a
    · exact frame104_none_left _
    rcases hfv : f v with _ | b
    · exact frame104_none_right _
    rw [frame104_some]
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [F.DE u (f1 u hfu) v (f0 v hfv)] at huv; exact Bool.noConfusion huv
    · rw [F.PR u (f2 u hfu) v (Or.inl (f1 v hfv))] at huv; exact Bool.noConfusion huv
    · rw [F.CB u (f3 u hfu) v (Or.inl (f2 v hfv))] at huv; exact Bool.noConfusion huv
    · rw [F.CS u (f3 u hfu) v (f4 v hfv)] at huv; exact Bool.noConfusion huv
    · rw [F.SS u (f4 u hfu) v (f4 v hfv)] at huv; exact Bool.noConfusion huv
  · rcases t with _ | t
    · obtain ⟨v, hv, hx⟩ := hdeg' u
      exact ⟨v, hx, fA v hv⟩
    fin_cases t
    · have huD : u ∉ ω 4 := fun h => by rw [fD u h, frame104_some] at ht; exact ht (by decide)
      obtain ⟨v, hv, hx⟩ := F.g8 u huD; exact ⟨v, hx, fE v hv⟩
    · have huP : u ∉ ω 2 := fun h => by rw [fP u h, frame104_some] at ht; exact ht (by decide)
      obtain ⟨v, hv, hx⟩ := F.g6 u huP; exact ⟨v, hx, fD v hv⟩
    · have huC : u ∉ ω 1 := fun h => by rw [fC u h, frame104_some] at ht; exact ht (by decide)
      obtain ⟨v, hv, hx⟩ := F.g4 u huC; exact ⟨v, hx, fP v hv⟩
    · obtain ⟨v, hv, hx⟩ := F.g2 u; exact ⟨v, hx, fC v hv⟩
    · have huS : u ∉ ω 0 := fun h => by rw [fS u h, frame104_some] at ht; exact ht (by decide)
      have huC : u ∉ ω 1 := fun h => by rw [fC u h, frame104_some] at ht; exact ht (by decide)
      obtain ⟨v, hv, hx⟩ := F.g1 u huS huC; exact ⟨v, hx, fS v hv⟩

/-! ## What a seed determines -/

/-- `C(S)`: the points outside `S` without an arrow into `S`. -/
def s104Cset (S : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Finset (Fin n) :=
  univ.filter fun u => u ∉ S ∧ ∀ w ∈ S, x (u, w) = false

/-- `B(S, C)`: the points outside `S ∪ C` without an arrow from `C`. -/
def s104Bset (S C : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Finset (Fin n) :=
  univ.filter fun u => u ∉ S ∧ u ∉ C ∧ ∀ w ∈ C, x (w, u) = false

/-- `R(S, C, P)`: the points outside `S ∪ C ∪ P` without an arrow from `P`. -/
def s104Rset (S C P : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Finset (Fin n) :=
  univ.filter fun u => u ∉ S ∧ u ∉ C ∧ u ∉ P ∧ ∀ w ∈ P, x (w, u) = false

/-- `E(V, D)`: the points outside `V` without an arrow from `D`. -/
def s104Eset (V D : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Finset (Fin n) :=
  univ.filter fun u => u ∉ V ∧ ∀ w ∈ D, x (w, u) = false

section det

variable {s : Fin 7 → ℕ} {ω : Fin 7 → Finset (Fin n)} {x : Fin n × Fin n → Bool}

lemma s104_dj (hω : ω ∈ s062Cfg n s) {a b : Fin 7} (hab : a ≠ b) {u : Fin n} (hu : u ∈ ω a) :
    u ∉ ω b := Finset.disjoint_left.1 ((s062_mem_cfg.1 hω).2 a b hab) hu

/-- **What a seed determines** (the book's paragraph before (1)). -/
theorem s104_determined (hω : ω ∈ s062Cfg n s) (h : s104G ω x) :
    ω 1 = s104Cset (ω 0) x ∧ ω 2 ∪ ω 3 = s104Bset (ω 0) (ω 1) x ∧
      ω 4 ∪ ω 5 = s104Rset (ω 0) (ω 1) (ω 2) x ∧
      ω 6 = s104Eset (ω 0 ∪ ω 1 ∪ ω 2 ∪ ω 3 ∪ ω 4 ∪ ω 5) (ω 4) x := by
  have dj := fun {a b : Fin 7} (hab : a ≠ b) {u} (hu : u ∈ ω a) => s104_dj hω hab hu
  have F := s104_facts h
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext u
    simp only [s104Cset, mem_filter, mem_univ, true_and]
    constructor
    · intro hu; exact ⟨dj (by decide) hu, fun w hw => F.CS u hu w hw⟩
    · rintro ⟨hS, hno⟩
      by_contra hC
      obtain ⟨w, hw, hx⟩ := F.g1 u hS hC
      rw [hno w hw] at hx; exact Bool.noConfusion hx
  · ext u
    simp only [s104Bset, mem_filter, mem_univ, true_and, mem_union]
    constructor
    · rintro (hu | hu)
      · exact ⟨dj (by decide) hu, dj (by decide) hu, fun w hw => F.CB w hw u (Or.inl hu)⟩
      · exact ⟨dj (by decide) hu, dj (by decide) hu, fun w hw => F.CB w hw u (Or.inr hu)⟩
    · rintro ⟨hS, hC, hno⟩
      by_contra hPQ
      push Not at hPQ
      obtain ⟨w, hw, hx⟩ := F.g3 u hS hC hPQ.1 hPQ.2
      rw [hno w hw] at hx; exact Bool.noConfusion hx
  · ext u
    simp only [s104Rset, mem_filter, mem_univ, true_and, mem_union]
    constructor
    · rintro (hu | hu)
      · exact ⟨dj (by decide) hu, dj (by decide) hu, dj (by decide) hu,
          fun w hw => F.PR w hw u (Or.inl hu)⟩
      · exact ⟨dj (by decide) hu, dj (by decide) hu, dj (by decide) hu,
          fun w hw => F.PR w hw u (Or.inr hu)⟩
    · rintro ⟨hS, hC, hP, hno⟩
      by_contra hR
      push Not at hR
      obtain ⟨w, hw, hx⟩ := F.g5 u hS hC hP hR.1 hR.2
      rw [hno w hw] at hx; exact Bool.noConfusion hx
  · ext u
    simp only [s104Eset, mem_filter, mem_univ, true_and, mem_union, not_or]
    constructor
    · intro hu
      exact ⟨⟨⟨⟨⟨⟨dj (by decide) hu, dj (by decide) hu⟩, dj (by decide) hu⟩, dj (by decide) hu⟩,
        dj (by decide) hu⟩, dj (by decide) hu⟩, fun w hw => F.DE w hw u hu⟩
    · rintro ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, hno⟩
      by_contra h6
      have hU : u ∉ s062U ω := by
        rw [s062_mem_U]; rintro ⟨a, ha⟩
        fin_cases a <;> simp_all
      obtain ⟨w, hw, hx⟩ := F.g7 u hU
      rw [hno w hw] at hx; exact Bool.noConfusion hx

/-- `ω 3 = B \ P`, `ω 5 = R \ D`. -/
lemma s104_sdiff (hω : ω ∈ s062Cfg n s) {a b : Fin 7} (hab : a ≠ b) :
    ω b = (ω a ∪ ω b) \ ω a := by
  rw [union_sdiff_left, sdiff_eq_self_of_disjoint ((s062_mem_cfg.1 hω).2 a b hab).symm]

/-- Two good configurations with the same `S`, `P` and `D` are equal. -/
theorem s104_unique {ω' : Fin 7 → Finset (Fin n)} (hω : ω ∈ s062Cfg n s)
    (hω' : ω' ∈ s062Cfg n s) (h : s104G ω x) (h' : s104G ω' x)
    (h0 : ω 0 = ω' 0) (h2 : ω 2 = ω' 2) (h4 : ω 4 = ω' 4) : ω = ω' := by
  obtain ⟨c1, b1, r1, e1⟩ := s104_determined hω h
  obtain ⟨c1', b1', r1', e1'⟩ := s104_determined hω' h'
  have e1c : ω 1 = ω' 1 := by rw [c1, c1', h0]
  have eB : ω 2 ∪ ω 3 = ω' 2 ∪ ω' 3 := by rw [b1, b1', h0, e1c]
  have e3 : ω 3 = ω' 3 := by
    rw [s104_sdiff hω (show (2 : Fin 7) ≠ 3 by decide),
      s104_sdiff hω' (show (2 : Fin 7) ≠ 3 by decide), eB, h2]
  have eR : ω 4 ∪ ω 5 = ω' 4 ∪ ω' 5 := by rw [r1, r1', h0, e1c, h2]
  have e5 : ω 5 = ω' 5 := by
    rw [s104_sdiff hω (show (4 : Fin 7) ≠ 5 by decide),
      s104_sdiff hω' (show (4 : Fin 7) ≠ 5 by decide), eR, h4]
  have e6 : ω 6 = ω' 6 := by rw [e1, e1', h0, e1c, h2, e3, h4, e5]
  funext a
  fin_cases a
  · exact h0
  · exact e1c
  · exact h2
  · exact e3
  · exact h4
  · exact e5
  · exact e6

end det

/-- **The multiplicity bound (1)**: at most `C(b, m) C(r, d)` good configurations have first set
`S`. -/
theorem s104_mult {k c m b d r e : ℕ} (hmb : m ≤ b) (hdr : d ≤ r) (S : Finset (Fin n))
    (x : Fin n × Fin n → Bool) (T : Finset (Fin 7 → Finset (Fin n)))
    (hT : T ⊆ s062Cfg n (s104sz k c m b d r e)) (hTS : ∀ ω ∈ T, ω 0 = S ∧ s104G ω x) :
    T.card ≤ b.choose m * r.choose d := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | ⟨ω₀, hω₀⟩
  · simp
  have hc := fun ω (hω : ω ∈ T) => (s062_mem_cfg.1 (hT hω)).1
  have hB : (s104Bset S (s104Cset S x) x).card = b := by
    obtain ⟨c1, b1, -⟩ := s104_determined (hT hω₀) (hTS ω₀ hω₀).2
    rw [← (hTS ω₀ hω₀).1, ← c1, ← b1, card_union_of_disjoint
      ((s062_mem_cfg.1 (hT hω₀)).2 2 3 (by decide)), hc ω₀ hω₀ 2, hc ω₀ hω₀ 3]
    simp [s104sz]; omega
  -- count by fibres over `P`
  have hfib : ∀ P ∈ powersetCard m (s104Bset S (s104Cset S x) x),
      (T.filter fun ω => ω 2 = P).card ≤ r.choose d := by
    intro P _
    rcases (T.filter fun ω => ω 2 = P).eq_empty_or_nonempty with h | ⟨ω₁, hω₁⟩
    · rw [h]; simp
    obtain ⟨hω₁T, hω₁P⟩ := mem_filter.1 hω₁
    have hR : (s104Rset S (s104Cset S x) P x).card = r := by
      obtain ⟨c1, -, r1, -⟩ := s104_determined (hT hω₁T) (hTS ω₁ hω₁T).2
      rw [← (hTS ω₁ hω₁T).1, ← c1, ← hω₁P, ← r1, card_union_of_disjoint
        ((s062_mem_cfg.1 (hT hω₁T)).2 4 5 (by decide)), hc ω₁ hω₁T 4, hc ω₁ hω₁T 5]
      simp [s104sz]; omega
    calc (T.filter fun ω => ω 2 = P).card
        ≤ (powersetCard d (s104Rset S (s104Cset S x) P x)).card := by
          refine card_le_card_of_injOn (fun ω => ω 4) (fun ω hω => ?_)
            fun ω hω ω' hω' he => ?_
          · obtain ⟨hωT, hωP⟩ := mem_filter.1 hω
            obtain ⟨c1, -, r1, -⟩ := s104_determined (hT hωT) (hTS ω hωT).2
            rw [mem_coe, mem_powersetCard]
            refine ⟨?_, by rw [hc ω hωT 4]; rfl⟩
            rw [show s104Rset S (s104Cset S x) P x = ω 4 ∪ ω 5 by
              rw [r1, ← (hTS ω hωT).1, ← c1, hωP]]
            exact subset_union_left
          · obtain ⟨hωT, hωP⟩ := mem_filter.1 hω
            obtain ⟨hωT', hωP'⟩ := mem_filter.1 hω'
            exact s104_unique (hT hωT) (hT hωT') (hTS ω hωT).2 (hTS ω' hωT').2
              ((hTS ω hωT).1.trans (hTS ω' hωT').1.symm) (hωP.trans hωP'.symm) he
      _ = r.choose d := by rw [card_powersetCard, hR]
  calc T.card = ∑ P ∈ powersetCard m (s104Bset S (s104Cset S x) x),
        (T.filter fun ω => ω 2 = P).card := by
        rw [card_eq_sum_card_fiberwise (f := fun ω => ω 2)]
        intro ω hω
        obtain ⟨c1, b1, -⟩ := s104_determined (hT hω) (hTS ω hω).2
        rw [mem_coe, mem_powersetCard]
        refine ⟨?_, by rw [hc ω hω 2]; rfl⟩
        show ω 2 ⊆ s104Bset S (s104Cset S x) x
        rw [← (hTS ω hω).1, ← c1, ← b1]
        exact subset_union_left
    _ ≤ ∑ P ∈ powersetCard m (s104Bset S (s104Cset S x) x), r.choose d :=
        Finset.sum_le_sum hfib
    _ = b.choose m * r.choose d := by
        rw [Finset.sum_const, card_powersetCard, hB, smul_eq_mul]

end Modal.S104
