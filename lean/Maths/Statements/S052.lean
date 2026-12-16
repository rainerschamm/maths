import Maths.Statements.S045

/-!
# S51–S53 (monograph `lem:type-E-suitable`, `thm:type-E`, `cor:type-E-present`): frames of type E

Monograph chapter 6, section "Frames of type E for every `p`"; statement files `051`–`053`.

A frame of **type E** (`typeE r`, points `EPt r`) has a central point `x` and non-central points
`c, s, t, b_1, …, b_r`; the only absent arrows are `c ↛ s`, `c ↛ t` and the loop at `s`.

## Verified (no hypotheses)

* `typeE_central`; `typeE_zero_iso`: `r = 0` is frame 215 (`Modal.S045.frame215`, `y₁ = t`,
  `y₂ = c`, `y₃ = s`); `typeE_one_iso`: `r = 1` is the frame with code 30207 (`c = y₃`, `s = y₄`,
  `t = y₂`, `b₁ = y₁`), both checked by `decide`, as the book says.
* **Lemma 51** (`S051`): for any frame, a surjective p-morphism `f` onto `typeE r` makes
  `P_s = f⁻¹(s)` suitable (`Suitable`, the book's `def:suitable`), with `C = P_c` and
  `P_t ⊆ P`. `S051_prob`: `Pr(𝒢_n ↠ ℱ) ≤ Pr(some suitable set)`, every `p`.
* **The partition step of Theorem 52(a)** (`mapsOnto_typeE_of_good`): a good triple of S045
  (`Modal.S045.Good`, conditions (g1)–(g3), (g5) and independence; (g4) not needed) with every
  point having a successor outside `S ∪ C ∪ P` in every block `W_i = {v : v ≡ i mod (r+1)}`
  gives a partition for `typeE r`, with `A = W_0 \ (S∪C∪P)`, `P_{b_i} = W_i \ (S∪C∪P)`.
* **The reduction, every `0 < p < 1`** (`prob_not_typeE_le`):
  `1 - Pr(𝒢_n ↠ typeE r) ≤ EW2/E[W]² - 1 + n (r+1) C(n,t) q^{⌊n/(r+1)⌋ - t}`, `t = k + c + j`,
  with S045's count `W` of good sets and its bound `EW2 ≥ E[W²]` (Chebyshev, `pr_eq_zero_le`);
  `blockterm_tendsto`: the last term tends to `0` whenever `t = O(log n)`, for every `q`.
* `present_of_ratio`: **Theorem 52(a) reduced to the second-moment ratio**, every `p` and `r`:
  if `ratio p … n = EW2/E[W]² - 1` is eventually at most some `R n → 0` for sizes
  `k, c, j ≥ 1` with `k + c + j ≤ A log n + B`, then `typeE r` is present.
* **Corollary 53 at `p = 1/2`** (`S052_present_half`): every frame of type E is present at
  `p = 1/2`, for every `r`; `S052_chi_half`: `χ_ℱ ∉ ML^as` there. The ratio bound is S045's
  (`ratio_half_le`, the part of `S045_of_lemma46` before the degree term, with `lemma46`).

## Not verified

* Theorem 52(a) for `p ≠ 1/2`: the hypothesis of `present_of_ratio` (the book's list of changes
  to Lemmas 46–49 for general `q`, with `Ψ⁻(n) ≥ δ`) is not proved; so Corollary 53 for
  `p < 1/2` (by hand in the book) and for `1/2 < p < 0.7485` (a floating-point computation in the
  book) are not verified. The lattice `Λ_n`, `Φ₁`, `Φ₂`, `G`, `Ψ`, `Ψ⁻` are not defined.
* Theorem 52(b) (the first-moment upper bound `E Y_n ≤ exp(L Ψ(n) + O(log² L))`) and the formula
  of S30 for `E Y_n` are not formalised; Lemma 51 is verified only up to `Pr(Y_n ≥ 1)`.
* The table of `Ψ`, the thresholds `q* = 0.2514976`, `q₀ = 0.0490381`, Remark `rem:type-E`.

No error was found in the book's argument for the parts verified.
-/

namespace Modal.S052

open Modal.Random Modal.S045 Finset Filter Topology

/-! ## Frames of type E -/

/-- The points of a frame of type E with `r` complete points: the central point `x`, the points
`t`, `c`, `s` and `b₀, …, b_{r-1}` (the book's `b_1, …, b_r`). -/
inductive EPt (r : ℕ) where
  | x
  | t
  | c
  | s
  | b (i : Fin r)
  deriving DecidableEq, Fintype

/-- The arrows of a frame of type E, as a Boolean function: all arrows except `c ↛ s`,
`c ↛ t` and the loop at `s`. -/
def typeEB {r : ℕ} : EPt r → EPt r → Bool
  | .c, .s => false
  | .c, .t => false
  | .s, .s => false
  | _, _ => true

/-- **Definition (`def:type-E`).** The frame of type E with `r` points `b_i`. -/
def typeE (r : ℕ) : EPt r → EPt r → Prop := fun a b => typeEB a b = true

instance (r : ℕ) : DecidableRel (typeE r) := fun a b =>
  inferInstanceAs (Decidable (typeEB a b = true))

lemma typeE_iff {r : ℕ} (a b : EPt r) :
    typeE r a b ↔ ¬ (a = .c ∧ (b = .s ∨ b = .t)) ∧ ¬ (a = .s ∧ b = .s) := by
  cases a <;> cases b <;> simp [typeE, typeEB]

/-- `x` is central. -/
lemma typeE_central (r : ℕ) : IsCentral (typeE r) .x :=
  ⟨rfl, fun u => by cases u <;> exact ⟨rfl, rfl⟩⟩

/-- The relabelling of frame 215 (`y₁ = t`, `y₂ = c`, `y₃ = s`). -/
def e215 : Option (Fin 3) → EPt 0
  | none => .x
  | some 0 => .t
  | some 1 => .c
  | some 2 => .s

/-- Frame 215 is the case `r = 0`: `e215` is a bijection and an isomorphism. -/
theorem typeE_zero_iso : Function.Bijective e215 ∧
    ∀ a b, frame215 a b ↔ typeE 0 (e215 a) (e215 b) := by
  refine ⟨⟨?_, ?_⟩, by decide⟩
  · intro a b h; revert a b; decide
  · intro y; cases y with
    | x => exact ⟨none, rfl⟩
    | t => exact ⟨some 0, rfl⟩
    | c => exact ⟨some 1, rfl⟩
    | s => exact ⟨some 2, rfl⟩
    | b i => exact i.elim0

/-- The relabelling of the frame with code 30207 (`c = y₃`, `s = y₄`, `t = y₂`, `b₁ = y₁`). -/
def e30207 : Option (Fin 4) → EPt 1
  | none => .x
  | some 0 => .b 0
  | some 1 => .t
  | some 2 => .c
  | some 3 => .s

/-- The frame with code 30207 is the case `r = 1`, as the book says. -/
theorem typeE_one_iso : Function.Bijective e30207 ∧
    ∀ a b, Modal.s017codeFrame 4 30207 a b ↔ typeE 1 (e30207 a) (e30207 b) := by
  refine ⟨⟨?_, ?_⟩, by decide⟩
  · intro a b h; revert a b; decide
  · intro y; cases y with
    | x => exact ⟨none, rfl⟩
    | t => exact ⟨some 1, rfl⟩
    | c => exact ⟨some 2, rfl⟩
    | s => exact ⟨some 3, rfl⟩
    | b i => exact ⟨some 0, by rw [Subsingleton.elim i 0]; rfl⟩


/-! ## Lemma 51: a partition gives a suitable set -/

section suitable

variable {W : Type*} (R : W → W → Prop)

/-- `Z(S)`: the points that send no arrow into `S`. -/
def Zset (S : Set W) : Set W := {u | ∀ v ∈ S, ¬ R u v}

/-- `C = Z(S) \ S`. -/
def Cset (S : Set W) : Set W := Zset R S \ S

/-- `P`: the points outside `S ∪ C` that receive no arrow from `C`. -/
def Pset (S : Set W) : Set W := {v | v ∉ S ∧ v ∉ Cset R S ∧ ∀ w ∈ Cset R S, ¬ R w v}

/-- **Definition `def:suitable`**: a non-empty independent set `S` with (a) `C` non-empty,
(b) every point sends an arrow into `C`, (c) every point outside `C` sends an arrow into `P`. -/
def Suitable (S : Set W) : Prop :=
  S.Nonempty ∧ (∀ u ∈ S, ∀ v ∈ S, ¬ R u v) ∧ (Cset R S).Nonempty ∧
    (∀ u, ∃ v ∈ Cset R S, R u v) ∧ (∀ u, u ∉ Cset R S → ∃ v ∈ Pset R S, R u v)

/-- **Lemma 51** (`lem:type-E-suitable`, first claim), for any frame and any `r`: if `f` is a
surjective p-morphism onto the frame of type E, then `P_s = f⁻¹(s)` is suitable, with
`C = P_c` and `P_t ⊆ P`. -/
theorem S051 {r : ℕ} {f : W → EPt r} (hf : Function.Surjective f)
    (hp : IsPMorphism R (typeE r) f) :
    Suitable R (f ⁻¹' {.s}) ∧ Cset R (f ⁻¹' {.s}) = f ⁻¹' {.c} ∧
      f ⁻¹' {.t} ⊆ Pset R (f ⁻¹' {.s}) := by
  have hC : Cset R (f ⁻¹' {.s}) = f ⁻¹' {.c} := by
    ext u
    simp only [Cset, Zset, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_preimage,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨hZ, hu⟩
      by_contra hc
      obtain ⟨v, hv, hfv⟩ := hp.back u .s (by
        rw [typeE_iff]; exact ⟨fun h => hc h.1, fun h => hu h.1⟩)
      exact hZ v hfv hv
    · intro hu
      refine ⟨fun v hv huv => ?_, by rw [hu]; simp⟩
      have := hp.forth u v huv
      rw [hu, hv] at this
      exact absurd this (by simp [typeE, typeEB])
  have hPt : f ⁻¹' {.t} ⊆ Pset R (f ⁻¹' {.s}) := by
    intro v hv
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hv
    refine ⟨by simp [hv], by rw [hC]; simp [hv], fun w hw hwv => ?_⟩
    rw [hC] at hw
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hw
    have := hp.forth w v hwv
    rw [hw, hv] at this
    exact absurd this (by simp [typeE, typeEB])
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, hC, hPt⟩
  · obtain ⟨v, hv⟩ := hf .s; exact ⟨v, hv⟩
  · intro u hu v hv huv
    have := hp.forth u v huv
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hu hv
    rw [hu, hv] at this
    exact absurd this (by simp [typeE, typeEB])
  · obtain ⟨v, hv⟩ := hf .c; exact ⟨v, by rw [hC]; exact hv⟩
  · intro u
    obtain ⟨v, huv, hv⟩ := hp.back u .c (by rw [typeE_iff]; simp)
    exact ⟨v, by rw [hC]; exact hv, huv⟩
  · intro u hu
    rw [hC] at hu
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hu
    obtain ⟨v, huv, hv⟩ := hp.back u .t (by rw [typeE_iff]; simp [hu])
    exact ⟨v, hPt hv, huv⟩

/-- **Lemma 51**, probability form: for every `p`, the probability that `𝒢_n` maps onto a frame
of type E is at most the probability that it has a suitable set (`≤ E Y_n`; the formula of
S30 for `E Y_n` is not formalised). -/
theorem S051_prob {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (r n : ℕ) :
    prob p (fun E : Config n => MapsOnto (rel E) (typeE r)) ≤
      prob p (fun E : Config n => ∃ S : Set (Fin n), Suitable (rel E) S) := by
  rw [prob_eq_pr, prob_eq_pr]
  refine pr_mono hp hp1 fun x ⟨f, hf, hpm⟩ => ⟨_, (S051 _ hf hpm).1⟩

end suitable

/-! ## The partition from a good triple -/

section partition

variable {r n : ℕ}

/-- The blocks `W_0, …, W_r`, fixed before looking at any arrow: `v ↦ v mod (r+1)`. -/
def blk (r n : ℕ) (v : Fin n) : Fin (r + 1) := ⟨v.val % (r + 1), Nat.mod_lt _ (by omega)⟩

/-- The point of type E of block `i`: `x` for `W_0`, `b_{i-1}` for `W_i`, `i ≥ 1`. -/
def ofBlk (r : ℕ) (i : Fin (r + 1)) : EPt r := Fin.cases (motive := fun _ => EPt r) .x .b i

lemma ofBlk_ne_s (i : Fin (r + 1)) : ofBlk r i ≠ .s := by
  cases i using Fin.cases <;> simp [ofBlk]

lemma ofBlk_ne_c (i : Fin (r + 1)) : ofBlk r i ≠ .c := by
  cases i using Fin.cases <;> simp [ofBlk]

lemma ofBlk_ne_t (i : Fin (r + 1)) : ofBlk r i ≠ .t := by
  cases i using Fin.cases <;> simp [ofBlk]

/-- The map of the partition `(P_s, P_c, P_t, A, P_{b_i})` with `P_s = S`, `P_c = C`, `P_t = P`
and the rest cut into `A = W_0 \ (S ∪ C ∪ P)`, `P_{b_i} = W_i \ (S ∪ C ∪ P)`. -/
def toE (r : ℕ) (S C P : Finset (Fin n)) (v : Fin n) : EPt r :=
  if v ∈ S then .s else if v ∈ C then .c else if v ∈ P then .t else ofBlk r (blk r n v)

variable {S C P : Finset (Fin n)}

lemma toE_s (v : Fin n) : toE r S C P v = .s ↔ v ∈ S := by
  unfold toE; split_ifs with h1 h2 h3 <;> simp [h1, ofBlk_ne_s]

lemma toE_c (hSC : Disjoint S C) (v : Fin n) : toE r S C P v = .c ↔ v ∈ C := by
  unfold toE; split_ifs with h1 h2 h3
  · simp [Finset.disjoint_left.1 hSC h1]
  · simp [h2]
  · simp [h2]
  · simp [h2, ofBlk_ne_c]

lemma toE_t (hSP : Disjoint S P) (hCP : Disjoint C P) (v : Fin n) :
    toE r S C P v = .t ↔ v ∈ P := by
  unfold toE; split_ifs with h1 h2 h3
  · simp [Finset.disjoint_left.1 hSP h1]
  · simp [Finset.disjoint_left.1 hCP h2]
  · simp [h3]
  · simp [h3, ofBlk_ne_t]

lemma toE_out {v : Fin n} (hv : v ∉ S ∪ C ∪ P) : toE r S C P v = ofBlk r (blk r n v) := by
  simp only [Finset.mem_union, not_or] at hv
  simp [toE, hv.1.1, hv.1.2, hv.2]

/-- **The partition step of Theorem 52(a)** (the book's last paragraph, "The central cluster and
the points `b_i`"): a good triple `(S, C, P)` with nonempty parts, such that every point has a
successor outside `S ∪ C ∪ P` in every block `W_i`, gives a partition for the frame of type E. -/
theorem mapsOnto_typeE_of_good {x : Fin n × Fin n → Bool}
    (hSC : Disjoint S C) (hSP : Disjoint S P) (hCP : Disjoint C P) (hS : S.Nonempty)
    (hC : C.Nonempty) (hP : P.Nonempty) (hg : Good S C P x)
    (hd : ∀ u, ∀ i : Fin (r + 1), ∃ v ∉ S ∪ C ∪ P, blk r n v = i ∧ x (u, v) = true) :
    MapsOnto (rel (fun u v => x (u, v))) (typeE r) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hg
  have es := toE_s (r := r) (S := S) (C := C) (P := P)
  have ec := toE_c (r := r) (P := P) hSC
  have et := toE_t (r := r) (C := C) hSP hCP
  have hblk : ∀ u, ∀ i : Fin (r + 1), ∃ v, x (u, v) = true ∧ toE r S C P v = ofBlk r i := by
    intro u i
    obtain ⟨v, hv, hb, hx⟩ := hd u i
    exact ⟨v, hx, by rw [toE_out hv, hb]⟩
  refine ⟨toE r S C P, ?_, ⟨?_, ?_⟩⟩
  · obtain ⟨u0, hu0⟩ := hS
    intro y
    cases y with
    | x => obtain ⟨v, -, hv⟩ := hblk u0 0; exact ⟨v, hv⟩
    | b i => obtain ⟨v, -, hv⟩ := hblk u0 i.succ; exact ⟨v, hv⟩
    | s => exact ⟨u0, (es u0).2 hu0⟩
    | c => obtain ⟨v, hv⟩ := hC; exact ⟨v, (ec v).2 hv⟩
    | t => obtain ⟨v, hv⟩ := hP; exact ⟨v, (et v).2 hv⟩
  · intro u v huv
    simp only [rel] at huv
    rw [typeE_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨hu, hv | hv⟩
      · rw [h1 u ((ec u).1 hu) v (Finset.mem_union_left _ ((es v).1 hv))] at huv
        exact Bool.false_ne_true huv
      · rw [h1 u ((ec u).1 hu) v (Finset.mem_union_right _ ((et v).1 hv))] at huv
        exact Bool.false_ne_true huv
    · rintro ⟨hu, hv⟩
      rw [h0 u ((es u).1 hu) v ((es v).1 hv)] at huv
      exact Bool.false_ne_true huv
  · intro u y hy
    rw [typeE_iff] at hy
    cases y with
    | x => obtain ⟨v, hx, hv⟩ := hblk u 0; exact ⟨v, hx, hv⟩
    | b i => obtain ⟨v, hx, hv⟩ := hblk u i.succ; exact ⟨v, hx, hv⟩
    | c => obtain ⟨v, hv, hx⟩ := h3 u; exact ⟨v, hx, (ec v).2 hv⟩
    | s =>
        have huS : u ∉ S := fun h => hy.2 ⟨(es u).2 h, rfl⟩
        have huC : u ∉ C := fun h => hy.1 ⟨(ec u).2 h, Or.inl rfl⟩
        obtain ⟨v, hv, hx⟩ := h2 u huS huC; exact ⟨v, hx, (es v).2 hv⟩
    | t =>
        have huC : u ∉ C := fun h => hy.1 ⟨(ec u).2 h, Or.inr rfl⟩
        obtain ⟨v, hv, hx⟩ := h5 u huC; exact ⟨v, hx, (et v).2 hv⟩

end partition


/-! ## The reduction, for every `p` -/

section reduction

variable {r n : ℕ} {p : ℝ}

/-- Every block has at least `⌊n/(r+1)⌋` points. -/
lemma card_blk_ge (i : Fin (r + 1)) :
    n / (r + 1) ≤ (univ.filter (fun v : Fin n => blk r n v = i)).card := by
  have hlt : ∀ a : Fin (n / (r + 1)), a.val * (r + 1) + i.val < n := by
    intro a
    have h1 : a.val + 1 ≤ n / (r + 1) := a.isLt
    have h2 : (a.val + 1) * (r + 1) ≤ n / (r + 1) * (r + 1) := Nat.mul_le_mul_right _ h1
    have h3 : n / (r + 1) * (r + 1) ≤ n := Nat.div_mul_le_self n (r + 1)
    have h4 : i.val < r + 1 := i.isLt
    nlinarith
  have := Finset.card_le_card_of_injOn
    (s := (univ : Finset (Fin (n / (r + 1)))))
    (t := univ.filter (fun v : Fin n => blk r n v = i))
    (fun a => (⟨a.val * (r + 1) + i.val, hlt a⟩ : Fin n)) ?_ ?_
  · simpa using this
  · intro a _
    have e : (a.val * (r + 1) + i.val) % (r + 1) = i.val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
    simp only [Finset.coe_filter, Finset.mem_univ, true_and]
    exact Fin.ext e
  · intro a _ b _ h
    simp only [Fin.mk.injEq] at h
    apply Fin.ext
    have : a.val * (r + 1) = b.val * (r + 1) := by omega
    exact Nat.eq_of_mul_eq_mul_right (by omega) this

/-- Every point has a successor in every block outside every `t`-set. -/
def BDeg (r t : ℕ) (x : Fin n × Fin n → Bool) : Prop :=
  ∀ u, ∀ i : Fin (r + 1), ∀ T ∈ powersetCard t (univ : Finset (Fin n)),
    ∃ v ∉ T, blk r n v = i ∧ x (u, v) = true

lemma pr_not_bdeg_le (hp : 0 ≤ p) (hp1 : p ≤ 1) (t : ℕ) :
    pr p (fun x : Fin n × Fin n → Bool => ¬ BDeg r t x) ≤
      n * (r + 1) * n.choose t * (1 - p) ^ (n / (r + 1) - t) := by
  classical
  set I := (univ : Finset (Fin n)) ×ˢ ((univ : Finset (Fin (r + 1))) ×ˢ
    powersetCard t (univ : Finset (Fin n)))
  set K : Fin n × Fin (r + 1) × Finset (Fin n) → Finset (Fin n × Fin n) := fun a =>
    {a.1} ×ˢ (univ.filter (fun v : Fin n => blk r n v = a.2.1) \ a.2.2)
  calc pr p (fun x : Fin n × Fin n → Bool => ¬ BDeg r t x)
      ≤ pr p (fun x => ∃ a ∈ I, ∀ e ∈ K a, x e = false) := by
        refine pr_mono hp hp1 fun x hx => ?_
        simp only [BDeg, not_forall, not_exists, not_and] at hx
        obtain ⟨u, i, T, hT, hno⟩ := hx
        refine ⟨(u, i, T), by simp [I, hT], fun e he => ?_⟩
        simp only [K, Finset.mem_product, Finset.mem_singleton, Finset.mem_sdiff,
          Finset.mem_filter, Finset.mem_univ, true_and] at he
        obtain ⟨h1, h2, h3⟩ := he
        have := hno e.2 h3 h2
        rw [show e = (u, e.2) from Prod.ext h1 rfl]
        simpa using this
    _ ≤ ∑ a ∈ I, pr p (fun x : Fin n × Fin n → Bool => ∀ e ∈ K a, x e = false) :=
        pr_exists_le hp hp1 _ _
    _ ≤ ∑ _a ∈ I, (1 - p) ^ (n / (r + 1) - t) := by
        refine Finset.sum_le_sum fun a ha => ?_
        rw [pr_allFalse]
        have hT : a.2.2.card = t := by
          simp only [I, Finset.mem_product, Finset.mem_powersetCard] at ha
          exact ha.2.2.2
        have hcard : n / (r + 1) - t ≤ (K a).card := by
          simp only [K]
          rw [Finset.card_product, Finset.card_singleton, one_mul]
          have h1 := Finset.le_card_sdiff a.2.2
            (univ.filter (fun v : Fin n => blk r n v = a.2.1))
          have h2 := card_blk_ge (n := n) a.2.1
          omega
        exact pow_le_pow_of_le_one (by linarith) (by linarith) hcard
    _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        simp only [I, Finset.card_product, Finset.card_univ, Fintype.card_fin,
          Finset.card_powersetCard]
        push_cast; ring

/-- **The reduction for type E**, for every `0 < p < 1`: with the good triples of frame 215
(`Modal.S045.Good`, sizes `k, c, j`), the probability that `𝒢_n` has no partition for the frame of
type E with `r` points `b_i` is at most `E[W²]/E[W]² - 1 + n (r+1) C(n,t) q^{⌊n/(r+1)⌋ - t}`,
`t = k + c + j`, with `E[W²]` bounded by `EW2` of S045. -/
theorem prob_not_typeE_le (hp : 0 < p) (hp1 : p < 1) {k c j l1 l2 l3 : ℕ} {θ θ' : ℝ}
    (hθ : 1 ≤ θ) (hθ' : 1 ≤ θ') (hk : 1 ≤ k) (hc : 1 ≤ c) (hj : 1 ≤ j) (ht : k + c + j < n) :
    1 - prob p (fun E : Config n => MapsOnto (rel E) (typeE r)) ≤
      EW2 p n k c j l1 l2 l3 θ θ' /
          ((n.choose k * (n - k).choose c * (n - k - c).choose j : ℝ) *
            piG (1 - p) n k c j) ^ 2 - 1 +
        n * (r + 1) * n.choose (k + c + j) * (1 - p) ^ (n / (r + 1) - (k + c + j)) := by
  classical
  have hq0 : (0 : ℝ) < 1 - p := by linarith
  have he : 0 < e0 (1 - p) k c j := e0_pos hq0 (by linarith) hk hc hj
  have hEW := ex_W_pos hp hp1 hk hc hj ht.le
  rw [← ex_W (n := n) (p := p) k c j] at hEW ⊢
  have hnot : 1 - prob p (fun E : Config n => MapsOnto (rel E) (typeE r)) =
      prob p (fun E : Config n => ¬ MapsOnto (rel E) (typeE r)) := by
    have := prob_add_not (p := p) (fun E : Config n => MapsOnto (rel E) (typeE r)); linarith
  rw [hnot, prob_eq_pr]
  have hsub : ∀ x : Fin n × Fin n → Bool, ¬ MapsOnto (rel (fun u v => x (u, v))) (typeE r) →
      Wc k c j x = 0 ∨ ¬ BDeg r (k + c + j) x := by
    intro x hx
    by_contra hcon
    push Not at hcon
    obtain ⟨hW, hD⟩ := hcon
    have : ∃ S ∈ powersetCard k (univ : Finset (Fin n)), ∃ C ∈ powersetCard c (univ \ S),
        ∃ P ∈ powersetCard j (univ \ (S ∪ C)), Good S C P x := by
      by_contra hno
      push Not at hno
      exact hW (Finset.sum_eq_zero fun S hS => Finset.sum_eq_zero fun C hC =>
        Finset.sum_eq_zero fun P hP => by simp [ind, hno S hS C hC P hP])
    obtain ⟨S, hS, C, hC, P, hP, hg⟩ := this
    obtain ⟨hSC, hCc⟩ := mem_range_C hC
    obtain ⟨hSP, hCP, hPc⟩ := mem_range_P hP
    have hSk := (Finset.mem_powersetCard.1 hS).2
    have hU : (S ∪ C ∪ P).card = k + c + j := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨hSP, hCP⟩),
        Finset.card_union_of_disjoint hSC, hSk, hCc, hPc]
    exact hx (mapsOnto_typeE_of_good hSC hSP hCP (Finset.card_pos.1 (by omega))
      (Finset.card_pos.1 (by omega)) (Finset.card_pos.1 (by omega)) hg
      fun u i => hD u i _ (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hU⟩))
  calc pr p (fun x : Fin n × Fin n → Bool =>
        ¬ MapsOnto (rel (fun u v => x (u, v))) (typeE r))
      ≤ pr p (fun x => Wc k c j x = 0 ∨ ¬ BDeg r (k + c + j) x) := pr_mono hp.le hp1.le hsub
    _ ≤ pr p (fun x => Wc k c j x = 0) + pr p (fun x => ¬ BDeg r (k + c + j) x) :=
        pr_or_le hp.le hp1.le _ _
    _ ≤ (ex p (fun x => Wc k c j x ^ 2) / ex p (Wc k c j) ^ 2 - 1) +
          n * (r + 1) * n.choose (k + c + j) * (1 - p) ^ (n / (r + 1) - (k + c + j)) :=
        add_le_add (pr_eq_zero_le hp.le hp1.le _ hEW) (pr_not_bdeg_le hp.le hp1.le _)
    _ ≤ _ := by
        have h2 := ex_W_sq_le (n := n) (l1 := l1) (l2 := l2) (l3 := l3) hp hp1 hθ hθ' he
        have hpos : 0 < ex p (Wc (n := n) k c j) ^ 2 := by positivity
        have := div_le_div_of_nonneg_right h2 hpos.le
        linarith

end reduction


/-! ## The block term tends to `0` -/

section blockterm

open Real

lemma s052_log_poly (a b d ε : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hε : 0 < ε) :
    Tendsto (fun x : ℝ => a * log x ^ 2 + b * log x + d - ε * x) atTop atBot := by
  set δ := ε / (2 * (a + b + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have hev : ∀ᶠ x : ℝ in atTop, log x ^ 2 ≤ δ * x := by
    filter_upwards [h.eventually (ge_mem_nhds hδ0), eventually_gt_atTop 0] with x hx hx0
    simp only [one_mul, add_zero] at hx
    rwa [div_le_iff₀ hx0] at hx
  have hlin : Tendsto (fun x : ℝ => -(ε / 2) * x + (b + d)) atTop atBot :=
    tendsto_atBot_add_const_right _ _
      (tendsto_id.const_mul_atTop_of_neg (by linarith : -(ε / 2) < 0))
  refine tendsto_atBot_mono' atTop ?_ hlin
  filter_upwards [hev, eventually_gt_atTop 0] with x hx hx0
  have h1 : log x ≤ log x ^ 2 + 1 := by nlinarith [sq_nonneg (log x - 1)]
  have h2 : (a + b) * δ ≤ ε / 2 := by
    rw [hδ]
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h3 : a * log x ^ 2 + b * log x ≤ (a + b) * (δ * x) + b := by
    have e1 : a * log x ^ 2 ≤ a * (δ * x) := mul_le_mul_of_nonneg_left hx ha
    have e2 : b * log x ≤ b * (δ * x) + b := by
      have := mul_le_mul_of_nonneg_left h1 hb
      have := mul_le_mul_of_nonneg_left hx hb
      nlinarith
    nlinarith
  have h4 : (a + b) * (δ * x) ≤ ε / 2 * x := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h2 hx0.le
  nlinarith

lemma s052_cast_div_ge (n r : ℕ) : (n : ℝ) / (r + 1) - 1 ≤ ((n / (r + 1) : ℕ) : ℝ) := by
  have h := Nat.div_add_mod n (r + 1)
  have hm := Nat.mod_lt n (by omega : r + 1 > 0)
  have h' : (n : ℝ) ≤ ((n / (r + 1) : ℕ) : ℝ) * (r + 1) + (r + 1) := by
    have : n ≤ (n / (r + 1)) * (r + 1) + (r + 1) := by
      have := Nat.mul_comm (r + 1) (n / (r + 1)); omega
    exact_mod_cast this
  rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
  nlinarith

lemma s052_cast_tsub_ge (a b : ℕ) : (a : ℝ) - b ≤ ((a - b : ℕ) : ℝ) := by
  rcases le_total b a with h | h
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h]; simp; exact_mod_cast h

/-- The block term `n (r+1) C(n,t) q^{⌊n/(r+1)⌋ - t}` tends to `0` when `t = O(log n)`. -/
theorem blockterm_tendsto (r : ℕ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (t : ℕ → ℕ) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ht : ∀ᶠ n : ℕ in atTop, (t n : ℝ) ≤ A * log n + B) :
    Tendsto (fun n : ℕ => (n : ℝ) * (r + 1) * n.choose (t n) * q ^ (n / (r + 1) - t n))
      atTop (𝓝 0) := by
  set ℓ := -log q with hℓ
  have hℓ0 : 0 < ℓ := by rw [hℓ]; have := Real.log_neg hq0 hq1; linarith
  set g : ℝ → ℝ := fun x => A * log x ^ 2 + (B + 1 + ℓ * A) * log x + ℓ * (B + 1) -
    ℓ / (r + 1) * x with hg
  have hgl : Tendsto (fun n : ℕ => (r + 1 : ℝ) * exp (g n)) atTop (𝓝 0) := by
    have h1 := (s052_log_poly A (B + 1 + ℓ * A) (ℓ * (B + 1)) (ℓ / (r + 1)) hA
      (by positivity) (by positivity)).comp tendsto_natCast_atTop_atTop
    have h2 := (Real.tendsto_exp_atBot.comp h1).const_mul ((r : ℝ) + 1)
    rw [mul_zero] at h2
    exact h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgl
    (Eventually.of_forall fun n => by positivity) ?_
  filter_upwards [ht, eventually_ge_atTop 1] with n htn hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hlog0 : 0 ≤ log n := Real.log_nonneg (by exact_mod_cast hn1)
  set m := n / (r + 1) - t n
  have hm : (n : ℝ) / (r + 1) - 1 - t n ≤ m := by
    have := s052_cast_div_ge n r
    have := s052_cast_tsub_ge (n / (r + 1)) (t n)
    simp only [m]; linarith
  have e1 : (n : ℝ) * n.choose (t n) ≤ exp ((t n + 1) * log n) := by
    have hc : (n.choose (t n) : ℝ) ≤ (n : ℝ) ^ (t n) := by exact_mod_cast Nat.choose_le_pow _ _
    calc (n : ℝ) * n.choose (t n) ≤ n * (n : ℝ) ^ (t n) := by gcongr
      _ = (n : ℝ) ^ (t n + 1) := by ring
      _ = exp ((t n + 1) * log n) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hn0]; push_cast; ring_nf
  have e2 : q ^ m = exp (-(ℓ * m)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hq0, hℓ]; ring_nf
  have e3 : (t n + 1) * log n - ℓ * m ≤ g n := by
    have : (t n + 1 : ℝ) * log n ≤ (A * log n + B + 1) * log n :=
      mul_le_mul_of_nonneg_right (by linarith) hlog0
    have : ℓ * ((n : ℝ) / (r + 1) - 1 - t n) ≤ ℓ * m := mul_le_mul_of_nonneg_left hm hℓ0.le
    have : ℓ * (t n : ℝ) ≤ ℓ * (A * log n + B) := mul_le_mul_of_nonneg_left htn hℓ0.le
    have e4 : ℓ * ((n : ℝ) / (r + 1)) = ℓ / (r + 1) * n := by ring
    simp only [hg]
    nlinarith
  calc (n : ℝ) * (r + 1) * n.choose (t n) * q ^ m
      = (r + 1) * ((n : ℝ) * n.choose (t n)) * q ^ m := by ring
    _ ≤ (r + 1) * exp ((t n + 1) * log n) * exp (-(ℓ * m)) := by
        rw [e2]; gcongr
    _ = (r + 1) * exp ((t n + 1) * log n - ℓ * m) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ (r + 1) * exp (g n) := by gcongr

end blockterm


/-! ## Presence -/

section presence

open Real

/-- The second-moment ratio of S045 (an upper bound for `E[W²]/E[W]²`), minus `1`. -/
noncomputable def ratio (p : ℝ) (k c j l1 l2 l3 : ℕ → ℕ) (θ θ' : ℕ → ℝ) (n : ℕ) : ℝ :=
  EW2 p n (k n) (c n) (j n) (l1 n) (l2 n) (l3 n) (θ n) (θ' n) /
      ((n.choose (k n) * (n - k n).choose (c n) * (n - k n - c n).choose (j n) : ℝ) *
        piG (1 - p) n (k n) (c n) (j n)) ^ 2 - 1

/-- **Theorem 52(a), the reduction**, for every `0 < p < 1` and every `r`: if, for sizes
`k, c, j ≥ 1` with `k + c + j = O(log n)`, the second-moment bound of frame 215 tends to `0`
(eventually at most some `R n → 0`), then every frame of type E is present. -/
theorem present_of_ratio {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (r : ℕ) (k c j l1 l2 l3 : ℕ → ℕ)
    (θ θ' : ℕ → ℝ)
    (hpar : ∀ᶠ n in atTop, 1 ≤ k n ∧ 1 ≤ c n ∧ 1 ≤ j n ∧ k n + c n + j n < n ∧
      1 ≤ θ n ∧ 1 ≤ θ' n)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hlog : ∀ᶠ n : ℕ in atTop, ((k n + c n + j n : ℕ) : ℝ) ≤ A * log n + B)
    (R : ℕ → ℝ) (hle : ∀ᶠ n in atTop, ratio p k c j l1 l2 l3 θ θ' n ≤ R n)
    (hR : Tendsto R atTop (𝓝 0)) : Present p (typeE r) := by
  unfold Present
  have hbt := blockterm_tendsto r (q := 1 - p) (by linarith) (by linarith)
    (fun n => k n + c n + j n) hA hB hlog
  have hsum := hR.add hbt
  rw [add_zero] at hsum
  have hle' : ∀ᶠ n in atTop, 1 - (R n + (n : ℝ) * (r + 1) * n.choose (k n + c n + j n) *
      (1 - p) ^ (n / (r + 1) - (k n + c n + j n))) ≤
      prob p (fun E : Config n => MapsOnto (rel E) (typeE r)) := by
    filter_upwards [hpar, hle] with n hn hb
    obtain ⟨hk, hc, hj, ht, hθ, hθ'⟩ := hn
    have := prob_not_typeE_le (n := n) (r := r) (l1 := l1 n) (l2 := l2 n) (l3 := l3 n) hp hp1
      hθ hθ' hk hc hj ht
    unfold ratio at hb; linarith
  have hlim1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hsum
  rw [sub_zero] at hlim1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim1 tendsto_const_nhds hle'
    (Eventually.of_forall fun n => prob_le_one hp.le hp1.le _)

/-- At `p = 1/2`, with the book's sizes of S045, the second-moment bound tends to `0` (the
part of the proof of `S045_of_lemma46` before the degree term, with `lemma46`). -/
theorem ratio_half_le : ∃ R : ℕ → ℝ, (∀ᶠ n in atTop,
    ratio (1 / 2) kk cc jj ll1 ll2 ll3 (fun n => (2 : ℝ) ^ ll1 n) (fun n => (2 : ℝ) ^ ll3 n) n
      ≤ R n) ∧ Tendsto R atTop (𝓝 0) := by
  have h46 := lemma46
  set R : ℕ → ℝ := fun n => gR3 (LL n) / (1 - hR3 (LL n)) - 1 +
    (1 + (LL n + 2) * (2 * Real.exp 1 * gam (LL n))) / EWv n (kk n) (cc n) (jj n) +
    (LL n + 2) * (Real.exp (3 * LL n) * bet (LL n) ^ ll3 n) / EWv n (kk n) (cc n) (jj n) ^ 2 +
    degB (LL n) with hrdef
  refine ⟨R, ?_, ?_⟩
  · have hg := (tendsto_gam.comp tendsto_LL).eventually (ge_mem_nhds one_pos)
    have hb := tendsto_LL.eventually (ev_bet_le.and (eventually_ge_atTop 0))
    have hE := h46.eventually (eventually_gt_atTop 0)
    filter_upwards [facts_eventually, hg, hb, hE] with n F hgn hbn hEn
    have hb1 : bet (LL n) ≤ 1 := hbn.1.trans
      (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith [hbn.2]))
    have := F.bound_le hgn hb1 hEn
    have hdeg : (0 : ℝ) ≤ n * n.choose (kk n + cc n + jj n) *
        (1 - 1 / 2) ^ (n - (kk n + cc n + jj n)) := by positivity
    unfold ratio
    simp only [hrdef]
    linarith
  · have hA : Tendsto (fun n => gR3 (LL n) / (1 - hR3 (LL n))) atTop (𝓝 1) := by
      have := (tendsto_gR3.comp tendsto_LL).div
        ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_hR3.comp tendsto_LL)) (by norm_num)
      rw [sub_zero, div_one] at this
      exact this
    have hinv : Tendsto (fun n => (EWv n (kk n) (cc n) (jj n))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp h46
    have hinv2 : Tendsto (fun n => (EWv n (kk n) (cc n) (jj n) ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (h46.atTop_mul_atTop₀ h46 |>.congr fun n => by ring)
    have hB : Tendsto (fun n => (1 + (LL n + 2) * (2 * Real.exp 1 * gam (LL n))) /
        EWv n (kk n) (cc n) (jj n)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => 1 + (LL n + 2) * (2 * Real.exp 1 * gam (LL n))) atTop
          (𝓝 1) := by
        have := ((tendsto_L_gam.comp tendsto_LL).const_mul (2 * Real.exp 1)).const_add 1
        simp only [mul_zero, add_zero] at this
        exact this.congr fun n => by simp only [Function.comp]; ring
      have := h1.mul hinv
      rw [mul_zero] at this
      exact this.congr fun n => by rw [div_eq_mul_inv]
    have hC : Tendsto (fun n => (LL n + 2) * (Real.exp (3 * LL n) * bet (LL n) ^ ll3 n) /
        EWv n (kk n) (cc n) (jj n) ^ 2) atTop (𝓝 0) := by
      have hq := (tendsto_exp_quad (4 + Real.log 2 / 6) 1
        (by positivity : (0 : ℝ) < Real.log 2 / 24)).comp tendsto_LL
      have h1 : Tendsto (fun n => (LL n + 2) * (Real.exp (3 * LL n) * bet (LL n) ^ ll3 n))
          atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hq
          (ev_mid_le.mono fun n h => h.1) (ev_mid_le.mono fun n h => h.2)
      have := h1.mul hinv2
      rw [mul_zero] at this
      exact this.congr fun n => by rw [div_eq_mul_inv]
    have hD : Tendsto (fun n => degB (LL n)) atTop (𝓝 0) := by
      have h2 : Tendsto (fun n => (2 : ℝ) ^ (-(LL n))) atTop (𝓝 0) := by
        have := (tendsto_pow_two_rpow 0 one_pos).comp tendsto_LL
        exact this.congr fun n => by simp
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
        (Eventually.of_forall fun n => by unfold degB; positivity)
        (tendsto_LL.eventually ev_degB_le)
    have := (((hA.sub_const 1).add hB).add hC).add hD
    simp only [sub_self, add_zero] at this
    exact this

/-- **Corollary 53 at `p = 1/2`** (and Theorem 52(a) there): every frame of type E is present. -/
theorem S052_present_half (r : ℕ) : Present (1 / 2) (typeE r) := by
  obtain ⟨R, hle, hR⟩ := ratio_half_le
  refine present_of_ratio (by norm_num) (by norm_num) r kk cc jj ll1 ll2 ll3
    (fun n => (2 : ℝ) ^ ll1 n) (fun n => (2 : ℝ) ^ ll3 n) ?_ (A := 3 / Real.log 2) (B := 3)
    (by positivity) (by norm_num) ?_ R hle hR
  · filter_upwards [facts_eventually] with n F
    exact ⟨F.hk, F.hk.trans F.hkc, F.hk.trans F.hkj, by have := F.hnt; have := F.hk; omega,
      one_le_pow₀ (by norm_num), one_le_pow₀ (by norm_num)⟩
  · filter_upwards [facts_eventually] with n F
    have h := F.ht
    have e : LL n = Real.log n / Real.log 2 := rfl
    rw [e] at h
    calc ((kk n + cc n + jj n : ℕ) : ℝ) ≤ 3 * (Real.log n / Real.log 2) + 3 := h
      _ = 3 / Real.log 2 * Real.log n + 3 := by ring

/-- `χ_ℱ ∉ ML^as` at `p = 1/2` for every frame `ℱ` of type E. -/
theorem S052_chi_half (r : ℕ) : chi (typeE r) ∉ MLas (1 / 2) (EPt r) := by
  intro h
  have hab := (chi_mem_MLas_iff_absent (by norm_num) (by norm_num) (typeE r)).1 h
  have := tendsto_nhds_unique hab (S052_present_half r)
  norm_num at this

end presence

end Modal.S052
