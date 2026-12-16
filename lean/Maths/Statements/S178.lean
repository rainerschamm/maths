import Maths.Statements.S171.Main
import Maths.Random.S178E
import Maths.Random.S179Part

/-!
# S178 (monograph `thm:hosted-leaf`): two leaves, one of them hosted, are present

Monograph chapter 6, Theorem S178; statement file `178-two-leaves-with-a-hosted-leaf.md`.

**The frames.** `ℱ_A = s017codeFrame 6 33817100283` (`frameA`): central `x = none` and
`w, l₂, l₁, b, c, s = y₁, …, y₆`, all arrows except `s ↛ s`, `c ↛ s`, `b ↛ c`, `b ↛ l₁`,
`b ↛ l₂`, `w ↛ l₁` (`frameA_absent`). `ℱ_C = s017codeFrame 6 38621150199` (`frameC`): central
`x` and `w, r, l₂, l₁, q, b = y₁, …, y₆`, all arrows except `r ↛ q`, `q ↛ r`, `b ↛ q`, `b ↛ l₁`,
`b ↛ l₂`, `w ↛ l₁` (`frameC_absent`). In both, `w` is a host for `l₁` (`frameA_host`,
`frameC_host`). All by `decide`.

**Theorem 178** (book): at `p = 1/2`, (a) `Pr(𝒢_n ↠ ℱ_A) → 1`; (b) `Pr(𝒢_n ↠ ℱ_C) → 1`.

## What is verified here

* `s178a_mapsOnto`, `s178c_mapsOnto` (every `p`; the book's paragraphs "The partition"): a
  *fit good configuration* — `ω = (S, C, B, L₁, L₂)` with `S ≠ ∅` and the book's event `G'_ω`
  together with "`S` independent" and (e1) (`Good178A`), resp. `ω = (R, Q, T, V₁, V₂)` with
  `G'_ω` and fitness (`Good178C`) — together with the uniform facts for `T = L₁` (resp. `V₁`)
  (`s059E15831 |L₁| |U(ω)|`: every point has more than `|U(ω)|` successors in `Z(L₁)` and more
  than `|U(ω)|` outside it) gives `𝒢 ↠ ℱ`, with `P_w = Z(L₁) \ U(ω)` and `A` the rest
  (Lemma 38, `Modal.S179.s179_mapsOnto_opt`).
* `s178_notE_tendsto` (`Maths/Random/S178E.lean`): the uniform facts (u1), (u2) hold with
  probability tending to `1` for `|L₁| = j₁ = ⌈3 log₂ L⌉` and `|U(ω)| ≤ 8L − j₁ − 1`
  (a union bound over `T` and `u`, `s062_pr_notE_le`).
* `S178a_of_fit`, `S178c_of_fit`: hence, at `p = 1/2`, if for some sizes (`|L₁| = j₁`, all
  together at most `8L − j₁ − 1`) a fit good configuration exists with probability tending to
  `1`, the frame is present.

## What is NOT verified

The existence of a fit good configuration with probability tending to `1` (the book's first
moment `E[W'] ≥ L^{-5} E[W]`, the second moment of Theorem 62 / Theorem 79 redone for `W'`,
and the Markov step for (e1)) is **not** formalised: Theorem 178 is **conditional** here on
that hypothesis. (Since 15 December 2026 both frames are proved present unconditionally in
`Maths/Statements/S178B.lean`.) Reason: the generic determined-configuration machinery (S062 for 30639, S079
for 40699) indexes the outside requirements by classes; the book's `W'` splits the leaf class
`P = L₁ ∪ L₂` by a fixed order of the points (to stay determined by `S`), and its requirement
"into `L₂`" is not a class requirement there; with `L₁, L₂` as two classes the configurations
are no longer determined by `S`. Adapting the machinery was out of scope for this session.
-/

namespace Modal.S178

open Modal Modal.Random Modal.S179 Finset Filter Topology

/-! ## The frames -/

/-- `ℱ_A`: class 33817100283. -/
abbrev frameA : Option (Fin 6) → Option (Fin 6) → Prop := s017codeFrame 6 33817100283
/-- `ℱ_C`: class 38621150199. -/
abbrev frameC : Option (Fin 6) → Option (Fin 6) → Prop := s017codeFrame 6 38621150199

lemma frameA_central (c : Option (Fin 6)) : frameA c none ∧ frameA none c := by
  cases c <;> exact ⟨rfl, rfl⟩

lemma frameC_central (c : Option (Fin 6)) : frameC c none ∧ frameC none c := by
  cases c <;> exact ⟨rfl, rfl⟩

/-- The absent arrows of `ℱ_A` (`w, l₂, l₁, b, c, s = 0, …, 5`): `w ↛ l₁`, `b ↛ l₂`,
`b ↛ l₁`, `b ↛ c`, `c ↛ s`, `s ↛ s`. -/
theorem frameA_absent : ∀ a b : Fin 6, ¬ frameA (some a) (some b) ↔
    ((a = 0 ∧ b = 2) ∨ (a = 3 ∧ b = 1) ∨ (a = 3 ∧ b = 2) ∨ (a = 3 ∧ b = 4) ∨
      (a = 4 ∧ b = 5) ∨ (a = 5 ∧ b = 5)) := by decide

/-- The absent arrows of `ℱ_C` (`w, r, l₂, l₁, q, b = 0, …, 5`): `w ↛ l₁`, `r ↛ q`, `q ↛ r`,
`b ↛ l₂`, `b ↛ l₁`, `b ↛ q`. -/
theorem frameC_absent : ∀ a b : Fin 6, ¬ frameC (some a) (some b) ↔
    ((a = 0 ∧ b = 3) ∨ (a = 1 ∧ b = 4) ∨ (a = 4 ∧ b = 1) ∨ (a = 5 ∧ b = 2) ∨
      (a = 5 ∧ b = 3) ∨ (a = 5 ∧ b = 4)) := by decide

/-- `w` is a host for `l₁` in `ℱ_A`. -/
theorem frameA_host : s017IsHost frameA none (some 0) (some 2) := by
  unfold s017IsHost; decide

/-- `w` is a host for `l₁` in `ℱ_C`. -/
theorem frameC_host : s017IsHost frameC none (some 0) (some 3) := by
  unfold s017IsHost; decide

variable {n : ℕ}

/-! ## Configurations -/

/-- The union of a configuration. -/
def s178U (ω : Fin 5 → Finset (Fin n)) : Finset (Fin n) := univ.biUnion ω

lemma s178_mem_U {ω : Fin 5 → Finset (Fin n)} {v : Fin n} : v ∈ s178U ω ↔ ∃ a, v ∈ ω a := by
  simp [s178U]

/-- (a): `ω = (S, C, B, L₁, L₂)` (indices `0, …, 4`), `S` independent, `G'_ω` and (e1). -/
def Good178A (ω : Fin 5 → Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  -- `S` independent
  (∀ u ∈ ω 0, ∀ v ∈ ω 0, x (u, v) = false) ∧
  -- no arrow from `C` to `S`, every point outside `S ∪ C` sends one into `S`
  (∀ u ∈ ω 1, ∀ v ∈ ω 0, x (u, v) = false) ∧
    (∀ u, u ∉ ω 0 → u ∉ ω 1 → ∃ v ∈ ω 0, x (u, v) = true) ∧
  -- no arrow from `B` to `C`, every point outside `B` sends one into `C`
  (∀ u ∈ ω 2, ∀ v ∈ ω 1, x (u, v) = false) ∧ (∀ u, u ∉ ω 2 → ∃ v ∈ ω 1, x (u, v) = true) ∧
  -- every point sends an arrow into `B`
  (∀ u, ∃ v ∈ ω 2, x (u, v) = true) ∧
  -- no arrow from `B` to `P = L₁ ∪ L₂`
  (∀ u ∈ ω 2, ∀ v ∈ ω 3, x (u, v) = false) ∧ (∀ u ∈ ω 2, ∀ v ∈ ω 4, x (u, v) = false) ∧
  -- every point outside `B` sends an arrow into `L₂`
  (∀ u, u ∉ ω 2 → ∃ v ∈ ω 4, x (u, v) = true) ∧
  -- every point of `O` receives an arrow from `B`
  (∀ v, v ∉ s178U ω → ∃ u ∈ ω 2, x (u, v) = true) ∧
  -- (e1): every point of `S ∪ C ∪ P` sends an arrow into `L₁`
  (∀ u ∈ s178U ω, u ∉ ω 2 → ∃ v ∈ ω 3, x (u, v) = true)

/-- (b): `ω = (R, Q, T, V₁, V₂)` (indices `0, …, 4`), `G'_ω` and fitness. -/
def Good178C (ω : Fin 5 → Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  -- (f): no arrow `R → Q`, `Q → R`, `T → Q`, `T → V`
  (∀ u ∈ ω 0, ∀ v ∈ ω 1, x (u, v) = false) ∧ (∀ u ∈ ω 1, ∀ v ∈ ω 0, x (u, v) = false) ∧
  (∀ u ∈ ω 2, ∀ v ∈ ω 1, x (u, v) = false) ∧
  (∀ u ∈ ω 2, ∀ v ∈ ω 3, x (u, v) = false) ∧ (∀ u ∈ ω 2, ∀ v ∈ ω 4, x (u, v) = false) ∧
  -- every point outside `Q` sends an arrow into `R`
  (∀ u, u ∉ ω 1 → ∃ v ∈ ω 0, x (u, v) = true) ∧
  -- every point outside `R ∪ T` sends an arrow into `Q`
  (∀ u, u ∉ ω 0 → u ∉ ω 2 → ∃ v ∈ ω 1, x (u, v) = true) ∧
  -- every point sends an arrow into `T`
  (∀ u, ∃ v ∈ ω 2, x (u, v) = true) ∧
  -- the new (d4): every point outside `T` sends an arrow into `V₂`
  (∀ u, u ∉ ω 2 → ∃ v ∈ ω 4, x (u, v) = true) ∧
  -- (d5): every point of `O` receives an arrow from `T`
  (∀ v, v ∉ s178U ω → ∃ u ∈ ω 2, x (u, v) = true) ∧
  -- fit: every point of `R ∪ Q ∪ V` sends an arrow into `V₁`
  (∀ u ∈ s178U ω, u ∉ ω 2 → ∃ v ∈ ω 3, x (u, v) = true)

/-- From the uniform facts: a successor in `Z(T)` and one outside `Z(T)`, both outside `X`. -/
lemma s178_succ {x : Fin n × Fin n → Bool} {T X : Finset (Fin n)}
    (hE : s059E15831 T.card X.card x) (u : Fin n) :
    (∃ v, v ∈ s055Z x T ∧ v ∉ X ∧ x (u, v) = true) ∧
      (∃ v, v ∉ s055Z x T ∧ v ∉ X ∧ x (u, v) = true) := by
  obtain ⟨h1, h2⟩ := hE T rfl u
  obtain ⟨v, hv, hvX⟩ := exists_mem_notMem_of_card_lt_card h1
  obtain ⟨w, hw, hwX⟩ := exists_mem_notMem_of_card_lt_card h2
  rw [mem_filter] at hv hw
  exact ⟨⟨v, hv.1, hvX, hv.2⟩, ⟨w, by simpa using hw.1, hwX, hw.2⟩⟩

/-- A point outside `Z(T)` sends an arrow into `T`. -/
lemma s178_notZ {x : Fin n × Fin n → Bool} {T : Finset (Fin n)} {u : Fin n}
    (h : u ∉ s055Z x T) : ∃ v ∈ T, x (u, v) = true := by
  rw [s055_mem_Z] at h; push Not at h
  obtain ⟨v, hv, h⟩ := h
  exact ⟨v, hv, by simpa using h⟩

/-! ## The partitions -/

/-- **(a): a fit good configuration with the uniform facts gives an `ℱ_A`-partition.** -/
theorem s178a_mapsOnto {ω : Fin 5 → Finset (Fin n)} {x : Fin n × Fin n → Bool}
    (hω : ∀ a b, a ≠ b → Disjoint (ω a) (ω b)) (h0 : (ω 0).Nonempty) (hG : Good178A ω x)
    (hE : s059E15831 (ω 3).card (s178U ω).card x) :
    MapsOnto (rel fun u v => x (u, v)) frameA := by
  classical
  obtain ⟨hSS, hCS, hS1, hBC, hC1, hB1, hBL1, hBL2, hL2, -, hfit⟩ := hG
  set X := s178U ω with hX
  set Pw := s055Z x (ω 3) \ X with hPw
  have hsucc := s178_succ hE
  have mX : ∀ a, ∀ v ∈ ω a, v ∈ X := fun a v hv => s178_mem_U.2 ⟨a, hv⟩
  have PwX : ∀ v ∈ Pw, v ∉ X := fun v hv => (mem_sdiff.1 hv).2
  set P : Fin 6 → Finset (Fin n) := ![Pw, ω 4, ω 3, ω 2, ω 1, ω 0] with hP
  obtain ⟨s0, hs0⟩ := h0
  have s0B : s0 ∉ ω 2 := disjoint_left.1 (hω 0 2 (by decide)) hs0
  refine s179_mapsOnto_opt P (by norm_num) ?_ ?_ frameA_central ?_ ?_ ?_
  · intro a b hab
    have hPw : ∀ c, Disjoint Pw (ω c) := fun c =>
      disjoint_left.2 fun v hv hv' => PwX v hv (mX c v hv')
    fin_cases a <;> fin_cases b <;> simp [P] at hab ⊢ <;>
      first
      | exact hω _ _ (by decide)
      | exact hPw _
      | exact (hPw _).symm
  · intro a
    fin_cases a
    · obtain ⟨v, hv, hvX, -⟩ := (hsucc s0).1; exact ⟨v, mem_sdiff.2 ⟨hv, hvX⟩⟩
    · obtain ⟨v, hv, -⟩ := hL2 s0 s0B; exact ⟨v, hv⟩
    · obtain ⟨v, hv, -⟩ := hfit s0 (mX 0 s0 hs0) s0B; exact ⟨v, hv⟩
    · obtain ⟨v, hv, -⟩ := hB1 s0; exact ⟨v, hv⟩
    · obtain ⟨v, hv, -⟩ := hC1 s0 s0B; exact ⟨v, hv⟩
    · exact ⟨s0, hs0⟩
  · intro a b hab u hu v hv huv
    simp only [rel] at huv
    rcases (frameA_absent a b).1 hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have := s055_mem_Z.1 (mem_sdiff.1 hu).1 v hv
      rw [this] at huv; exact Bool.noConfusion huv
    · rw [hBL2 u hu v hv] at huv; exact Bool.noConfusion huv
    · rw [hBL1 u hu v hv] at huv; exact Bool.noConfusion huv
    · rw [hBC u hu v hv] at huv; exact Bool.noConfusion huv
    · rw [hCS u hu v hv] at huv; exact Bool.noConfusion huv
    · rw [hSS u hu v hv] at huv; exact Bool.noConfusion huv
  · intro b u hu
    fin_cases b
    · obtain ⟨v, hv, hvX, h⟩ := (hsucc u).1; exact ⟨v, mem_sdiff.2 ⟨hv, hvX⟩, h⟩
    · exact hL2 u (hu 3 (by decide))
    · have nB : u ∉ ω 2 := hu 3 (by decide)
      have nP : u ∉ Pw := hu 0 (by decide)
      by_cases huX : u ∈ X
      · exact hfit u huX nB
      · exact s178_notZ fun h => nP (mem_sdiff.2 ⟨h, huX⟩)
    · exact hB1 u
    · exact hC1 u (hu 3 (by decide))
    · exact hS1 u (hu 5 (by decide)) (hu 4 (by decide))
  · intro u
    obtain ⟨v, hv, hvX, h⟩ := (hsucc u).2
    refine ⟨v, fun a ha => ?_, h⟩
    fin_cases a <;> simp [P] at ha
    · exact hv (mem_sdiff.1 ha).1
    all_goals exact hvX (mX _ v ha)

/-- **(b): a fit good configuration with the uniform facts gives an `ℱ_C`-partition.** -/
theorem s178c_mapsOnto {ω : Fin 5 → Finset (Fin n)} {x : Fin n × Fin n → Bool}
    (hω : ∀ a b, a ≠ b → Disjoint (ω a) (ω b)) (h0 : (ω 0).Nonempty) (hG : Good178C ω x)
    (hE : s059E15831 (ω 3).card (s178U ω).card x) :
    MapsOnto (rel fun u v => x (u, v)) frameC := by
  classical
  obtain ⟨hRQ, hQR, hTQ, hTV1, hTV2, hR1, hQ1, hT1, hV2, -, hfit⟩ := hG
  set X := s178U ω with hX
  set Pw := s055Z x (ω 3) \ X with hPw
  have hsucc := s178_succ hE
  have mX : ∀ a, ∀ v ∈ ω a, v ∈ X := fun a v hv => s178_mem_U.2 ⟨a, hv⟩
  have PwX : ∀ v ∈ Pw, v ∉ X := fun v hv => (mem_sdiff.1 hv).2
  set P : Fin 6 → Finset (Fin n) := ![Pw, ω 0, ω 4, ω 3, ω 1, ω 2] with hP
  obtain ⟨r0, hr0⟩ := h0
  have r0T : r0 ∉ ω 2 := disjoint_left.1 (hω 0 2 (by decide)) hr0
  obtain ⟨v2, hv2, -⟩ := hV2 r0 r0T
  have v2R : v2 ∉ ω 0 := disjoint_right.1 (hω 0 4 (by decide)) hv2
  have v2T : v2 ∉ ω 2 := disjoint_right.1 (hω 2 4 (by decide)) hv2
  refine s179_mapsOnto_opt P (by norm_num) ?_ ?_ frameC_central ?_ ?_ ?_
  · intro a b hab
    have hPw : ∀ c, Disjoint Pw (ω c) := fun c =>
      disjoint_left.2 fun v hv hv' => PwX v hv (mX c v hv')
    fin_cases a <;> fin_cases b <;> simp [P] at hab ⊢ <;>
      first
      | exact hω _ _ (by decide)
      | exact hPw _
      | exact (hPw _).symm
  · intro a
    fin_cases a
    · obtain ⟨v, hv, hvX, -⟩ := (hsucc r0).1; exact ⟨v, mem_sdiff.2 ⟨hv, hvX⟩⟩
    · exact ⟨r0, hr0⟩
    · exact ⟨v2, hv2⟩
    · obtain ⟨v, hv, -⟩ := hfit r0 (mX 0 r0 hr0) r0T; exact ⟨v, hv⟩
    · obtain ⟨v, hv, -⟩ := hQ1 v2 v2R v2T; exact ⟨v, hv⟩
    · obtain ⟨v, hv, -⟩ := hT1 r0; exact ⟨v, hv⟩
  · intro a b hab u hu v hv huv
    simp only [rel] at huv
    rcases (frameC_absent a b).1 hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have := s055_mem_Z.1 (mem_sdiff.1 hu).1 v hv
      rw [this] at huv; exact Bool.noConfusion huv
    · rw [hRQ u hu v hv] at huv; exact Bool.noConfusion huv
    · rw [hQR u hu v hv] at huv; exact Bool.noConfusion huv
    · rw [hTV2 u hu v hv] at huv; exact Bool.noConfusion huv
    · rw [hTV1 u hu v hv] at huv; exact Bool.noConfusion huv
    · rw [hTQ u hu v hv] at huv; exact Bool.noConfusion huv
  · intro b u hu
    fin_cases b
    · obtain ⟨v, hv, hvX, h⟩ := (hsucc u).1; exact ⟨v, mem_sdiff.2 ⟨hv, hvX⟩, h⟩
    · exact hR1 u (hu 4 (by decide))
    · exact hV2 u (hu 5 (by decide))
    · have nT : u ∉ ω 2 := hu 5 (by decide)
      have nP : u ∉ Pw := hu 0 (by decide)
      by_cases huX : u ∈ X
      · exact hfit u huX nT
      · exact s178_notZ fun h => nP (mem_sdiff.2 ⟨h, huX⟩)
    · exact hQ1 u (hu 1 (by decide)) (hu 5 (by decide))
    · exact hT1 u
  · intro u
    obtain ⟨v, hv, hvX, h⟩ := (hsucc u).2
    refine ⟨v, fun a ha => ?_, h⟩
    fin_cases a <;> simp [P] at ha
    · exact hv (mem_sdiff.1 ha).1
    all_goals exact hvX (mX _ v ha)

/-! ## Presence, given a fit good configuration -/

/-- A fit good configuration of sizes `s` (pairwise disjoint, first set non-empty). -/
def s178Fit (G : (Fin 5 → Finset (Fin n)) → (Fin n × Fin n → Bool) → Prop) (s : Fin 5 → ℕ)
    (x : Fin n × Fin n → Bool) : Prop :=
  ∃ ω : Fin 5 → Finset (Fin n), (∀ a, (ω a).card = s a) ∧
    (∀ a b, a ≠ b → Disjoint (ω a) (ω b)) ∧ (ω 0).Nonempty ∧ G ω x

lemma s178_card_U {ω : Fin 5 → Finset (Fin n)} {s : Fin 5 → ℕ} (hc : ∀ a, (ω a).card = s a)
    (hω : ∀ a b, a ≠ b → Disjoint (ω a) (ω b)) : (s178U ω).card = ∑ a, s a := by
  rw [s178U, card_biUnion fun a _ b _ hab => hω a b hab]
  exact Finset.sum_congr rfl fun a _ => hc a

/-- The reduction: if a fit good configuration exists with probability tending to `1`, for sizes
with `|L₁| = j₁ = ⌈3 log₂ L⌉` and `j₁ + 1 + ∑ sizes ≤ 8L`, the frame is present. Shared by (a)
and (b). -/
theorem s178_present_of_fit {F : Type*} {RF : F → F → Prop}
    (G : (n : ℕ) → (Fin 5 → Finset (Fin n)) → (Fin n × Fin n → Bool) → Prop)
    (hmap : ∀ n (ω : Fin 5 → Finset (Fin n)) (x : Fin n × Fin n → Bool),
      (∀ a b, a ≠ b → Disjoint (ω a) (ω b)) → (ω 0).Nonempty → G n ω x →
        s059E15831 (ω 3).card (s178U ω).card x → MapsOnto (rel fun u v => x (u, v)) RF)
    (s : ℕ → Fin 5 → ℕ) (hj1 : ∀ᶠ n in atTop, s n 3 = s178j1 n)
    (ht : ∀ᶠ n : ℕ in atTop, ((s178j1 n + 1 + ∑ a, s n a : ℕ) : ℝ) ≤ 8 * s059L n)
    (hfit : Tendsto (fun n => pr (1 / 2) (fun x : Fin n × Fin n → Bool =>
      ¬ s178Fit (G n) (s n) x)) atTop (𝓝 0)) :
    Present (1 / 2) RF := by
  have hE := s178_notE_tendsto s178j1 (fun n => ∑ a, s n a) s178_j1_facts ht
  have hsum := hfit.add hE
  rw [add_zero] at hsum
  have hnot : ∀ᶠ n in atTop, prob (1 / 2) (fun E : Config n => ¬ MapsOnto (rel E) RF) ≤
      pr (1 / 2) (fun x : Fin n × Fin n → Bool => ¬ s178Fit (G n) (s n) x) +
        pr (1 / 2) (fun x : Fin n × Fin n → Bool =>
          ¬ s059E15831 (s178j1 n) (∑ a, s n a) x) := by
    filter_upwards [hj1] with n hj
    rw [prob_eq_pr]
    refine (pr_mono (by norm_num) (by norm_num) fun x hx => ?_).trans
      (pr_or_le (by norm_num) (by norm_num) _ _)
    by_contra hc
    push Not at hc
    obtain ⟨⟨ω, hc', hω, h0, hG⟩, hE'⟩ := hc
    refine hx (hmap n ω x hω h0 hG ?_)
    rw [hc' 3, hj, s178_card_U hc' hω]
    exact hE'
  have hnot0 : Tendsto (fun n => prob (1 / 2) (fun E : Config n => ¬ MapsOnto (rel E) RF))
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun n => prob_nonneg (by norm_num) (by norm_num) _) hnot
  unfold Present
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hnot0
  rw [sub_zero] at h
  refine h.congr fun n => ?_
  have := prob_add_not (p := 1 / 2) (fun E : Config n => MapsOnto (rel E) RF)
  linarith

/-- **Theorem 178 (a), conditional**: if a fit good configuration (`Good178A`) of sizes `s` with
`|L₁| = ⌈3 log₂ L⌉` and `j₁ + 1 + ∑ s ≤ 8L` exists with probability tending to `1`, then `ℱ_A`
is present at `p = 1/2`. -/
theorem S178a_of_fit (s : ℕ → Fin 5 → ℕ) (hj1 : ∀ᶠ n in atTop, s n 3 = s178j1 n)
    (ht : ∀ᶠ n : ℕ in atTop, ((s178j1 n + 1 + ∑ a, s n a : ℕ) : ℝ) ≤ 8 * s059L n)
    (hfit : Tendsto (fun n => pr (1 / 2) (fun x : Fin n × Fin n → Bool =>
      ¬ s178Fit Good178A (s n) x)) atTop (𝓝 0)) :
    Present (1 / 2) frameA :=
  s178_present_of_fit (fun _ => Good178A) (fun _ _ _ hω h0 hG hE => s178a_mapsOnto hω h0 hG hE)
    s hj1 ht hfit

/-- **Theorem 178 (b), conditional**: the same for `ℱ_C` with `Good178C`. -/
theorem S178c_of_fit (s : ℕ → Fin 5 → ℕ) (hj1 : ∀ᶠ n in atTop, s n 3 = s178j1 n)
    (ht : ∀ᶠ n : ℕ in atTop, ((s178j1 n + 1 + ∑ a, s n a : ℕ) : ℝ) ≤ 8 * s059L n)
    (hfit : Tendsto (fun n => pr (1 / 2) (fun x : Fin n × Fin n → Bool =>
      ¬ s178Fit Good178C (s n) x)) atTop (𝓝 0)) :
    Present (1 / 2) frameC :=
  s178_present_of_fit (fun _ => Good178C) (fun _ _ _ hω h0 hG hE => s178c_mapsOnto hω h0 hG hE)
    s hj1 ht hfit

end Modal.S178
