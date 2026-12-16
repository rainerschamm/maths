import Maths.Random.S059Tools
import Maths.Statements.S045

/-!
# S62 (frames 30639, 16239) and the fifth frame of S59 (15831): determined configurations

For these frames one independent set `S` determines a configuration `ω`, and `W` counts the
independent `k`-sets `S` for which the book's event `G_ω` holds for some choice of the other
sets (of prescribed sizes). Verified here:

* the book's events `G_ω` (`s059G30639`, `s059G16239`, `s059G15831`), and that a set with `G_ω`
  gives a partition once every point has a successor outside the configuration
  (`s059_mapsOnto_30639`, `s059_mapsOnto_16239`; Theorem 62's "a good set gives a partition as soon
  as every point has more than `6L` successors, with `A = O`"), resp. for 15831 once every point
  has a successor in `Z(T) \ T` and one outside `S ∪ C ∪ Z(T)` (`s059_mapsOnto_15831`);
* the reduction `s059_present_of_W`: `Pr(no partition) ≤ E[W²]/E[W]² - 1 + n C(n,t) q^{n-t}`
  in the limit; and `s059_deg_tendsto`, the last term `→ 0` at `p = 1/2` for `t ≤ 8L`.

Not verified: the second moment of `W` (Lemma 63, the ranges of Theorem 62; Theorem 125 for
15831), which is the hypothesis `E[W²]/E[W]² → 1`; for 15831 also the book's event "for every
`y`-set `T` and every `u`, `u` has more than `3L` successors among the points that send no arrow
into `T` and among those that send one" (hypothesis `hT`).
-/

namespace Modal.Random

open Finset Filter Topology Real

variable {n : ℕ}

/-- Some point outside `X ∪ Y ∪ Z ∪ W` receives the arrow; i.e. every point has a successor outside
the configuration. -/
def s059Out (x : Fin n × Fin n → Bool) (V : Finset (Fin n)) : Prop :=
  ∀ u, ∃ v ∉ V, x (u, v) = true

/-! ## Frame 30639 -/

abbrev frame30639 : Option (Fin 4) → Option (Fin 4) → Prop := s017codeFrame 4 30639

lemma frame30639_iff (a b : Option (Fin 4)) :
    frame30639 a b ↔ ¬ ((a = some 1 ∧ b = some 0) ∨ (a = some 1 ∧ b = some 2) ∨
      (a = some 2 ∧ b = some 3) ∨ (a = some 3 ∧ b = some 3)) := by
  revert a b; decide

/-- The event `G_ω` of Theorem 62 for frame 30639 (`S, C, B, P` and the rest `O`), with `S`
independent. The last condition of the book (every point of `O` receives an arrow from `B`) is
included although the partition does not need it (it makes `ω` determined by `S`). -/
def s059G30639 (S C B P : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  (∀ u ∈ S, ∀ v ∈ S, x (u, v) = false) ∧
  (∀ u ∈ C, ∀ v ∈ S, x (u, v) = false) ∧ (∀ u ∈ B, ∀ v ∈ C, x (u, v) = false) ∧
  (∀ u ∈ B, ∀ v ∈ P, x (u, v) = false) ∧
  (∀ u, u ∉ S ∪ C → s055Sees x u S) ∧ (∀ u, u ∉ B → s055Sees x u C) ∧
  (∀ u, s055Sees x u B) ∧ (∀ u, u ∉ B → s055Sees x u P) ∧
  (∀ v, v ∉ S ∪ C ∪ B ∪ P → ∃ u ∈ B, x (u, v) = true)

/-- **Theorem 62, frame 30639: a set with `G_ω` gives a partition** (with `A = O`) when every
point has a successor outside the configuration. -/
theorem s059_mapsOnto_30639 {x : Fin n × Fin n → Bool} {S C B P : Finset (Fin n)}
    (hSC : Disjoint S C) (hSB : Disjoint S B) (hSP : Disjoint S P) (hCB : Disjoint C B)
    (hCP : Disjoint C P) (hBP : Disjoint B P) (hS : S.Nonempty) (hC : C.Nonempty)
    (hB : B.Nonempty) (hP : P.Nonempty) (hG : s059G30639 S C B P x)
    (hout : s059Out x (S ∪ C ∪ B ∪ P)) :
    MapsOnto (fun u v : Fin n => x (u, v) = true) frame30639 := by
  classical
  obtain ⟨hind, hCS, hBC, hBP', hSall, hCall, hBall, hPall, -⟩ := hG
  let X : Fin 4 → Finset (Fin n) := ![P, B, C, S]
  have hX : ∀ i j, i ≠ j → Disjoint (X i) (X j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [X] at hij ⊢ <;>
      first | assumption | exact Disjoint.symm ‹_›
  have e : ∀ v i, s059toF X v = some i ↔ v ∈ X i := s059toF_eq_some hX
  have e0 : ∀ v, s059toF X v = some 0 ↔ v ∈ P := fun v => e v 0
  have e1 : ∀ v, s059toF X v = some 1 ↔ v ∈ B := fun v => e v 1
  have e2 : ∀ v, s059toF X v = some 2 ↔ v ∈ C := fun v => e v 2
  have e3 : ∀ v, s059toF X v = some 3 ↔ v ∈ S := fun v => e v 3
  have eA : ∀ v, v ∉ S ∪ C ∪ B ∪ P → s059toF X v = none := fun v hv => by
    refine s059toF_none fun i => ?_
    simp only [Finset.mem_union, not_or] at hv
    fin_cases i <;> simp [X, hv]
  have see : ∀ u (T : Finset (Fin n)) t, s055Sees x u T → (∀ v ∈ T, s059toF X v = t) →
      ∃ v, s059toF X v = t ∧ x (u, v) = true := fun u T t ⟨v, hv, hx⟩ hT => ⟨v, hT v hv, hx⟩
  refine s059_mapsOnto_toF _ x X hX (fun i => ?_) ?_ ?_ ?_
  · fin_cases i
    · exact hP
    · exact hB
    · exact hC
    · exact hS
  · obtain ⟨v, hv, -⟩ := hout hS.choose
    exact ⟨v, (s059toF_eq_none hX v).1 (eA v hv)⟩
  · intro u v h
    rw [frame30639_iff, not_not] at h
    rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rw [e1] at hu; rw [e0] at hv; exact hBP' u hu v hv
    · rw [e1] at hu; rw [e2] at hv; exact hBC u hu v hv
    · rw [e2] at hu; rw [e3] at hv; exact hCS u hu v hv
    · rw [e3] at hu hv; exact hind u hu v hv
  · intro u t ht
    rcases t with _ | i
    · obtain ⟨v, hv, hx⟩ := hout u; exact ⟨v, eA v hv, hx⟩
    · fin_cases i
      · have hu : u ∉ B := fun hu => by rw [(e1 u).2 hu] at ht; exact absurd ht (by decide)
        exact see u _ _ (hPall u hu) fun v hv => (e0 v).2 hv
      · exact see u _ _ (hBall u) fun v hv => (e1 v).2 hv
      · have hu : u ∉ B := fun hu => by rw [(e1 u).2 hu] at ht; exact absurd ht (by decide)
        exact see u _ _ (hCall u hu) fun v hv => (e2 v).2 hv
      · have hu1 : u ∉ S := fun hu => by rw [(e3 u).2 hu] at ht; exact absurd ht (by decide)
        have hu2 : u ∉ C := fun hu => by rw [(e2 u).2 hu] at ht; exact absurd ht (by decide)
        exact see u _ _ (hSall u (by simp [hu1, hu2])) fun v hv => (e3 v).2 hv

/-! ## Frame 16239 -/

abbrev frame16239 : Option (Fin 4) → Option (Fin 4) → Prop := s017codeFrame 4 16239

lemma frame16239_iff (a b : Option (Fin 4)) :
    frame16239 a b ↔ ¬ ((a = some 1 ∧ b = some 0) ∨ (a = some 1 ∧ b = some 3) ∨
      (a = some 3 ∧ b = some 2) ∨ (a = some 3 ∧ b = some 3)) := by
  revert a b; decide

/-- The event `G_ω` of Theorem 62 for frame 16239 (`S, C, Q, P` and the rest `O`), with `S`
independent. -/
def s059G16239 (S C Q P : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  (∀ u ∈ S, ∀ v ∈ S, x (u, v) = false) ∧
  (∀ u ∈ C, ∀ v ∈ S, x (u, v) = false) ∧ (∀ u ∈ C, ∀ v ∈ P, x (u, v) = false) ∧
  (∀ u ∈ S, ∀ v ∈ Q, x (u, v) = false) ∧
  (∀ u, u ∉ S ∪ C → s055Sees x u S) ∧ (∀ u, s055Sees x u C) ∧
  (∀ u, u ∉ C → s055Sees x u P) ∧ (∀ u, u ∉ S → s055Sees x u Q) ∧
  (∀ v, v ∉ S ∪ C ∪ Q → ∃ u ∈ S, x (u, v) = true) ∧
  (∀ v, v ∉ S ∪ C ∪ Q ∪ P → ∃ u ∈ C, x (u, v) = true)

/-- **Theorem 62, frame 16239: a set with `G_ω` gives a partition.** -/
theorem s059_mapsOnto_16239 {x : Fin n × Fin n → Bool} {S C Q P : Finset (Fin n)}
    (hSC : Disjoint S C) (hSQ : Disjoint S Q) (hSP : Disjoint S P) (hCQ : Disjoint C Q)
    (hCP : Disjoint C P) (hQP : Disjoint Q P) (hS : S.Nonempty) (hC : C.Nonempty)
    (hQ : Q.Nonempty) (hP : P.Nonempty) (hG : s059G16239 S C Q P x)
    (hout : s059Out x (S ∪ C ∪ Q ∪ P)) :
    MapsOnto (fun u v : Fin n => x (u, v) = true) frame16239 := by
  classical
  obtain ⟨hind, hCS, hCP', hSQ', hSall, hCall, hPall, hQall, -, -⟩ := hG
  let X : Fin 4 → Finset (Fin n) := ![P, C, Q, S]
  have hX : ∀ i j, i ≠ j → Disjoint (X i) (X j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [X] at hij ⊢ <;>
      first | assumption | exact Disjoint.symm ‹_›
  have e : ∀ v i, s059toF X v = some i ↔ v ∈ X i := s059toF_eq_some hX
  have e0 : ∀ v, s059toF X v = some 0 ↔ v ∈ P := fun v => e v 0
  have e1 : ∀ v, s059toF X v = some 1 ↔ v ∈ C := fun v => e v 1
  have e2 : ∀ v, s059toF X v = some 2 ↔ v ∈ Q := fun v => e v 2
  have e3 : ∀ v, s059toF X v = some 3 ↔ v ∈ S := fun v => e v 3
  have eA : ∀ v, v ∉ S ∪ C ∪ Q ∪ P → s059toF X v = none := fun v hv => by
    refine s059toF_none fun i => ?_
    simp only [Finset.mem_union, not_or] at hv
    fin_cases i <;> simp [X, hv]
  have see : ∀ u (T : Finset (Fin n)) t, s055Sees x u T → (∀ v ∈ T, s059toF X v = t) →
      ∃ v, s059toF X v = t ∧ x (u, v) = true := fun u T t ⟨v, hv, hx⟩ hT => ⟨v, hT v hv, hx⟩
  refine s059_mapsOnto_toF _ x X hX (fun i => ?_) ?_ ?_ ?_
  · fin_cases i
    · exact hP
    · exact hC
    · exact hQ
    · exact hS
  · obtain ⟨v, hv, -⟩ := hout hS.choose
    exact ⟨v, (s059toF_eq_none hX v).1 (eA v hv)⟩
  · intro u v h
    rw [frame16239_iff, not_not] at h
    rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rw [e1] at hu; rw [e0] at hv; exact hCP' u hu v hv
    · rw [e1] at hu; rw [e3] at hv; exact hCS u hu v hv
    · rw [e3] at hu; rw [e2] at hv; exact hSQ' u hu v hv
    · rw [e3] at hu hv; exact hind u hu v hv
  · intro u t ht
    rcases t with _ | i
    · obtain ⟨v, hv, hx⟩ := hout u; exact ⟨v, eA v hv, hx⟩
    · fin_cases i
      · have hu : u ∉ C := fun hu => by rw [(e1 u).2 hu] at ht; exact absurd ht (by decide)
        exact see u _ _ (hPall u hu) fun v hv => (e0 v).2 hv
      · exact see u _ _ (hCall u) fun v hv => (e1 v).2 hv
      · have hu : u ∉ S := fun hu => by rw [(e3 u).2 hu] at ht; exact absurd ht (by decide)
        exact see u _ _ (hQall u hu) fun v hv => (e2 v).2 hv
      · have hu1 : u ∉ S := fun hu => by rw [(e3 u).2 hu] at ht; exact absurd ht (by decide)
        have hu2 : u ∉ C := fun hu => by rw [(e1 u).2 hu] at ht; exact absurd ht (by decide)
        exact see u _ _ (hSall u (by simp [hu1, hu2])) fun v hv => (e3 v).2 hv

/-! ## Frame 15831 -/

abbrev frame15831 : Option (Fin 4) → Option (Fin 4) → Prop := s017codeFrame 4 15831

lemma frame15831_iff (a b : Option (Fin 4)) :
    frame15831 a b ↔ ¬ ((a = some 0 ∧ b = some 3) ∨ (a = some 1 ∧ b = some 1) ∨
      (a = some 2 ∧ b = some 1) ∨ (a = some 3 ∧ b = some 2) ∨ (a = some 3 ∧ b = some 3)) := by
  revert a b; decide

/-- The event `G_ω` of the proof for frame 15831 (`S = P₂`, `C = P₃`, `T = P₄`), with `S`
independent. -/
def s059G15831 (S C T : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  (∀ u ∈ S, ∀ v ∈ S, x (u, v) = false) ∧
  (∀ u ∈ C, ∀ v ∈ S, x (u, v) = false) ∧ (∀ u ∈ T, ∀ v ∈ C, x (u, v) = false) ∧
  (∀ u ∈ T, ∀ v ∈ T, x (u, v) = false) ∧
  (∀ u, u ∉ S ∪ C → s055Sees x u S) ∧ (∀ u, u ∉ T → s055Sees x u C) ∧
  (∀ u ∈ S ∪ C, s055Sees x u T)

/-- **S59, frame 15831: a good set gives a partition**, with `P₁ = Z(T) \ T` and `A` the rest,
when every point sends an arrow into `P₁` and into `A` (the book derives this from the event that
every point has more than `3L` successors among the points that send no arrow into `T` and among
those that send one). -/
theorem s059_mapsOnto_15831 {x : Fin n × Fin n → Bool} {S C T : Finset (Fin n)}
    (hSC : Disjoint S C) (hST : Disjoint S T) (hCT : Disjoint C T) (hS : S.Nonempty)
    (hC : C.Nonempty) (hT : T.Nonempty) (hG : s059G15831 S C T x)
    (hP1 : ∀ u, s055Sees x u (s055Z x T \ T))
    (hA : ∀ u, s055Sees x u (S ∪ C ∪ T ∪ (s055Z x T \ T))ᶜ) :
    MapsOnto (fun u v : Fin n => x (u, v) = true) frame15831 := by
  classical
  obtain ⟨hind, hCS, hTC, hTT, hSall, hCall, hTall⟩ := hG
  set P1 := s055Z x T \ T with hP1def
  have hP1T : Disjoint P1 T := Finset.sdiff_disjoint
  have hSP : Disjoint S P1 := Finset.disjoint_left.2 fun u hu hP =>
    s055_not_mem_Z.2 (hTall u (Finset.mem_union_left _ hu)) (Finset.mem_sdiff.1 hP).1
  have hCP : Disjoint C P1 := Finset.disjoint_left.2 fun u hu hP =>
    s055_not_mem_Z.2 (hTall u (Finset.mem_union_right _ hu)) (Finset.mem_sdiff.1 hP).1
  let X : Fin 4 → Finset (Fin n) := ![P1, S, C, T]
  have hX : ∀ i j, i ≠ j → Disjoint (X i) (X j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [X] at hij ⊢ <;>
      first | assumption | exact Disjoint.symm ‹_›
  have e : ∀ v i, s059toF X v = some i ↔ v ∈ X i := s059toF_eq_some hX
  have e0 : ∀ v, s059toF X v = some 0 ↔ v ∈ P1 := fun v => e v 0
  have e1 : ∀ v, s059toF X v = some 1 ↔ v ∈ S := fun v => e v 1
  have e2 : ∀ v, s059toF X v = some 2 ↔ v ∈ C := fun v => e v 2
  have e3 : ∀ v, s059toF X v = some 3 ↔ v ∈ T := fun v => e v 3
  have eA : ∀ v, v ∈ (S ∪ C ∪ T ∪ P1)ᶜ → s059toF X v = none := fun v hv => by
    refine s059toF_none fun i => ?_
    simp only [Finset.mem_compl, Finset.mem_union, not_or] at hv
    fin_cases i <;> simp [X, hv]
  have see : ∀ u (V : Finset (Fin n)) t, s055Sees x u V → (∀ v ∈ V, s059toF X v = t) →
      ∃ v, s059toF X v = t ∧ x (u, v) = true := fun u V t ⟨v, hv, hx⟩ hV => ⟨v, hV v hv, hx⟩
  refine s059_mapsOnto_toF _ x X hX (fun i => ?_) ?_ ?_ ?_
  · fin_cases i
    · obtain ⟨v, hv, -⟩ := hP1 hS.choose; exact ⟨v, hv⟩
    · exact hS
    · exact hC
    · exact hT
  · obtain ⟨v, hv, -⟩ := hA hS.choose
    exact ⟨v, (s059toF_eq_none hX v).1 (eA v hv)⟩
  · intro u v h
    rw [frame15831_iff, not_not] at h
    rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rw [e0] at hu; rw [e3] at hv; exact s055_mem_Z.1 (Finset.mem_sdiff.1 hu).1 v hv
    · rw [e1] at hu hv; exact hind u hu v hv
    · rw [e2] at hu; rw [e1] at hv; exact hCS u hu v hv
    · rw [e3] at hu; rw [e2] at hv; exact hTC u hu v hv
    · rw [e3] at hu hv; exact hTT u hu v hv
  · intro u t ht
    rcases t with _ | i
    · exact see u _ _ (hA u) eA
    · fin_cases i
      · exact see u _ _ (hP1 u) fun v hv => (e0 v).2 hv
      · have hu1 : u ∉ S := fun hu => by rw [(e1 u).2 hu] at ht; exact absurd ht (by decide)
        have hu2 : u ∉ C := fun hu => by rw [(e2 u).2 hu] at ht; exact absurd ht (by decide)
        exact see u _ _ (hSall u (by simp [hu1, hu2])) fun v hv => (e1 v).2 hv
      · have hu : u ∉ T := fun hu => by rw [(e3 u).2 hu] at ht; exact absurd ht (by decide)
        exact see u _ _ (hCall u hu) fun v hv => (e2 v).2 hv
      · have hu0 : u ∉ P1 := fun hu => by rw [(e0 u).2 hu] at ht; exact absurd ht (by decide)
        refine see u _ _ ?_ fun v hv => (e3 v).2 hv
        by_cases hSC' : u ∈ S ∪ C
        · exact hTall u hSC'
        · by_cases huT : u ∈ T
          · rw [(e3 u).2 huT] at ht; exact absurd ht (by decide)
          · exact s055_not_mem_Z.1 fun hZ => hu0 (Finset.mem_sdiff.2 ⟨hZ, huT⟩)

/-! ## The reduction to the second moment of `W` -/

section Reduction

variable {p : ℝ} {F : Type*}

/-- The second-moment ratio `E[W²]/E[W]²` of the number `W` of `k`-sets `S` with `Good S`. -/
noncomputable def s059ratioW (p : ℝ) (n k : ℕ)
    (Good : Finset (Fin n) → (Fin n × Fin n → Bool) → Prop) : ℝ :=
  (∑ S ∈ (univ : Finset (Fin n)).powersetCard k, ∑ S' ∈ (univ : Finset (Fin n)).powersetCard k,
      pr p (fun x => Good S x ∧ Good S' x)) /
    (∑ S ∈ (univ : Finset (Fin n)).powersetCard k, pr p (Good S)) ^ 2

/-- **The reduction of Theorem 62**, with any auxiliary event `D` (for Theorem 62: every point
has a successor outside every `t`-set): if a good `k`-set gives a partition on `D`, `E W > 0`,
`E[W²]/E[W]² → 1` and `Pr(not D) → 0`, the frame is present. -/
theorem s059_present_of_W_event (hp0 : 0 < p) (hp1 : p < 1) (RF : F → F → Prop)
    (Good : (n : ℕ) → Finset (Fin n) → (Fin n × Fin n → Bool) → Prop) (k : ℕ → ℕ)
    (D : (n : ℕ) → (Fin n × Fin n → Bool) → Prop)
    (hmap : ∀ᶠ n in atTop, ∀ x (S : Finset (Fin n)), S.card = k n → Good n S x →
      D n x → MapsOnto (fun u v : Fin n => x (u, v) = true) RF)
    (hpos : ∀ᶠ n : ℕ in atTop,
      0 < ∑ S ∈ (univ : Finset (Fin n)).powersetCard (k n), pr p (Good n S))
    (hsm : Tendsto (fun n => s059ratioW p n (k n) (Good n)) atTop (𝓝 1))
    (hD : Tendsto (fun n => pr p (fun x : Fin n × Fin n → Bool => ¬ D n x)) atTop (𝓝 0)) :
    Modal.Present p RF := by
  classical
  have hbound : ∀ᶠ n : ℕ in atTop,
      pr p (fun x : Fin n × Fin n → Bool =>
        ¬ MapsOnto (fun u v : Fin n => x (u, v) = true) RF) ≤
      (s059ratioW p n (k n) (Good n) - 1) + pr p (fun x : Fin n × Fin n → Bool => ¬ D n x) := by
    filter_upwards [hmap, hpos] with n hm hps
    let Y : (Fin n × Fin n → Bool) → ℝ := fun x =>
      ∑ S ∈ (univ : Finset (Fin n)).powersetCard (k n), if Good n S x then (1 : ℝ) else 0
    have hEY : ex p Y = ∑ S ∈ (univ : Finset (Fin n)).powersetCard (k n), pr p (Good n S) := by
      simp only [Y]; rw [s055_ex_sum]
      exact Finset.sum_congr rfl fun S _ => s055_ex_ind _
    have hEY2 : ex p (fun x => Y x ^ 2) =
        ∑ S ∈ (univ : Finset (Fin n)).powersetCard (k n),
          ∑ S' ∈ (univ : Finset (Fin n)).powersetCard (k n),
            pr p (fun x => Good n S x ∧ Good n S' x) := by
      have : ∀ x, Y x ^ 2 = ∑ S ∈ (univ : Finset (Fin n)).powersetCard (k n),
          ∑ S' ∈ (univ : Finset (Fin n)).powersetCard (k n),
            if (Good n S x ∧ Good n S' x) then (1 : ℝ) else 0 := by
        intro x
        simp only [Y, sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun S' _ => ?_
        by_cases h1 : Good n S x <;> by_cases h2 : Good n S' x <;> simp [h1, h2]
      simp only [this]
      rw [s055_ex_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [s055_ex_sum]
      exact Finset.sum_congr rfl fun S' _ => s055_ex_ind _
    have hY := pr_eq_zero_le hp0.le hp1.le Y (by rw [hEY]; exact hps)
    rw [hEY, hEY2] at hY
    have hsub : ∀ x : Fin n × Fin n → Bool,
        ¬ MapsOnto (fun u v : Fin n => x (u, v) = true) RF →
        Y x = 0 ∨ ¬ D n x := by
      intro x hx
      by_contra h
      push Not at h
      obtain ⟨hY0, hD⟩ := h
      obtain ⟨S, hS, hG⟩ : ∃ S ∈ (univ : Finset (Fin n)).powersetCard (k n), Good n S x := by
        by_contra hno
        push Not at hno
        exact hY0 (Finset.sum_eq_zero fun S hS => by simp [hno S hS])
      exact hx (hm x S (Finset.mem_powersetCard.1 hS).2 hG hD)
    refine (pr_mono hp0.le hp1.le hsub).trans ((pr_or_le hp0.le hp1.le _ _).trans ?_)
    unfold s059ratioW
    linarith
  unfold Modal.Present
  have hlim : Tendsto (fun n : ℕ => (s059ratioW p n (k n) (Good n) - 1) +
      pr p (fun x : Fin n × Fin n → Bool => ¬ D n x)) atTop (𝓝 0) := by
    simpa using (hsm.sub_const 1).add hD
  have hnot : Tendsto (fun n => pr p (fun x : Fin n × Fin n → Bool =>
      ¬ MapsOnto (fun u v : Fin n => x (u, v) = true) RF)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun n => pr_nonneg hp0.le hp1.le _) hbound
  have e : ∀ n, prob p (fun E : Config n => MapsOnto (rel E) RF) =
      1 - pr p (fun x : Fin n × Fin n → Bool =>
        ¬ MapsOnto (fun u v : Fin n => x (u, v) = true) RF) := by
    intro n
    rw [prob_eq_pr]
    have := pr_add_not (p := p) (fun x : Fin n × Fin n → Bool =>
      MapsOnto (fun u v : Fin n => x (u, v) = true) RF)
    have h' : pr p (fun x : Fin n × Fin n → Bool =>
        MapsOnto (rel (fun u v => x (u, v))) RF) =
        pr p (fun x : Fin n × Fin n → Bool =>
          MapsOnto (fun u v : Fin n => x (u, v) = true) RF) := rfl
    linarith
  simp only [e]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hnot

/-- **The reduction of Theorem 62**: if a good `k`-set gives a partition whenever every point
has a successor outside every `t`-set (`Deg t` of S45), `E W > 0`, `E[W²]/E[W]² → 1` and
`n C(n,t) q^{n-t} → 0`, the frame is present. -/
theorem s059_present_of_W (hp0 : 0 < p) (hp1 : p < 1) (RF : F → F → Prop)
    (Good : (n : ℕ) → Finset (Fin n) → (Fin n × Fin n → Bool) → Prop) (k t : ℕ → ℕ)
    (hmap : ∀ᶠ n in atTop, ∀ x (S : Finset (Fin n)), S.card = k n → Good n S x →
      Modal.S045.Deg (t n) x → MapsOnto (fun u v : Fin n => x (u, v) = true) RF)
    (hpos : ∀ᶠ n : ℕ in atTop,
      0 < ∑ S ∈ (univ : Finset (Fin n)).powersetCard (k n), pr p (Good n S))
    (hsm : Tendsto (fun n => s059ratioW p n (k n) (Good n)) atTop (𝓝 1))
    (hdeg : Tendsto (fun n : ℕ => (n : ℝ) * n.choose (t n) * (1 - p) ^ (n - t n)) atTop
      (𝓝 0)) :
    Modal.Present p RF :=
  s059_present_of_W_event hp0 hp1 RF Good k (fun n x => Modal.S045.Deg (t n) x) hmap hpos hsm
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdeg
      (Eventually.of_forall fun _ => pr_nonneg hp0.le hp1.le _)
      (Eventually.of_forall fun n => Modal.S045.pr_not_deg_le hp0.le hp1.le (t n)))

/-- From `Deg t` (a successor outside every `t`-set) to a successor outside a set of at most
`t` points (`t ≤ n`). -/
lemma s059_out_of_deg {x : Fin n × Fin n → Bool} {t : ℕ} (ht : t ≤ n)
    (hD : Modal.S045.Deg t x) (V : Finset (Fin n)) (hV : V.card ≤ t) : s059Out x V := by
  intro u
  obtain ⟨W, hVW, hW⟩ := Finset.exists_superset_card_eq hV (by simpa using ht)
  obtain ⟨v, hv, hx⟩ := hD u W (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hW⟩)
  exact ⟨v, fun h => hv (hVW h), hx⟩

end Reduction

/-! ## The degree term at `p = 1/2` -/

/-- `n C(n,t) 2^{-(n-t)} → 0` when `t ≤ 8L`. -/
theorem s059_deg_tendsto_half (t : ℕ → ℕ) (ht : ∀ᶠ n : ℕ in atTop, (t n : ℝ) ≤ 8 * s059L n) :
    Tendsto (fun n : ℕ => (n : ℝ) * n.choose (t n) * (1 - 1 / 2 : ℝ) ^ (n - t n)) atTop
      (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => by positivity) ?_
  filter_upwards [ht, s059_eventually_L3] with n htn hL
  obtain ⟨hn, hL1, hL3, hnL, -⟩ := hL
  set L := s059L n with hLdef
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have htn' : t n ≤ n := by
    have : (t n : ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  have hch : (n.choose (t n) : ℝ) ≤ (n : ℝ) ^ (t n) := by
    exact_mod_cast Nat.choose_le_pow n (t n)
  have hq : (1 - 1 / 2 : ℝ) ^ (n - t n) = (2 : ℝ) ^ (-((n : ℝ) - t n)) := by
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, s059_half_pow, Nat.cast_sub htn']
  have hnL : (n : ℝ) = (2 : ℝ) ^ L := (s059_two_pow_L hn).symm
  have hpow : (n : ℝ) ^ (t n) = (2 : ℝ) ^ (L * t n) := by
    rw [hnL, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  calc (n : ℝ) * n.choose (t n) * (1 - 1 / 2 : ℝ) ^ (n - t n)
      ≤ (n : ℝ) * (n : ℝ) ^ (t n) * (2 : ℝ) ^ (-((n : ℝ) - t n)) := by
        rw [hq]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hch hn0.le) (by positivity)
    _ = (2 : ℝ) ^ (L + L * t n + -((n : ℝ) - t n)) := by
        rw [hpow, Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), ← hnL]
    _ ≤ (2 : ℝ) ^ (-L) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have h1 : L * t n ≤ 8 * L ^ 2 := by nlinarith
        have h2 : 16 * L ^ 2 ≤ n := by nlinarith
        nlinarith
    _ = ((n : ℝ))⁻¹ := by rw [Real.rpow_neg (by norm_num), ← hnL]

/-! ## Theorem 62 and frame 15831: the statements -/

/-- `W` for frame 30639: `S` (independent) admits sets `C, B, P` of sizes `c, b, j` with
`G_ω`. -/
def s059W30639 (c b j : ℕ) (S : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  ∃ C B P : Finset (Fin n), C.card = c ∧ B.card = b ∧ P.card = j ∧ Disjoint S C ∧
    Disjoint S B ∧ Disjoint S P ∧ Disjoint C B ∧ Disjoint C P ∧ Disjoint B P ∧
    s059G30639 S C B P x

/-- `W` for frame 16239. -/
def s059W16239 (c r j : ℕ) (S : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  ∃ C Q P : Finset (Fin n), C.card = c ∧ Q.card = r ∧ P.card = j ∧ Disjoint S C ∧
    Disjoint S Q ∧ Disjoint S P ∧ Disjoint C Q ∧ Disjoint C P ∧ Disjoint Q P ∧
    s059G16239 S C Q P x

lemma s059_card_union4_le (A B C D : Finset (Fin n)) :
    (A ∪ B ∪ C ∪ D).card ≤ A.card + B.card + C.card + D.card := by
  have h1 := Finset.card_union_le (A ∪ B ∪ C) D
  have h2 := Finset.card_union_le (A ∪ B) C
  have h3 := Finset.card_union_le A B
  omega

/-- **Theorem 62, frame 30639**, reduced to the second moment of `W` (any `p`): for sizes with
`k + c + b + j ≤ n`, if `E W > 0`, `E[W²]/E[W]² → 1` (Lemma 63 and the ranges of Theorem 62,
**hypotheses**) and `n C(n,t) q^{n-t} → 0` for `t = k + c + b + j`, frame 30639 is present. -/
theorem s059_present30639 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k c b j : ℕ → ℕ)
    (hsz : ∀ᶠ n : ℕ in atTop, 1 ≤ k n ∧ 1 ≤ c n ∧ 1 ≤ b n ∧ 1 ≤ j n ∧
      k n + c n + b n + j n ≤ n)
    (hpos : ∀ᶠ n : ℕ in atTop, 0 < ∑ S ∈ (univ : Finset (Fin n)).powersetCard (k n),
      pr p (s059W30639 (c n) (b n) (j n) S))
    (hsm : Tendsto (fun n => s059ratioW p n (k n) (s059W30639 (c n) (b n) (j n))) atTop (𝓝 1))
    (hdeg : Tendsto (fun n : ℕ => (n : ℝ) * n.choose (k n + c n + b n + j n) *
      (1 - p) ^ (n - (k n + c n + b n + j n))) atTop (𝓝 0)) :
    Modal.Present p frame30639 := by
  refine s059_present_of_W hp0 hp1 frame30639 (fun n S x => s059W30639 (c n) (b n) (j n) S x)
    k (fun n => k n + c n + b n + j n) ?_ hpos hsm hdeg
  filter_upwards [hsz] with n h x S hSk hW hD
  obtain ⟨C, B, P, hC, hB, hP, d1, d2, d3, d4, d5, d6, hG⟩ := hW
  have ne : ∀ X : Finset (Fin n), 1 ≤ X.card → X.Nonempty := fun X hX => by
    rw [← Finset.card_pos]; omega
  refine s059_mapsOnto_30639 d1 d2 d3 d4 d5 d6 (ne S (by omega)) (ne C (by omega))
    (ne B (by omega)) (ne P (by omega)) hG (s059_out_of_deg h.2.2.2.2 hD _ ?_)
  have := s059_card_union4_le S C B P
  omega

/-- **Theorem 62, frame 16239**, reduced to the second moment of `W` (any `p`). -/
theorem s059_present16239 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k c r j : ℕ → ℕ)
    (hsz : ∀ᶠ n : ℕ in atTop, 1 ≤ k n ∧ 1 ≤ c n ∧ 1 ≤ r n ∧ 1 ≤ j n ∧
      k n + c n + r n + j n ≤ n)
    (hpos : ∀ᶠ n : ℕ in atTop, 0 < ∑ S ∈ (univ : Finset (Fin n)).powersetCard (k n),
      pr p (s059W16239 (c n) (r n) (j n) S))
    (hsm : Tendsto (fun n => s059ratioW p n (k n) (s059W16239 (c n) (r n) (j n))) atTop (𝓝 1))
    (hdeg : Tendsto (fun n : ℕ => (n : ℝ) * n.choose (k n + c n + r n + j n) *
      (1 - p) ^ (n - (k n + c n + r n + j n))) atTop (𝓝 0)) :
    Modal.Present p frame16239 := by
  refine s059_present_of_W hp0 hp1 frame16239 (fun n S x => s059W16239 (c n) (r n) (j n) S x)
    k (fun n => k n + c n + r n + j n) ?_ hpos hsm hdeg
  filter_upwards [hsz] with n h x S hSk hW hD
  obtain ⟨C, Q, P, hC, hQ, hP, d1, d2, d3, d4, d5, d6, hG⟩ := hW
  have ne : ∀ X : Finset (Fin n), 1 ≤ X.card → X.Nonempty := fun X hX => by
    rw [← Finset.card_pos]; omega
  refine s059_mapsOnto_16239 d1 d2 d3 d4 d5 d6 (ne S (by omega)) (ne C (by omega))
    (ne Q (by omega)) (ne P (by omega)) hG (s059_out_of_deg h.2.2.2.2 hD _ ?_)
  have := s059_card_union4_le S C Q P
  omega

/-- **Theorem 62 at `p = 1/2`**, reduced to the second moments of `W` (Lemma 63 and the ranges
of Theorem 62): for sizes with total at most `8L` (the book's are at most `6L + 4`), if
`E W > 0` and `E[W²]/E[W]² → 1` for each frame, frames 30639 and 16239 are present. -/
theorem s059_S062_half (k c b j k' c' r j' : ℕ → ℕ)
    (hsz : ∀ᶠ n : ℕ in atTop, 1 ≤ k n ∧ 1 ≤ c n ∧ 1 ≤ b n ∧ 1 ≤ j n ∧
      ((k n + c n + b n + j n : ℕ) : ℝ) ≤ 8 * s059L n)
    (hsz' : ∀ᶠ n : ℕ in atTop, 1 ≤ k' n ∧ 1 ≤ c' n ∧ 1 ≤ r n ∧ 1 ≤ j' n ∧
      ((k' n + c' n + r n + j' n : ℕ) : ℝ) ≤ 8 * s059L n)
    (hpos : ∀ᶠ n : ℕ in atTop, 0 < ∑ S ∈ (univ : Finset (Fin n)).powersetCard (k n),
      pr (1 / 2) (s059W30639 (c n) (b n) (j n) S))
    (hsm : Tendsto (fun n => s059ratioW (1 / 2) n (k n) (s059W30639 (c n) (b n) (j n))) atTop
      (𝓝 1))
    (hpos' : ∀ᶠ n : ℕ in atTop, 0 < ∑ S ∈ (univ : Finset (Fin n)).powersetCard (k' n),
      pr (1 / 2) (s059W16239 (c' n) (r n) (j' n) S))
    (hsm' : Tendsto (fun n => s059ratioW (1 / 2) n (k' n) (s059W16239 (c' n) (r n) (j' n)))
      atTop (𝓝 1)) :
    Modal.Present (1 / 2) frame30639 ∧ Modal.Present (1 / 2) frame16239 := by
  have hle : ∀ m : ℕ → ℕ, (∀ᶠ n : ℕ in atTop, (m n : ℝ) ≤ 8 * s059L n) →
      ∀ᶠ n : ℕ in atTop, m n ≤ n := fun m hm => by
    filter_upwards [hm, s059_eventually_L3] with n h1 h2
    obtain ⟨-, hL, -, hnL, -⟩ := h2
    have : (m n : ℝ) ≤ n := by linarith
    exact_mod_cast this
  constructor
  · refine s059_present30639 (by norm_num) (by norm_num) k c b j ?_ hpos hsm
      (s059_deg_tendsto_half _ (hsz.mono fun n h => h.2.2.2.2))
    filter_upwards [hsz, hle (fun n => k n + c n + b n + j n) (hsz.mono fun n h => h.2.2.2.2)]
      with n h1 h2
    exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h2⟩
  · refine s059_present16239 (by norm_num) (by norm_num) k' c' r j' ?_ hpos' hsm'
      (s059_deg_tendsto_half _ (hsz'.mono fun n h => h.2.2.2.2))
    filter_upwards [hsz', hle (fun n => k' n + c' n + r n + j' n) (hsz'.mono fun n h => h.2.2.2.2)]
      with n h1 h2
    exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h2⟩

/-- The book's event for frame 15831: for every `y`-set `T` and every point `u`, `u` has more
than `m` successors among the points that send no arrow into `T`, and more than `m` among
those that send one. -/
def s059E15831 (y m : ℕ) (x : Fin n × Fin n → Bool) : Prop :=
  ∀ T : Finset (Fin n), T.card = y → ∀ u,
    m < ((s055Z x T).filter fun v => x (u, v) = true).card ∧
    m < ((s055Z x T)ᶜ.filter fun v => x (u, v) = true).card

/-- `W` for frame 15831: `S` (independent) admits sets `C, T` of sizes `c, y` with `G_ω`. -/
def s059W15831 (c y : ℕ) (S : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  ∃ C T : Finset (Fin n), C.card = c ∧ T.card = y ∧ Disjoint S C ∧ Disjoint S T ∧
    Disjoint C T ∧ s059G15831 S C T x

/-- **S59, frame 15831**, reduced (any `p`): for sizes `k, c, y ≥ 1` and `m ≥ max(y, k + c)`, if
`E W > 0`, `E[W²]/E[W]² → 1` (Theorem 125, **hypothesis**) and the book's event
`s059E15831 y m` has probability tending to `1` (**hypothesis**), frame 15831 is present. -/
theorem s059_present15831 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k c y m : ℕ → ℕ)
    (hsz : ∀ᶠ n : ℕ in atTop, 1 ≤ k n ∧ 1 ≤ c n ∧ 1 ≤ y n ∧ y n ≤ m n ∧ k n + c n ≤ m n)
    (hpos : ∀ᶠ n : ℕ in atTop, 0 < ∑ S ∈ (univ : Finset (Fin n)).powersetCard (k n),
      pr p (s059W15831 (c n) (y n) S))
    (hsm : Tendsto (fun n => s059ratioW p n (k n) (s059W15831 (c n) (y n))) atTop (𝓝 1))
    (hT : Tendsto (fun n => pr p (fun x : Fin n × Fin n → Bool => ¬ s059E15831 (y n) (m n) x))
      atTop (𝓝 0)) :
    Modal.Present p frame15831 := by
  classical
  refine s059_present_of_W_event hp0 hp1 frame15831 (fun n S x => s059W15831 (c n) (y n) S x)
    k (fun n x => s059E15831 (y n) (m n) x) ?_ hpos hsm hT
  filter_upwards [hsz] with n h x S hSk hW hE
  obtain ⟨C, T, hC, hT', d1, d2, d3, hG⟩ := hW
  have ne : ∀ X : Finset (Fin n), 1 ≤ X.card → X.Nonempty := fun X hX => by
    rw [← Finset.card_pos]; omega
  refine s059_mapsOnto_15831 d1 d2 d3 (ne S (by omega)) (ne C (by omega)) (ne T (by omega))
    hG ?_ ?_
  · intro u
    have h1 := (hE T hT' u).1
    by_contra hno
    have hsub : ((s055Z x T).filter fun v => x (u, v) = true) ⊆ T := by
      intro v hv
      rw [Finset.mem_filter] at hv
      by_contra hvT
      exact hno ⟨v, Finset.mem_sdiff.2 ⟨hv.1, hvT⟩, hv.2⟩
    have := Finset.card_le_card hsub
    omega
  · intro u
    have h2 := (hE T hT' u).2
    by_contra hno
    have hsub : ((s055Z x T)ᶜ.filter fun v => x (u, v) = true) ⊆ S ∪ C := by
      intro v hv
      rw [Finset.mem_filter, Finset.mem_compl] at hv
      by_contra hvSC
      refine hno ⟨v, ?_, hv.2⟩
      simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff, not_or] at hvSC ⊢
      refine ⟨⟨⟨hvSC.1, hvSC.2⟩, ?_⟩, fun h => hv.1 h.1⟩
      intro hvT
      -- a point of `T` sends no arrow into `T`
      exact hv.1 (s055_mem_Z.2 fun w hw => hG.2.2.2.1 v hvT w hw)
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le S C)
    omega

end Modal.Random
