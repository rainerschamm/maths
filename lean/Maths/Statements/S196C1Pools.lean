import Maths.Statements.S196C1

/-!
# S196, stage 3: the events `S_i` are independent, and few pools fail (monograph Theorem 10.25,
`thm:axiom-share-upper`, Step 1 of the proof of (a), after Claim 1)

Notation of `S196Plan.lean`: pools `pl : s196Pools k b d` (pairwise disjoint `P i`, `Q` disjoint
from all of them), `V_i = Q ∪ P_i` (`s196V`), the event `S_i` (`s196S`), the arrows of a pool
`s196Kpool Q P` (inside `P`, and between `P` and `Q` in both directions).

* `s196_data_pool`: for `T ⊆ P` and `w ∈ Q ∪ P`, the data `(a_w, M_w)` of `w` relative to `T`
  depend only on the arrows of the pool.
* `s196_cand_congr`: a candidate (`s196Cand`, (G1ᵢ) and (G2ᵢ)) depends only on the data of the
  points of `V` (for `Q ⊆ V`).
* `s196_SDep` (discharges the plan's `s196SDep`): `S` depends only on `s196Kpool Q P`. (The
  hypothesis `Disjoint P Q` of the plan is not used.)
* `s196_Kpool_disj`: the arrow sets of two different pools are disjoint.
* `s196_poolsFail` (discharges the plan's `s196PoolsFail`): if every `S_i` fails with
  probability at most `ε₁`, then at least `n` of them fail with probability at most
  `C(b, n) ε₁ⁿ` (by `s196_pools`, which replaces the book's Hoeffding bound).

**Deviation from the book.** The book: "the events `S_1, …, S_b` are independent with probability
at least `1/2` each, so by Hoeffding's inequality fewer than `b/3` hold with probability at most
`e^{-b/18}`". Here the independence is the disjointness of the arrow sets together with
`s196_pools` (a union bound over the `n`-sets of failing pools), so the bound is `C(b,n) ε₁ⁿ`.
With `n = ⌈2b/3⌉` this is small only when `ε₁` is well below `1/2` (for instance
`C(b,n) ε₁ⁿ ≤ (2^{3/2} ε₁)^{2b/3}`, small for `ε₁ ≤ 1/8`); Claim 1 gives `ε₁ → 0`, so this is
no restriction (stage 6).

**Not formalised** here: the choice of `ε₁` and `n` (stage 6).

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Real Modal.Random

variable {k : ℕ}

/-- The data of a point of `Q ∪ P` relative to `T ⊆ P` depend only on the arrows of the pool. -/
lemma s196_data_pool {Q P T : Finset (Fin k)} (hTP : T ⊆ P) {e e' : Fin k × Fin k → Bool}
    (h : ∀ i ∈ s196Kpool Q P, e i = e' i) {w : Fin k} (hw : w ∈ Q ∪ P) :
    s172Data T e w = s172Data T e' w := by
  by_cases hwT : w ∈ T
  · simp [s172Data, hwT]
  · refine s172_data_dep hwT fun i hi => h i ?_
    simp only [s172Kw, Set.mem_ofPred_eq] at hi
    simp only [s196Kpool, Set.mem_ofPred_eq]
    rcases mem_union.1 hw with hwQ | hwP
    · rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr (Or.inr ⟨h1 ▸ hwQ, hTP h2⟩)
      · exact Or.inr (Or.inl ⟨hTP h1, h2 ▸ hwQ⟩)
    · rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1 ▸ hwP, hTP h2⟩
      · exact Or.inl ⟨hTP h1, h2 ▸ hwP⟩

/-- A candidate depends only on the data of the points of `V`. -/
lemma s196_cand_congr {Q V T : Finset (Fin k)} (hQV : Q ⊆ V) {j g r : ℕ}
    {e e' : Fin k × Fin k → Bool} (h : ∀ w ∈ V, s172Data T e w = s172Data T e' w) :
    s196Cand Q V T j g r e ↔ s196Cand Q V T j g r e' := by
  have hC : ∀ a s, s196CXQ Q T (s172Data T e) a s = s196CXQ Q T (s172Data T e') a s := by
    intro a s
    ext w
    by_cases hw : w ∈ Q
    · simp [s196CXQ, s172CX, hw, h w (hQV hw)]
    · simp [s196CXQ, s172CX, hw]
  have hU : ∀ a, s172U T j (s172Data T e) a ∩ V = s172U T j (s172Data T e') a ∩ V := by
    intro a
    ext w
    by_cases hw : w ∈ V
    · simp [s172U, hw, h w hw]
    · simp [hw]
  have h1 : s196G1V V T (s172Data T e) ↔ s196G1V V T (s172Data T e') := by
    unfold s196G1V s172Bad
    exact forall₂_congr fun w hw => by rw [h w hw]
  unfold s196Cand s196G2loc
  simp only [hC, hU, h1]

/-- **`S` depends only on the arrows of its pool** (the plan's `s196SDep`). -/
theorem s196_SDep : s196SDep := by
  intro k Q P t j g r _ e e' h
  unfold s196S
  exact exists_congr fun T => and_congr_right fun hT =>
    s196_cand_congr subset_union_left fun w hw =>
      s196_data_pool (mem_powersetCard.1 hT).1 h hw

/-- The arrow sets of two different pools are disjoint. -/
lemma s196_Kpool_disj {Q P P' : Finset (Fin k)} (hPP : Disjoint P P') (hPQ : Disjoint P Q)
    (hP'Q : Disjoint P' Q) : Disjoint (s196Kpool Q P) (s196Kpool Q P') := by
  refine Set.disjoint_left.2 fun x h1 h2 => ?_
  simp only [s196Kpool, Set.mem_ofPred_eq] at h1 h2
  have e1 := disjoint_left.1 hPP
  have e2 := disjoint_left.1 hPQ
  have e3 := disjoint_left.1 hP'Q
  rcases h1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
    rcases h2 with ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
    first
    | exact e1 a1 b1
    | exact e2 a1 b1
    | exact e3 b1 a1
    | exact e1 a2 b2

open Classical in
/-- **Few pools fail** (the plan's `s196PoolsFail`). -/
theorem s196_poolsFail : s196PoolsFail := by
  intro k b d pl t j g r n ε₁ hε
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hhalf1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have h := s196_pools (univ : Finset (Fin b))
    (fun i e => s196S pl.Q (s196V pl i) (pl.P i) t j g r e)
    (fun i => s196Kpool pl.Q (pl.P i))
    (fun i _ => s196_SDep k pl.Q (pl.P i) t j g r (pl.disj_Q i))
    (fun i _ i' _ hne => s196_Kpool_disj (pl.disj_P i i' hne) (pl.disj_Q i) (pl.disj_Q i'))
    (fun i _ => hε i) n
  rw [card_univ, Fintype.card_fin] at h
  refine (pr_mono hhalf hhalf1 fun e he => ?_).trans h
  obtain ⟨I, hI, hIc⟩ := exists_subset_card_eq he
  exact ⟨I, mem_powersetCard.2 ⟨subset_univ _, hIc⟩, fun i hi => (mem_filter.1 (hI hi)).2⟩

end Modal
