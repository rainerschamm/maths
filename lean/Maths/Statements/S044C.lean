import Maths.Random.S044CMain
import Maths.Statements.S041

/-!
# S44 = monograph Theorem 7.10 (one link of precise size), in general

**The book.** Suppose (C1) and (C2) of Theorem 42 hold, and (C3) holds for all points except
two, `r` and `t`, where `r` is a root with a loop and `t` its only child, and `t` has exactly
one child `c`. Then the frame is present, for every `0 < p < 1`.

**Verified here** (every fixed `0 < p < 1`, the limit `Pr(ℱ-partition) → 1` only):

* `S044C`: the theorem, with the hypotheses read as follows (central point `x`, `Child c t`
  the book's "`c` is a child of `t`": `c ≠ t` non-central and `c ↛ t`): (C1) at most one
  parent and no point its own ancestor; (C2) a non-central point without a loop is a root with
  a child; (C3) for every point `t' ∉ {r, t}` with a child; `r` is a root with a loop; the
  children of `r` are exactly `t`; the children of `t` are exactly `c`; **and `c` has a child**.
  The last hypothesis is the book's "(C3) fails at `t`": a point whose only child is `c` has a
  leaf child unless `c` has children, so if `c` had none, (C3) would hold at `t`.
* `S044C_chi`: `P_n(χ_ℱ) → 0` under the same hypotheses.
* `S044C_48623`: frame `48623` (the only frame the source names for Theorem 44) as an instance,
  its hypotheses by `decide` (`S044C_48623_hyp`).

**Proof** (`Maths/Random/S044C*.lean`): the front end of `S044B` (`M` candidates `S^j` of
`k_r` points in `V*`, the first successful one the cluster of `r`, `T = Z(S)` of exactly `k*`
points the cluster of `t`, `C = Z(T)` with `(2/5)qL ≤ |C| ≤ (19/20)L`) and as back end the
construction of Lemma 43 on the region `Y = W \ T` for the frame `ℱ⁻ = ℱ \ {r, t}`, in which
`c` is a seed point with a loop whose seed is `C` (`S044CBack`, `S044CBackProb`, `S044CInd`).
The points of `V*` outside `S` go to the leaf child of `c` chosen by the construction if they
send no arrow into `C`, and to the central point otherwise (`S044CGlue`). The seeds of the
other seed points are found as in Theorem 42, in their blocks inside `W` (`S044CPresent`,
`S044CMain`).

## How the proof differs from the book's

* The book gives this proof in a few lines ("as in Theorem 42, with the cluster of `c`
  given"). Lemma 43 is redone for a seed `C` of `c` whose size is only known to lie in the
  window, not equal to the common size `k` of the other seeds (`s044c_good`, new bad events
  `s044c_BadC`: a seed point missing `C`, a point of `Z(C)` that is also in a large cluster
  of another seed point, too many points of a reservoir missing `C`).
* The back end is read on the induced frame on `Y`, transported to `Fin |Y|` (`s044c_res`):
  the random arrows inside `Y` are again independent with probability `p` (`s044c_pr_res`).
* Two events are added that the book does not mention: `E1`, some point of the seeds of the
  other seed points misses a candidate (it could then lie in `T`), and `E2`, it misses `T`
  (it would then lie in `C`). Both have probability `O(M L² q^{k_r})`, `O(M L² q^{k*})`.
* The points of `V*` and `T` must send an arrow into every cluster of `ℱ⁻` except `c`'s, and
  those of `S ∪ T` also into `C` (`s044c_Back`, a union bound over the cores of the clusters,
  read in the stage that fixes them).
* The constant `M` of Lemma 43 (the bound on the points of a reservoir that miss a seed) is
  enlarged to `MU ≈ √n + 2 n q^{cl}`, since `C` may be as small as `(2/5) q L` points.
* The seeds of the other seed points are drawn from the blocks `W_y` of Theorem 42 without the
  candidates, and their size is Lemma 43's `k = kS p ℱ⁻ n`, so `|C| ≤ (19/20) L ≤ k`.
-/

namespace Modal.S044C

open Modal Modal.Random Modal.Paths Modal.S041 Finset Filter Topology

open scoped Classical

variable {F : Type*} [Fintype F] [DecidableEq F] {RF : F → F → Prop} {p : ℝ}

lemma s044c_child_iff {r t : F} {x a b : s044c_Fm r t} :
    Child (s044c_RFm RF r t) x a b ↔ Child RF x.1 a.1 b.1 := by
  unfold Child s044c_RFm
  simp only [ne_eq, Subtype.ext_iff]

/-- **S44 = Theorem 7.10 (one link of precise size)**, every `0 < p < 1`. -/
theorem S044C (hp0 : 0 < p) (hp1 : p < 1) {x r t c : F} (hx : IsCentral RF x)
    (C1a : ∀ a b b', Child RF x a b → Child RF x a b' → b = b')
    (C1b : ∀ y, ¬ Relation.TransGen (fun b a => Child RF x a b) y y)
    (C2 : ∀ y, y ≠ x → ¬ RF y y → (∀ b, ¬ Child RF x y b) ∧ ∃ a, Child RF x a y)
    (C3 : ∀ b a, b ≠ r → b ≠ t → Child RF x a b →
      ∃ l, Child RF x l b ∧ ∀ d, ¬ Child RF x d l)
    (hrl : RF r r) (hrroot : ∀ b, ¬ Child RF x r b)
    (hrch : ∀ a, Child RF x a r ↔ a = t) (htch : ∀ a, Child RF x a t ↔ a = c)
    (hcch : ∃ d, Child RF x d c) :
    Present p RF := by
  have htr' : Child RF x t r := (hrch t).2 rfl
  have hct : Child RF x c t := (htch c).2 rfl
  have hrx : r ≠ x := htr'.2.1
  have htx : t ≠ x := htr'.1
  have htr : t ≠ r := htr'.2.2.1
  have hcx : c ≠ x := hct.1
  have hcr : c ≠ r := fun e => hrroot t (e ▸ hct)
  have hct' : c ≠ t := hct.2.2.1
  -- a child has a loop
  have hloop : ∀ a b, Child RF x a b → RF a a := by
    intro a b hab
    by_contra hl
    exact (C2 a hab.1 hl).1 b hab
  -- the arrows: `¬ Child a b` gives `a → b`
  have harr : ∀ a b, (∃ b', Child RF x a b') ∨ a = x ∨ RF a a → ¬ Child RF x a b → RF a b := by
    intro a b ha hab
    by_cases hax : a = x
    · rw [hax]; exact (hx.2 b).1
    by_cases hbx : b = x
    · rw [hbx]; exact (hx.2 a).2
    by_cases hab' : a = b
    · rw [← hab']
      rcases ha with ⟨b', hb'⟩ | h | h
      · exact hloop a b' hb'
      · exact absurd h hax
      · exact h
    by_contra hno
    exact hab ⟨hax, hbx, hab', hno⟩
  -- the frame without `r` and `t`
  let H := s044c_Fm r t
  have : Nonempty H := ⟨⟨x, hrx.symm, htx.symm⟩⟩
  set xm : H := ⟨x, hrx.symm, htx.symm⟩ with hxm
  have hxm' : IsCentral (s044c_RFm RF r t) xm :=
    ⟨hx.1, fun u => ⟨(hx.2 u.1).1, (hx.2 u.1).2⟩⟩
  have hnr : ∀ a, ¬ Child RF x r a := hrroot
  have hpar_r : ∀ a b, Child RF x a b → a ≠ r := fun a b h e => hrroot b (e ▸ h)
  have hpar_t : ∀ a b, Child RF x a b → b ≠ r → a ≠ t := fun a b h hb e =>
    hb (C1a t b r (e ▸ h) htr')
  have C1a' : ∀ a b b' : H, Child (s044c_RFm RF r t) xm a b → Child (s044c_RFm RF r t) xm a b' →
      b = b' := by
    intro a b b' h1 h2
    rw [s044c_child_iff] at h1 h2
    exact Subtype.ext (C1a _ _ _ h1 h2)
  have C1b' : ∀ y : H, ¬ Relation.TransGen (fun b a => Child (s044c_RFm RF r t) xm a b) y y := by
    intro y h
    have key : ∀ a b : H, Relation.TransGen (fun b a => Child (s044c_RFm RF r t) xm a b) a b →
        Relation.TransGen (fun b a => Child RF x a b) a.1 b.1 := by
      intro a b hab
      induction hab with
      | single h => exact Relation.TransGen.single (s044c_child_iff.1 h)
      | tail _ h ih => exact Relation.TransGen.tail ih (s044c_child_iff.1 h)
    exact C1b y.1 (key y y h)
  have C2' : ∀ y : H, y ≠ xm → ¬ s044c_RFm RF r t y y →
      (∀ b, ¬ Child (s044c_RFm RF r t) xm y b) ∧ ∃ a, Child (s044c_RFm RF r t) xm a y := by
    intro y hy hl
    have hyx : y.1 ≠ x := fun e => hy (Subtype.ext e)
    obtain ⟨h1, a, ha⟩ := C2 y.1 hyx hl
    refine ⟨fun b hb => h1 b.1 (s044c_child_iff.1 hb), ⟨a, hpar_r a _ ha,
      hpar_t a _ ha y.2.1⟩, s044c_child_iff.2 ha⟩
  have C3' : ∀ b a : H, Child (s044c_RFm RF r t) xm a b →
      ∃ l, Child (s044c_RFm RF r t) xm l b ∧ ∀ d, ¬ Child (s044c_RFm RF r t) xm d l := by
    intro b a hab
    obtain ⟨l, hl, hd⟩ := C3 b.1 a.1 b.2.1 b.2.2 (s044c_child_iff.1 hab)
    refine ⟨⟨l, hpar_r l _ hl, hpar_t l _ hl b.2.1⟩, s044c_child_iff.2 hl,
      fun d hd' => hd d.1 (s044c_child_iff.1 hd')⟩
  obtain ⟨D⟩ := forestData_of_book hxm' C1a' C1b' C2' C3'
  set cm : H := ⟨c, hcr, hct'⟩ with hcm
  -- `par` in `D` is `Child`
  have hpar : ∀ a b : H, D.par a = some b ↔ Child RF x a.1 b.1 := by
    intro a b
    rw [D.par_iff, ← s044c_child_iff (x := xm)]
    unfold Child
    refine ⟨fun ⟨h1, h2⟩ => ⟨?_, ?_, h1, h2⟩, fun h => ⟨h.2.2.1, h.2.2.2⟩⟩
    · intro e; rw [e] at h2; exact h2 (hxm'.2 b).1
    · intro e; rw [e] at h2; exact h2 (hxm'.2 a).2
  have hcs : D.IsSeed cm := by
    refine ⟨?_, ?_⟩
    · cases hp : D.par cm with
      | none => rfl
      | some b =>
        have := (hpar cm b).1 hp
        exact absurd (C1a _ _ _ this hct) b.2.2
    · obtain ⟨d, hd⟩ := hcch
      exact ⟨⟨d, hpar_r d _ hd, hpar_t d _ hd hcr⟩, (hpar _ cm).2 hd⟩
  have hccl : RF c c := hloop c t hct
  have hlc := D.lc_spec hcs.2
  have hlcc : Child RF x (D.lc cm).1 c := (hpar _ cm).1 hlc.1
  refine s044c_present hp0 hp1 D cm hx hrx.symm htx.symm rfl hcs hccl ?_ ?_ ?_ ?_ ?_ htr
    htr'.2.2.2 hct.2.2.2 hlcc.2.2.2
  · intro b; exact harr r b (Or.inr (Or.inr hrl)) (hrroot b)
  · intro b hb
    exact harr t b (Or.inl ⟨r, htr'⟩) fun h => hb (C1a _ _ _ h htr')
  · intro a ha
    by_cases har : a = r
    · rw [har]; exact hrl
    by_cases hax : a = x
    · rw [hax]; exact (hx.2 r).1
    by_contra hno
    exact ha ((hrch a).1 ⟨hax, hrx, har, hno⟩)
  · intro a ha
    by_cases hat : a = t
    · rw [hat]; exact hloop t r htr'
    by_cases hax : a = x
    · rw [hax]; exact (hx.2 t).1
    by_contra hno
    exact ha ((htch a).1 ⟨hax, htx, hat, hno⟩)
  · intro b hb
    exact harr _ b (Or.inl ⟨c, hlcc⟩) fun h => hb (C1a _ _ _ h hlcc)

/-- `χ_ℱ` is almost surely not valid under the hypotheses of `S044C`. -/
theorem S044C_chi (hp0 : 0 < p) (hp1 : p < 1) {x r t c : F} (hx : IsCentral RF x)
    (C1a : ∀ a b b', Child RF x a b → Child RF x a b' → b = b')
    (C1b : ∀ y, ¬ Relation.TransGen (fun b a => Child RF x a b) y y)
    (C2 : ∀ y, y ≠ x → ¬ RF y y → (∀ b, ¬ Child RF x y b) ∧ ∃ a, Child RF x a y)
    (C3 : ∀ b a, b ≠ r → b ≠ t → Child RF x a b →
      ∃ l, Child RF x l b ∧ ∀ d, ¬ Child RF x d l)
    (hrl : RF r r) (hrroot : ∀ b, ¬ Child RF x r b)
    (hrch : ∀ a, Child RF x a r ↔ a = t) (htch : ∀ a, Child RF x a t ↔ a = c)
    (hcch : ∃ d, Child RF x d c) :
    Tendsto (fun n => Pn p n (chi RF)) atTop (𝓝 0) :=
  S008.pn_chi_tendsto_zero hp0 hp1.le
    (S044C hp0 hp1 hx C1a C1b C2 C3 hrl hrroot hrch htch hcch)

/-! ## The frame named by the source -/

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- Frame `48623` satisfies the hypotheses of `S044C`, with `x = none`, `r = y₁`, `t = y₂`,
`c = y₃`. -/
theorem S044C_48623_hyp :
    (∀ a b b', Child (s017codeFrame 4 48623) none a b →
      Child (s017codeFrame 4 48623) none a b' → b = b') ∧
    (∀ a b : Option (Fin 4), Child (s017codeFrame 4 48623) none a b →
      (b.elim 0 fun i => i.val) < (a.elim 0 fun i => i.val)) ∧
    (∀ y, y ≠ none → ¬ s017codeFrame 4 48623 y y →
      (∀ b, ¬ Child (s017codeFrame 4 48623) none y b) ∧
        ∃ a, Child (s017codeFrame 4 48623) none a y) ∧
    (∀ b a, b ≠ some 0 → b ≠ some 1 → Child (s017codeFrame 4 48623) none a b →
      ∃ l, Child (s017codeFrame 4 48623) none l b ∧
        ∀ d, ¬ Child (s017codeFrame 4 48623) none d l) ∧
    s017codeFrame 4 48623 (some 0) (some 0) ∧
    (∀ b, ¬ Child (s017codeFrame 4 48623) none (some 0) b) ∧
    (∀ a, Child (s017codeFrame 4 48623) none a (some 0) ↔ a = some 1) ∧
    (∀ a, Child (s017codeFrame 4 48623) none a (some 1) ↔ a = some 2) ∧
    (∃ d, Child (s017codeFrame 4 48623) none d (some 2)) := by
  unfold Child; decide

/-- **S44 for frame `48623`**, as an instance of the general theorem. -/
theorem S044C_48623 (hp0 : 0 < p) (hp1 : p < 1) : Present p (s017codeFrame 4 48623) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := S044C_48623_hyp
  exact S044C hp0 hp1 (s017codeFrame_central 4 48623) h1
    (acyclic_of_rank (fun a : Option (Fin 4) => a.elim 0 fun i => i.val) h2) h3 h4 h5 h6 h7 h8 h9

end Modal.S044C
