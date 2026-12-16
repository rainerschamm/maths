import Maths.Random.S081Tail
import Maths.Statements.S008
import Maths.Statements.S041
import Maths.Statements.S044
import Maths.Statements.S052

/-!
# S81 (Lemma 81), S163 (Lemma 163), and Corollary 82: adding complete points

Statement files `081-adding-complete-points.md`, `163-complete-points-beside-an-anchor.md`,
`082-families-with-complete-points.md`, `165-presence-theorems-with-complete-points.md`;
monograph chapter 7 (`07-presence-by-construction.tex`).

A non-central point is *complete* if it has a loop and arrows to and from every point.
`s081Plus RF r` is `ℱ^{+r}`: `ℱ` (on `F`) with `r` further complete points (`Sum.inr i`).

## Verified (no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`)

* `s081_plus_mapsOnto`: `ℱ^{+r} ↠ ℱ` (the new points to the central point), the first remark
  of the statement file.
* `s081_mapsOnto_plus` (**the construction of Lemmas 81 and 163**, any frames): a surjective
  p-morphism `f : 𝒢 ↠ ℱ` with `x₀` central in `ℱ`, and a division of `𝒢` into blocks
  `W_0, …, W_r` such that every point has a successor in `f⁻¹(x₀) ∩ W_i` for every `i`, gives
  `𝒢 ↠ ℱ^{+r}` (`A' = A ∩ W_0`, `P_{b_i} = A ∩ W_i`, the old clusters kept).
* `S163_det` (**Lemma 163, the deterministic part**): on the event `E_{r,a}`
  (`s081Ev r a κ`, blocks the residue classes mod `r + 1`), if `𝒢` has an `ℱ`-partition whose
  central cluster contains `Pre^*(V) \ X` for some `|V| ≤ a`, `|X| ≤ κ n`, then `𝒢 ↠ ℱ^{+r}`.
  `S081_det` (**Lemma 81, the deterministic part**): the case `V = ∅`, `X` = the non-central
  clusters.
* `s081_tendsto_Ev` (`Maths/Random/S081Tail.lean`): `Pr(E_{r,a}) → 1` with
  `κ = p^{a+1}/(2(r+1))`, every `0 < p ≤ 1` (for `a = 0` this is the book's `D_r` with
  threshold `pn/(2(r+1))`).
* `S163` (**Lemma 163 as a presence transfer**): if with probability `→ 1` the random frame has
  an `ℱ`-partition with central cluster `⊇ Pre^*(V) \ X`, `|V| ≤ a`, `|X| ≤ κ n`, then `ℱ^{+r}`
  is present. `S081` (**Lemma 81 as a presence transfer**): if with probability `→ 1` there is an
  `ℱ`-partition whose non-central clusters have together at most `pn/(2(r+1))` points, then
  `ℱ^{+r}` is present; `S081_of_littleO`: the same with at most `m_n = o(n)` points (the form
  used in the proof of Corollary 82).
* **Instances, the presence theorems already in Lean whose hypotheses admit complete points**
  (the class "(own)" of Corollary 165 and the remark after it; Corollary 82 for frame 319):
  `S082_S010` (Lemma 10, anchor sets: `IsAnchorSet` passes to `ℱ^{+r}`), `S082_S041`
  (Theorem 41, an out-seed; e.g. frame 319 with `r` complete points), `S082_S042` (Theorem 42,
  forests: the child relation of `ℱ^{+r}` is that of `ℱ`), `S082_S058` (Theorem 58, an anchor
  with an out-seed), all for every `0 < p < 1` and every `r`.
* `S082_215` (Corollary 82, row 215, at `p = 1/2`): `215^{+r}` is present, through the
  isomorphism `typeE r ≅ 215^{+r}` (`s081_typeE_iso`) and S052 (`S052_present_half`), whose
  proof is the block construction of Lemma 81 for the partitions of Theorem 45.
* The frames 319 and 215 with complete points by code: `S082_319_frames`.

## Not verified

* The instantiation of `S081`/`S163` on the second-moment theorems by extracting the sizes of
  their clusters (the rows of Corollaries 82 and 165): the Lean proofs of those theorems state
  only `Present`, not the shape of the partition, so each would have to be reopened. For 215
  this is done by S052 (same construction). The rows of Corollary 165 are theorems not in Lean.
* Lemma 81's own bound `n(r+1)e^{-cn}` (the bound here is `(r+1) n · 2e^{-(1-log 2)pn/(2(r+1))+p}`
  for `a = 0`; both exponentially small); Chernoff is replaced by the exponential-moment bound
  with `z = 1/2`.
-/

namespace Modal

open Modal.Random Modal.Paths Finset Filter Topology

variable {p : ℝ}

/-! ## The frame `ℱ^{+r}` -/

/-- `ℱ^{+r}`: `ℱ` with `r` further complete points `Sum.inr i`. -/
def s081Plus {F : Type*} (RF : F → F → Prop) (r : ℕ) : F ⊕ Fin r → F ⊕ Fin r → Prop
  | .inl a, .inl b => RF a b
  | _, _ => True

instance {F : Type*} (RF : F → F → Prop) [DecidableRel RF] (r : ℕ) :
    DecidableRel (s081Plus RF r) := fun a b => by
  rcases a with a | a <;> rcases b with b | b <;>
    first | exact inferInstanceAs (Decidable (RF a b)) | exact isTrue trivial

@[simp] lemma s081Plus_inl {F : Type*} (RF : F → F → Prop) (r : ℕ) (a b : F) :
    s081Plus RF r (.inl a) (.inl b) ↔ RF a b := Iff.rfl

@[simp] lemma s081Plus_inr_left {F : Type*} (RF : F → F → Prop) (r : ℕ) (i : Fin r)
    (b : F ⊕ Fin r) : s081Plus RF r (.inr i) b := by
  rcases b with b | b <;> trivial

@[simp] lemma s081Plus_inr_right {F : Type*} (RF : F → F → Prop) (r : ℕ) (i : Fin r)
    (a : F ⊕ Fin r) : s081Plus RF r a (.inr i) := by
  rcases a with a | a <;> trivial

/-- The new points are complete. -/
lemma s081Plus_complete {F : Type*} (RF : F → F → Prop) (r : ℕ) (i : Fin r) :
    s081Plus RF r (.inr i) (.inr i) ∧ ∀ u, s081Plus RF r (.inr i) u ∧ s081Plus RF r u (.inr i) :=
  ⟨trivial, fun _ => ⟨s081Plus_inr_left _ _ _ _, s081Plus_inr_right _ _ _ _⟩⟩

/-- The central point stays central. -/
lemma s081Plus_central {F : Type*} {RF : F → F → Prop} {x₀ : F} (hx : IsCentral RF x₀)
    (r : ℕ) : IsCentral (s081Plus RF r) (.inl x₀) := by
  refine ⟨hx.1, fun u => ?_⟩
  rcases u with u | u
  · exact hx.2 u
  · exact ⟨trivial, trivial⟩

/-- **`ℱ^{+r} ↠ ℱ`**: the new points go to the central point (so `ℱ` absent gives `ℱ^{+r}`
absent, Lemma 9). -/
theorem s081_plus_mapsOnto {F : Type*} {RF : F → F → Prop} {x₀ : F} (hx : IsCentral RF x₀)
    (r : ℕ) : MapsOnto (s081Plus RF r) RF := by
  let g : F ⊕ Fin r → F := fun u => Sum.elim id (fun _ => x₀) u
  refine ⟨g, fun a => ⟨.inl a, rfl⟩, ⟨fun u v huv => ?_, fun u t ht => ?_⟩⟩
  · rcases u with u | u <;> rcases v with v | v
    · exact huv
    · exact (hx.2 u).2
    · exact (hx.2 v).1
    · exact hx.1
  · refine ⟨.inl t, ?_, rfl⟩
    rcases u with u | u
    · exact ht
    · trivial

/-! ## The construction (Lemmas 81 and 163) -/

section Construction

variable {G F : Type*} {RG : G → G → Prop} {RF : F → F → Prop} {x₀ : F}

/-- The image of a central point in block `i`: `x₀` for `W_0` (`none`), `b_i` for `some i`. -/
def s081tgt {r : ℕ} (x₀ : F) : Option (Fin r) → F ⊕ Fin r
  | none => .inl x₀
  | some i => .inr i

/-- The map onto `ℱ^{+r}`: a point of the central cluster goes to `s081tgt x₀ (blk v)`; the other
points keep their image. -/
noncomputable def s081g (r : ℕ) (f : G → F) (x₀ : F) (blk : G → Option (Fin r)) (v : G) :
    F ⊕ Fin r := by
  classical
  exact if f v = x₀ then s081tgt x₀ (blk v) else .inl (f v)

lemma s081g_inl {r : ℕ} {f : G → F} {blk : G → Option (Fin r)} {v : G} {a : F}
    (h : s081g r f x₀ blk v = .inl a) : f v = a := by
  classical
  unfold s081g at h
  split_ifs at h with h1
  · cases hb : blk v with
    | none => rw [hb] at h; cases h; exact h1
    | some i => rw [hb] at h; cases h
  · simpa using h

lemma s081g_inr {r : ℕ} {f : G → F} {blk : G → Option (Fin r)} {v : G} {i : Fin r}
    (h : s081g r f x₀ blk v = .inr i) : f v = x₀ := by
  classical
  unfold s081g at h
  split_ifs at h with h1
  exact h1

lemma s081g_of_central {r : ℕ} {f : G → F} {blk : G → Option (Fin r)} {v : G}
    (h : f v = x₀) : s081g r f x₀ blk v = s081tgt x₀ (blk v) := by
  classical
  unfold s081g
  simp [h]

/-- **The construction of Lemmas 81 and 163.** If `f : 𝒢 ↠ ℱ` with `x₀` central in `ℱ`, and
for every point `u` and every block `i` (`none` is `W_0`) some successor of `u` lies in the
central cluster and in block `i`, then `𝒢 ↠ ℱ^{+r}`. -/
theorem s081_mapsOnto_plus (hx : IsCentral RF x₀) (r : ℕ) (f : G → F)
    (hsurj : Function.Surjective f) (hf : IsPMorphism RG RF f) (blk : G → Option (Fin r))
    (hsucc : ∀ u (i : Option (Fin r)), ∃ v, RG u v ∧ f v = x₀ ∧ blk v = i) :
    MapsOnto RG (s081Plus RF r) := by
  classical
  set g := s081g r f x₀ blk with hg
  -- `RF (f u) s` whenever `g u → inl s`
  have hRF : ∀ u s, s081Plus RF r (g u) (.inl s) → RF (f u) s := by
    intro u s h
    rcases hgu : g u with a | i
    · rw [hgu] at h; rw [s081g_inl hgu]; exact h
    · rw [s081g_inr hgu]; exact (hx.2 s).1
  have hcent : ∀ u (i : Option (Fin r)), ∃ v, RG u v ∧ g v = s081tgt x₀ i := by
    intro u i
    obtain ⟨v, huv, hfv, hbv⟩ := hsucc u i
    exact ⟨v, huv, by rw [hg, s081g_of_central hfv, hbv]⟩
  have hold : ∀ v, f v ≠ x₀ → g v = .inl (f v) := by
    intro v hv; simp [hg, s081g, hv]
  refine ⟨g, ?_, ⟨?_, ?_⟩⟩
  · rintro (s | i)
    · by_cases hs : s = x₀
      · obtain ⟨u, -⟩ := hsurj s
        obtain ⟨v, -, hv⟩ := hcent u none
        exact ⟨v, hs ▸ hv⟩
      · obtain ⟨v, hv⟩ := hsurj s
        exact ⟨v, by rw [hold v (hv ▸ hs), hv]⟩
    · obtain ⟨u, -⟩ := hsurj x₀
      obtain ⟨v, -, hv⟩ := hcent u (some i)
      exact ⟨v, hv⟩
  · intro u v huv
    rcases hgu : g u with a | i
    · rcases hgv : g v with b | j
      · rw [← s081g_inl hgu, ← s081g_inl hgv]; exact hf.forth u v huv
      · trivial
    · exact s081Plus_inr_left _ _ _ _
  · intro u t ht
    rcases t with s | i
    · have h1 := hRF u s ht
      by_cases hs : s = x₀
      · obtain ⟨v, huv, hv⟩ := hcent u none
        exact ⟨v, huv, hs ▸ hv⟩
      · obtain ⟨v, huv, hfv⟩ := hf.back u s h1
        exact ⟨v, huv, by rw [hold v (hfv ▸ hs), hfv]⟩
    · exact hcent u (some i)

end Construction

/-! ## Lemma 163 and Lemma 81 on the random frame -/

section Random

variable {n : ℕ} {F : Type*} {RF : F → F → Prop} {x₀ : F}

/-- The block of a point: `none` for residue `0` mod `r + 1` (`W_0`), `some i` for residue
`i + 1`. -/
def s081blk (r : ℕ) (v : Fin n) : Option (Fin r) :=
  if h : v.val % (r + 1) = 0 then none else
    some ⟨v.val % (r + 1) - 1, by
      have := Nat.mod_lt v.val (show 0 < r + 1 by omega); omega⟩

/-- The residue of a block. -/
def s081res {r : ℕ} : Option (Fin r) → ℕ
  | none => 0
  | some i => i.val + 1

lemma s081res_le {r : ℕ} (i : Option (Fin r)) : s081res i ≤ r := by
  rcases i with _ | i
  · exact Nat.zero_le _
  · exact i.isLt

lemma s081blk_eq {r : ℕ} {v : Fin n} {i : Option (Fin r)} (h : v ∈ part r n (s081res i)) :
    s081blk r v = i := by
  rw [mem_part] at h
  rcases i with _ | i
  · simp [s081blk, s081res] at h ⊢; exact h
  · simp only [s081res] at h
    simp only [s081blk, h, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
      Option.some.injEq]
    ext; simp

/-- **Lemma 163, the deterministic part.** On `E_{r,a}`, an `ℱ`-partition `f` whose central
cluster contains `Pre^*(V) \ X` with `|V| ≤ a` and `|X| ≤ κ n` gives an `ℱ^{+r}`-partition. -/
theorem S163_det (hx : IsCentral RF x₀) {r a : ℕ} {κ : ℝ} {x : Fin n × Fin n → Bool}
    (hE : s081Ev r a κ x) (f : Fin n → F) (hsurj : Function.Surjective f)
    (hf : IsPMorphism (fun u v => x (u, v) = true) RF f) (V X : Finset (Fin n))
    (hV : V.card ≤ a) (hX : (X.card : ℝ) ≤ κ * n) (h1 : ∀ z ∈ s081Pre x V, z ∉ X → f z = x₀) :
    MapsOnto (fun u v : Fin n => x (u, v) = true) (s081Plus RF r) := by
  classical
  refine s081_mapsOnto_plus hx r f hsurj hf (s081blk r) fun u i => ?_
  have hlt : X.card < (s081Succ x V r (s081res i) u).card := by
    have := hE V hV (s081res i) (s081res_le i) u
    exact_mod_cast hX.trans_lt this
  obtain ⟨z, hz, hzX⟩ := exists_mem_notMem_of_card_lt_card hlt
  simp only [s081Succ, mem_filter, mem_inter] at hz
  exact ⟨z, hz.2, h1 z hz.1.1 hzX, s081blk_eq hz.1.2⟩

lemma s081Pre_empty (x : Fin n × Fin n → Bool) : s081Pre x ∅ = univ := by
  ext z; simp [s081Pre]

open Classical in
/-- **Lemma 81, the deterministic part.** On `D_r = E_{r,0}`, an `ℱ`-partition whose non-central
clusters have together at most `κ n` points gives an `ℱ^{+r}`-partition. -/
theorem S081_det (hx : IsCentral RF x₀) {r : ℕ} {κ : ℝ} {x : Fin n × Fin n → Bool}
    (hE : s081Ev r 0 κ x) (f : Fin n → F) (hsurj : Function.Surjective f)
    (hf : IsPMorphism (fun u v => x (u, v) = true) RF f)
    (hX : ((univ.filter fun z => f z ≠ x₀).card : ℝ) ≤ κ * n) :
    MapsOnto (fun u v : Fin n => x (u, v) = true) (s081Plus RF r) := by
  classical
  refine S163_det hx hE f hsurj hf ∅ (univ.filter fun z => f z ≠ x₀) (by simp) hX ?_
  intro z _ hz
  simpa using hz

/-- **Lemma 163 as a presence transfer**, every `0 < p ≤ 1`, all `r, a`: if with probability
tending to `1` the random frame has an `ℱ`-partition `f` whose central cluster contains
`Pre^*(V) \ X` (the points outside `V` with an arrow to every point of `V`, less `X`) for some
`|V| ≤ a` and `|X| ≤ κ n`, `κ = p^{a+1}/(2(r+1))`, then `ℱ^{+r}` is present. -/
theorem S163 (hp : 0 < p) (hp1 : p ≤ 1) (hx : IsCentral RF x₀) (r a : ℕ)
    (h : Tendsto (fun n => prob p (fun E : Config n => ∃ f : Fin n → F,
      Function.Surjective f ∧ IsPMorphism (rel E) RF f ∧ ∃ V X : Finset (Fin n), V.card ≤ a ∧
        (X.card : ℝ) ≤ p ^ (a + 1) / (2 * (r + 1)) * n ∧
        ∀ z, z ∉ V → (∀ v ∈ V, E z v = true) → z ∉ X → f z = x₀)) atTop (𝓝 1)) :
    Present p (s081Plus RF r) := by
  unfold Present
  have hEv := s081_tendsto_Ev hp hp1 r a
  set κ := p ^ (a + 1) / (2 * (r + 1))
  have hle : ∀ n, prob p (fun E : Config n => ∃ f : Fin n → F,
      Function.Surjective f ∧ IsPMorphism (rel E) RF f ∧ ∃ V X : Finset (Fin n), V.card ≤ a ∧
        (X.card : ℝ) ≤ κ * n ∧ ∀ z, z ∉ V → (∀ v ∈ V, E z v = true) → z ∉ X → f z = x₀) -
      pr p (fun x : Fin n × Fin n → Bool => ¬ s081Ev r a κ x) ≤
      prob p (fun E : Config n => MapsOnto (rel E) (s081Plus RF r)) := by
    intro n
    rw [prob_eq_pr, prob_eq_pr]
    have hsub : ∀ x : Fin n × Fin n → Bool, (∃ f : Fin n → F,
        Function.Surjective f ∧ IsPMorphism (rel fun u v => x (u, v)) RF f ∧
        ∃ V X : Finset (Fin n), V.card ≤ a ∧ (X.card : ℝ) ≤ κ * n ∧
        ∀ z, z ∉ V → (∀ v ∈ V, x (z, v) = true) → z ∉ X → f z = x₀) →
        MapsOnto (rel fun u v => x (u, v)) (s081Plus RF r) ∨ ¬ s081Ev r a κ x := by
      intro x ⟨f, hs, hf, V, X, hV, hX, hz⟩
      by_cases hE : s081Ev r a κ x
      · left
        exact S163_det hx hE f hs hf V X hV hX fun z hzP hzX => by
          simp only [s081Pre, mem_filter, mem_univ, true_and] at hzP
          exact hz z hzP.1 hzP.2 hzX
      · exact Or.inr hE
    have := (pr_mono hp.le hp1 hsub).trans (pr_or_le hp.le hp1 _ _)
    linarith
  have hlim := h.sub hEv
  rw [sub_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds
    (Eventually.of_forall hle) (Eventually.of_forall fun n => prob_le_one hp.le hp1 _)

open Classical in
/-- **Lemma 81 as a presence transfer**, every `0 < p ≤ 1`, every `r`: if with probability
tending to `1` the random frame has an `ℱ`-partition whose non-central clusters have together at
most `pn/(2(r+1))` points, then `ℱ^{+r}` is present. -/
theorem S081 (hp : 0 < p) (hp1 : p ≤ 1) (hx : IsCentral RF x₀) (r : ℕ)
    (h : Tendsto (fun n => prob p (fun E : Config n => ∃ f : Fin n → F,
      Function.Surjective f ∧ IsPMorphism (rel E) RF f ∧
        ((univ.filter fun z => f z ≠ x₀).card : ℝ) ≤ p / (2 * (r + 1)) * n)) atTop (𝓝 1)) :
    Present p (s081Plus RF r) := by
  classical
  refine S163 hp hp1 hx r 0 (tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
    (Eventually.of_forall fun n => prob_mono hp.le hp1 fun E ⟨f, hs, hf, hX⟩ =>
      ⟨f, hs, hf, ∅, univ.filter fun z => f z ≠ x₀, by simp, by simpa using hX,
        fun z _ _ hz => by simpa using hz⟩)
    (Eventually.of_forall fun n => prob_le_one hp.le hp1 _))

open Classical in
/-- **Lemma 81 with clusters of size `o(n)`** (the form used in the proof of Corollary 82): if
with probability tending to `1` there is an `ℱ`-partition whose non-central clusters have
together at most `m_n` points, and `m_n / n → 0`, then `ℱ^{+r}` is present. -/
theorem S081_of_littleO (hp : 0 < p) (hp1 : p ≤ 1) (hx : IsCentral RF x₀) (r : ℕ)
    (m : ℕ → ℝ) (hm : Tendsto (fun n => m n / n) atTop (𝓝 0))
    (h : Tendsto (fun n => prob p (fun E : Config n => ∃ f : Fin n → F,
      Function.Surjective f ∧ IsPMorphism (rel E) RF f ∧
        ((univ.filter fun z => f z ≠ x₀).card : ℝ) ≤ m n)) atTop (𝓝 1)) :
    Present p (s081Plus RF r) := by
  classical
  have hc : 0 < p / (2 * (r + 1)) := by positivity
  have hev : ∀ᶠ n : ℕ in atTop, m n ≤ p / (2 * (r + 1)) * n := by
    filter_upwards [hm.eventually (gt_mem_nhds hc), eventually_ge_atTop 1] with n hn hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    rw [div_lt_iff₀ hn0] at hn; exact hn.le
  refine S081 hp hp1 hx r (tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_
    (Eventually.of_forall fun n => prob_le_one hp.le hp1 _))
  filter_upwards [hev] with n hn
  exact prob_mono hp.le hp1 fun E ⟨f, hs, hf, hX⟩ => ⟨f, hs, hf, hX.trans hn⟩

end Random

/-! ## Instances: presence theorems whose hypotheses admit complete points -/

section Instances

variable {F : Type*} [Fintype F] [DecidableEq F] {RF : F → F → Prop}

omit [Fintype F] in
/-- Lemma 10: an anchor set of `ℱ` is an anchor set of `ℱ^{+r}` (a complete point joins the
points outside `S`; (A1) and (A2) still hold). -/
lemma s082_anchorSet {S : Finset F} (hA : S008.IsAnchorSet RF S) (r : ℕ) :
    S008.IsAnchorSet (s081Plus RF r) (S.map Function.Embedding.inl) := by
  obtain ⟨h1, h2⟩ := hA
  refine ⟨fun c d hc hd => ?_, fun α hα => ?_⟩
  · rcases c with c | c <;> rcases d with d | d
    · exact h1 c d (fun h => hc (mem_map_of_mem _ h)) (fun h => hd (mem_map_of_mem _ h))
    all_goals trivial
  · classical
    have hαS : α ⊆ S.map Function.Embedding.inl := mem_powerset.1 hα
    let β : Finset F := S.filter fun s => Sum.inl s ∈ α
    obtain ⟨c, hcS, hc1, hc2⟩ := h2 β (mem_powerset.2 (filter_subset _ _))
    refine ⟨.inl c, ?_, fun s hs => ?_, fun s hs => ?_⟩
    · simp only [Finset.mem_map, Function.Embedding.inl_apply, Sum.inl.injEq, exists_eq_right]
      exact hcS
    · obtain ⟨s', hs', rfl⟩ := mem_map.1 hs
      simp only [Function.Embedding.inl_apply, s081Plus_inl]
      rw [hc1 s' hs']
      simp [β, hs']
    · obtain ⟨s', hs', rfl⟩ := mem_map.1 hs
      exact hc2 s' hs'

/-- **Corollary 82 for Lemma 10** (remark after Corollary 165): a frame with an anchor set stays
present with `r` complete points, every `0 < p < 1`. -/
theorem S082_S010 [DecidableRel RF] (hp0 : 0 < p) (hp1 : p < 1) {S : Finset F}
    (hA : S008.IsAnchorSet RF S) (r : ℕ) : Present p (s081Plus RF r) :=
  S008.S010 hp0 hp1 (s082_anchorSet hA r)

/-- **Corollary 82 for Theorem 41** (an out-seed; e.g. frame 319): every `0 < p < 1`. -/
theorem S082_S041 (hp0 : 0 < p) (hp1 : p < 1) {x t : F} (hx : IsCentral RF x) (htx : t ≠ x)
    (B1 : RF t t ∧ ∀ u, u ≠ x → RF u t) (B2 : ∃ c, c ≠ x ∧ ¬ RF t c)
    (B3 : ∀ u v, u ≠ x → v ≠ x → u ≠ t → v ≠ t → RF u v) (r : ℕ) :
    Present p (s081Plus RF r) := by
  refine S041.S041 hp0 hp1 (x := .inl x) (t := .inl t) (s081Plus_central hx r)
    (by simpa using htx) ⟨B1.1, fun u hu => ?_⟩ ?_ fun u v hu hv hut hvt => ?_
  · rcases u with u | u
    · exact B1.2 u (fun h => hu (h ▸ rfl))
    · trivial
  · obtain ⟨c, hc, hct⟩ := B2
    exact ⟨.inl c, by simpa using hc, hct⟩
  · rcases u with u | u <;> rcases v with v | v
    · exact B3 u v (fun h => hu (h ▸ rfl)) (fun h => hv (h ▸ rfl)) (fun h => hut (h ▸ rfl))
        (fun h => hvt (h ▸ rfl))
    all_goals trivial

omit [Fintype F] [DecidableEq F] in
/-- The child relation of `ℱ^{+r}` is that of `ℱ`: a complete point is neither a child nor a
parent. -/
lemma s082_child_iff {x : F} (r : ℕ) (c t : F ⊕ Fin r) :
    S041.Child (s081Plus RF r) (.inl x) c t ↔
      ∃ c' t', c = .inl c' ∧ t = .inl t' ∧ S041.Child RF x c' t' := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    rcases c with c | c <;> rcases t with t | t
    · exact ⟨c, t, rfl, rfl, fun h => h1 (h ▸ rfl), fun h => h2 (h ▸ rfl),
        fun h => h3 (h ▸ rfl), h4⟩
    all_goals exact absurd trivial h4
  · rintro ⟨c', t', rfl, rfl, h1, h2, h3, h4⟩
    exact ⟨by simpa using h1, by simpa using h2, by simpa using h3, h4⟩

/-- **Corollary 82 for Theorem 42** (forests), every `0 < p < 1`. -/
theorem S082_S042 (hp0 : 0 < p) (hp1 : p < 1) {x : F} (hx : IsCentral RF x)
    (C1a : ∀ c t t', S041.Child RF x c t → S041.Child RF x c t' → t = t')
    (C1b : ∀ y, ¬ Relation.TransGen (fun t c => S041.Child RF x c t) y y)
    (C2 : ∀ y, y ≠ x → ¬ RF y y → (∀ t, ¬ S041.Child RF x y t) ∧ ∃ c, S041.Child RF x c y)
    (C3 : ∀ t c, S041.Child RF x c t → ∃ l, S041.Child RF x l t ∧ ∀ d, ¬ S041.Child RF x d l)
    (r : ℕ) : Present p (s081Plus RF r) := by
  refine S041.S042 hp0 hp1 (s081Plus_central hx r) ?_ ?_ ?_ ?_
  · intro c t t' h h'
    obtain ⟨c1, t1, rfl, rfl, hc⟩ := (s082_child_iff r c t).1 h
    obtain ⟨c2, t2, hc2, rfl, hc'⟩ := (s082_child_iff r _ t').1 h'
    cases hc2
    rw [C1a c1 t1 t2 hc hc']
  · -- a cycle of `ℱ^{+r}` lies among the old points
    have key : ∀ a b, Relation.TransGen (fun t c => S041.Child (s081Plus RF r) (.inl x) c t)
        a b → ∃ a' b', a = .inl a' ∧ b = .inl b' ∧
          Relation.TransGen (fun t c => S041.Child RF x c t) a' b' := by
      intro a b hab
      induction hab with
      | single h =>
        obtain ⟨c', t', rfl, rfl, hc⟩ := (s082_child_iff r _ _).1 h
        exact ⟨t', c', rfl, rfl, Relation.TransGen.single hc⟩
      | tail _ h ih =>
        obtain ⟨a', b', rfl, rfl, hab'⟩ := ih
        obtain ⟨c', t', rfl, ht, hc⟩ := (s082_child_iff r _ _).1 h
        cases ht
        exact ⟨a', c', rfl, rfl, Relation.TransGen.tail hab' hc⟩
    intro y hy
    obtain ⟨a', b', rfl, hb, h⟩ := key y y hy
    cases hb
    exact C1b a' h
  · intro y hy hl
    rcases y with y | y
    · obtain ⟨h1, c, hc⟩ := C2 y (fun h => hy (h ▸ rfl)) hl
      refine ⟨fun t ht => ?_, .inl c, (s082_child_iff r _ _).2 ⟨c, y, rfl, rfl, hc⟩⟩
      obtain ⟨c', t', hc', rfl, h⟩ := (s082_child_iff r _ t).1 ht
      cases hc'
      exact h1 t' h
    · exact absurd trivial hl
  · intro t c h
    obtain ⟨c', t', rfl, rfl, hc⟩ := (s082_child_iff r c t).1 h
    obtain ⟨l, hl, hd⟩ := C3 t' c' hc
    refine ⟨.inl l, (s082_child_iff r _ _).2 ⟨l, t', rfl, rfl, hl⟩, fun d hdl => ?_⟩
    obtain ⟨d', l', rfl, hl', h⟩ := (s082_child_iff r _ _).1 hdl
    cases hl'
    exact hd d' h

/-- **Corollary 82 for Theorem 58** (an anchor with an out-seed; the book: further points are
harmless when complete), every `0 < p < 1`. -/
theorem S082_S058 (hp0 : 0 < p) (hp1 : p < 1) {x y h t : F} (H : S058.s058Hyp RF x y h t)
    (r : ℕ) : Present p (s081Plus RF r) := by
  obtain ⟨hc, ⟨hh1, hh2, hh3, hh4, hh5, hh6⟩, ht1, ht2, ht3, ht4, ⟨g, hg1, hg2, hg3⟩, hrest⟩ := H
  have ne : ∀ {a b : F}, a ≠ b → (Sum.inl a : F ⊕ Fin r) ≠ .inl b := fun h e => h (by cases e; rfl)
  have ne' : ∀ {a b : F}, (Sum.inl a : F ⊕ Fin r) ≠ .inl b → a ≠ b := fun h e => h (e ▸ rfl)
  refine Modal.S058 hp0 hp1 (x := .inl x) (y := .inl y) (h := .inl h) (t := .inl t)
    ⟨s081Plus_central hc r, ⟨ne hh1, ne hh2, ne hh3, hh4, fun i hi1 hi2 => ?_, fun i hi => ?_⟩,
      ne ht1, ne ht2, ht3, fun u hu1 hu2 => ?_, ⟨.inl g, ne hg1, ne hg2, hg3⟩,
      fun u w hu1 hu2 hu3 hw1 hw2 hw3 => ?_⟩
  · rcases i with i | i
    · exact hh5 i (ne' hi1) (ne' hi2)
    · trivial
  · rcases i with i | i
    · exact hh6 i (ne' hi)
    · trivial
  · rcases u with u | u
    · exact ht4 u (ne' hu1) (ne' hu2)
    · trivial
  · rcases u with u | u <;> rcases w with w | w
    · exact hrest u w (ne' hu1) (ne' hu2) (ne' hu3) (ne' hw1) (ne' hw2) (ne' hw3)
    all_goals trivial

end Instances

/-! ## Frame 215 with complete points (Corollary 82, row 215, at `p = 1/2`) -/

section Frame215

/-- A frame isomorphism transfers presence. -/
theorem s081_present_iso {F F' : Type*} {RF : F → F → Prop} {RF' : F' → F' → Prop}
    (e : F' ≃ F) (he : ∀ a b, RF' a b ↔ RF (e a) (e b)) (h : Present p RF) : Present p RF' := by
  unfold Present at h ⊢
  refine h.congr fun n => ?_
  congr 1; funext E
  apply propext
  constructor
  · rintro ⟨f, hs, hf⟩
    refine ⟨e.symm ∘ f, e.symm.surjective.comp hs, ⟨fun u v huv => ?_, fun u t ht => ?_⟩⟩
    · simpa [he] using hf.forth u v huv
    · obtain ⟨v, huv, hv⟩ := hf.back u (e t) (by simpa [he] using ht)
      exact ⟨v, huv, by simp [hv]⟩
  · rintro ⟨f, hs, hf⟩
    refine ⟨e ∘ f, e.surjective.comp hs, ⟨fun u v huv => ?_, fun u t ht => ?_⟩⟩
    · exact (he _ _).1 (hf.forth u v huv)
    · obtain ⟨v, huv, hv⟩ := hf.back u (e.symm t) (by simpa [he] using ht)
      exact ⟨v, huv, by simp [hv]⟩

/-- The points of type E as the points of `215^{+r}`: `x ↦ x`, `t ↦ y₁`, `c ↦ y₂`, `s ↦ y₃`,
`b_i ↦ b_i`. -/
def s081eE (r : ℕ) : S052.EPt r → Option (Fin 3) ⊕ Fin r
  | .x => .inl none
  | .t => .inl (some 0)
  | .c => .inl (some 1)
  | .s => .inl (some 2)
  | .b i => .inr i

/-- The inverse map. -/
def s081eE' (r : ℕ) : Option (Fin 3) ⊕ Fin r → S052.EPt r
  | .inl none => .x
  | .inl (some i) => if i = 0 then .t else if i = 1 then .c else .s
  | .inr i => .b i

/-- `typeE r ≅ 215^{+r}`. -/
def s081_typeE_equiv (r : ℕ) : S052.EPt r ≃ Option (Fin 3) ⊕ Fin r where
  toFun := s081eE r
  invFun := s081eE' r
  left_inv a := by cases a <;> rfl
  right_inv a := by
    rcases a with (_ | i) | i
    · rfl
    · fin_cases i <;> rfl
    · rfl

theorem s081_typeE_iso (r : ℕ) (a b : S052.EPt r) :
    S052.typeE r a b ↔ s081Plus S045.frame215 r (s081_typeE_equiv r a) (s081_typeE_equiv r b) := by
  cases a <;> cases b <;>
    simp [S052.typeE, S052.typeEB, s081_typeE_equiv, s081eE, s081Plus, S045.frame215,
      s017codeFrame, s017codeB] <;> decide

/-- **Corollary 82, row 215, at `p = 1/2`**: frame 215 with `r` complete points is present (via
S052, whose proof is the block construction of Lemma 81 for the partitions of Theorem 45). -/
theorem S082_215 (r : ℕ) : Present (1 / 2) (s081Plus S045.frame215 r) :=
  s081_present_iso (s081_typeE_equiv r).symm (fun a b => by
    rw [s081_typeE_iso r]; simp) (S052.S052_present_half r)

/-- Frames 319 (every `p`) and 215 (`p = 1/2`) with any number of complete points. -/
theorem S082_319_frames (hp0 : 0 < p) (hp1 : p < 1) (r : ℕ) :
    Present p (s081Plus (s017codeFrame 3 319) r) ∧
      Present (1 / 2) (s081Plus S045.frame215 r) := by
  obtain ⟨h1, h2, h3, -⟩ := S041.S041_hyp
  exact ⟨S082_S041 hp0 hp1 (s017codeFrame_central 3 319) (by simp) h1 h2 h3 r, S082_215 r⟩

end Frame215

end Modal
