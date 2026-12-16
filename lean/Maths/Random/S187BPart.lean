import Maths.Random.S187BGen
import Maths.Random.S081Tail

/-!
# S187B, part 2: the events and the partition (a tiny-hosted point without a source)

Theorem 187, "The partition", for a tiny-hosted point `t` **without a source**. The frame `RG`
on `Option (Fin m)` (central `none`) has the point `t`, its hosts `hs l` (`l < r`) and the other
points `e i` (`i : Fin k`), which form the frame `s187bRed RG e` (`ℱ` minus `t` and its hosts).
Given a good configuration `ω` of a scheme of Theorem 184 for `s187bRed RG e` and the events
below, the partition onto `RG` is:

* `P_t` a block `B = {v : i j ≤ v < i j + j}` (`s187bBlk`) disjoint from `U = ⋃ ω`, independent
  (no arrow inside, loops included) if `t` has no loop, all of whose points have a loop if it
  has one, and into which every point of `U` sends an arrow (event `s187bEvA`, for every set
  `U` of the right size);
* the hosts' clusters: the points outside `B` that send no arrow into `B` (`s187bZ`), split by
  their index mod `r`; every point has a successor in each part (event `s187bEvB`);
* the small clusters `ω i` of the points `e i`;
* the central cluster: all other points; every point `v` has more than `|U|` successors outside
  `B` that send an arrow into `B` (event `s187bEvC`), so one of them is central.

This is the book's partition with two changes: `P_t` is chosen after the configuration (among
fixed blocks, so that it avoids `U`), not as part of it, and the uniform property is replaced by
the events `s187bEvB`, `s187bEvC` about the fixed blocks (no union over the sets `D`).
-/

namespace Modal.Random

open Finset Filter Topology

variable {n : ℕ}

/-- Block `i` of size `j`: the points with index in `[i j, i j + j)`. -/
def s187bBlk (j i : ℕ) : Finset (Fin n) :=
  univ.filter fun v => i * j ≤ v.val ∧ v.val < i * j + j

/-- The points outside `B` that send no arrow into `B`. -/
def s187bZ (B : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Finset (Fin n) :=
  univ.filter fun v => v ∉ B ∧ ∀ w ∈ B, x (v, w) = false

/-- `B` is a possible `P_t`: all loops present (`lp`), or no arrow inside `B` (not `lp`). -/
def s187bOK (lp : Bool) (B : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  if lp then ∀ w ∈ B, x (w, w) = true else ∀ w ∈ B, ∀ w' ∈ B, x (w, w') = false

/-- Every point of `U` sends an arrow into `B`. -/
def s187bHits (U B : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  ∀ u ∈ U, ∃ w ∈ B, x (u, w) = true

/-- **Event A**: for every set `U` of `M` points some block avoids `U`, is a possible `P_t`, and
receives an arrow from every point of `U`. -/
def s187bEvA (j M : ℕ) (lp : Bool) (x : Fin n × Fin n → Bool) : Prop :=
  ∀ U ∈ powersetCard M (univ : Finset (Fin n)), ∃ i < n / j,
    Disjoint (s187bBlk j i) U ∧ s187bOK lp (s187bBlk j i) x ∧ s187bHits U (s187bBlk j i) x

/-- **Event B**: for every block, every point `v` and every residue `l < r`, `v` has a successor
`≡ l (mod r)` outside the block that sends no arrow into the block. -/
def s187bEvB (j r : ℕ) (x : Fin n × Fin n → Bool) : Prop :=
  ∀ i < n / j, ∀ v : Fin n, ∀ l < r, ∃ w : Fin n, w.val % r = l ∧ w ∉ s187bBlk j i ∧
    (∀ w' ∈ s187bBlk j i, x (w, w') = false) ∧ x (v, w) = true

/-- The event of `w` in event C: `w` sends an arrow into `B` and is a successor of `v`. -/
def s187bCen (B : Finset (Fin n)) (v w : Fin n) (x : Fin n × Fin n → Bool) : Prop :=
  (∃ w' ∈ B, x (w, w') = true) ∧ x (v, w) = true

/-- **Event C**: for every block and every point `v`, more than `M` successors of `v` outside the
block send an arrow into the block. -/
def s187bEvC (j M : ℕ) (x : Fin n × Fin n → Bool) : Prop :=
  ∀ i < n / j, ∀ v : Fin n,
    M + 1 ≤ (s147pool (univ \ s187bBlk j i) (fun w => s187bCen (s187bBlk j i) v w) x).card

/-- The three events. -/
def s187bEv (j M r : ℕ) (lp : Bool) (x : Fin n × Fin n → Bool) : Prop :=
  s187bEvA j M lp x ∧ s187bEvB j r x ∧ s187bEvC j M x

/-- `ℱ` without `t` and its hosts: the frame on the points `e i`. -/
def s187bRed {m k : ℕ} (RG : Option (Fin m) → Option (Fin m) → Prop) (e : Fin k → Fin m) :
    Option (Fin k) → Option (Fin k) → Prop :=
  fun a b => RG (a.map e) (b.map e)

instance {m k : ℕ} (RG : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RG]
    (e : Fin k → Fin m) : DecidableRel (s187bRed RG e) := fun a b => by
  unfold s187bRed; infer_instance

lemma s187b_mem_blk {j i : ℕ} {v : Fin n} :
    v ∈ (s187bBlk j i : Finset (Fin n)) ↔ i * j ≤ v.val ∧ v.val < i * j + j := by
  simp [s187bBlk]

lemma s187b_mem_Z {B : Finset (Fin n)} {x : Fin n × Fin n → Bool} {v : Fin n} :
    v ∈ s187bZ B x ↔ v ∉ B ∧ ∀ w ∈ B, x (v, w) = false := by
  simp [s187bZ]

lemma s187b_blk_nonempty {j i : ℕ} (hj : 1 ≤ j) (hi : i < n / j) :
    (s187bBlk j i : Finset (Fin n)).Nonempty := by
  have h1 : (i + 1) * j ≤ n := by
    have := Nat.mul_le_mul_right j (Nat.succ_le_of_lt hi)
    exact this.trans (Nat.div_mul_le_self n j)
  have h2 : i * j < n := by nlinarith
  exact ⟨⟨i * j, h2⟩, s187b_mem_blk.2 ⟨le_refl _, show i * j < i * j + j by omega⟩⟩

/-! ## The partition -/

section part

variable {m k r : ℕ} {RG : Option (Fin m) → Option (Fin m) → Prop} [DecidableRel RG]

/-- **The partition** (Theorem 187 without a source), for any family `X` of clusters of the
points of `ℱ \ {t, hosts}` that is a partial partition (no arrow where the frame has none; every
point that lies in no cluster of a point missing `c` sends an arrow into `X c`), with at most `M`
points in all; the events give a p-morphism onto `ℱ`. -/
theorem s187b_mapsOnto_abs {t : Fin m} (hs : Fin r → Fin m) (e : Fin k → Fin m)
    (hc : ∀ a, RG none a ∧ RG a none)
    (hcov : ∀ u, u = t ∨ (∃ l, hs l = u) ∨ ∃ i, e i = u)
    (hhost : ∀ l, ¬ RG (some (hs l)) (some t) ∧ (∀ u, u ≠ t → RG (some (hs l)) (some u)) ∧
      ∀ u, RG (some u) (some (hs l)))
    (ht : ∀ u, u ≠ t → RG (some t) (some u)) (he : ∀ i, e i ≠ t ∧ RG (some (e i)) (some t))
    {X : Fin k → Finset (Fin n)} (hX : ∀ a b, a ≠ b → Disjoint (X a) (X b))
    (hXne : ∀ a, (X a).Nonempty) {M : ℕ} (hUM : (s062U X).card ≤ M) (hMn : M ≤ n)
    {x : Fin n × Fin n → Bool}
    (hforth : ∀ a b u v, u ∈ X a → v ∈ X b → ¬ s187bRed RG e (some a) (some b) →
      x (u, v) = false)
    (hback : ∀ u c, (∀ a, u ∈ X a → s187bRed RG e (some a) (some c)) →
      ∃ w ∈ X c, x (u, w) = true)
    {j : ℕ} (hj : 1 ≤ j) (hr : 0 < r)
    (hEv : s187bEv j M r (decide (RG (some t) (some t))) x) :
    Modal.MapsOnto (fun u v : Fin n => x (u, v) = true) RG := by
  classical
  obtain ⟨hA, hB, hC⟩ := hEv
  set U := s062U X with hUdef
  obtain ⟨U', hUU', hU'c⟩ := Finset.exists_superset_card_eq (s := U) hUM
    (by rw [Fintype.card_fin]; exact hMn)
  obtain ⟨i, hi, hBUp, hOK, hhits'⟩ := hA U' (mem_powersetCard.2 ⟨subset_univ _, hU'c⟩)
  have hBU : Disjoint (s187bBlk j i : Finset (Fin n)) U := hBUp.mono_right hUU'
  have hhits : s187bHits U (s187bBlk j i) x := fun u hu => hhits' u (hUU' hu)
  set B : Finset (Fin n) := s187bBlk j i with hBdef
  set Z := s187bZ B x with hZdef
  -- the clusters
  let f : Fin n → Option (Fin m) := fun v =>
    if v ∈ B then some t else if v ∈ Z then some (hs ⟨v.val % r, Nat.mod_lt _ hr⟩)
    else (s059toF X v).map e
  have hZU : ∀ v ∈ U, v ∉ Z := fun v hv hz => by
    obtain ⟨w, hw, hx⟩ := hhits v hv
    rw [s187b_mem_Z.1 hz |>.2 w hw] at hx; exact Bool.false_ne_true hx
  have hBU' : ∀ v ∈ U, v ∉ B := fun v hv hb => Finset.disjoint_left.1 hBU hb hv
  have fB : ∀ v ∈ B, f v = some t := fun v hv => by simp only [f, hv, ↓reduceIte]
  have fZ : ∀ v ∈ Z, f v = some (hs ⟨v.val % r, Nat.mod_lt _ hr⟩) := fun v hv => by
    have : v ∉ B := (s187b_mem_Z.1 hv).1
    simp only [f, this, hv, ↓reduceIte]
  have fω : ∀ c, ∀ v ∈ X c, f v = some (e c) := fun c v hv => by
    have hU : v ∈ U := s062_sub_U X c hv
    simp only [f, hBU' v hU, hZU v hU, ↓reduceIte, s059toF_some hX hv, Option.map_some]
  have fnone : ∀ v, v ∉ B → v ∉ Z → v ∉ U → f v = none := fun v h1 h2 h3 => by
    have : s059toF X v = none := s059toF_none fun c hc => h3 (s062_sub_U X c hc)
    simp only [f, h1, h2, ↓reduceIte, this, Option.map_none]
  -- every point is in one of the four classes
  have hcls : ∀ v, (v ∈ B ∧ f v = some t) ∨ (v ∈ Z ∧ ∃ l, f v = some (hs l)) ∨
      (∃ c, v ∈ X c ∧ f v = some (e c)) ∨ (v ∉ B ∧ v ∉ Z ∧ v ∉ U ∧ f v = none) := by
    intro v
    by_cases h1 : v ∈ B
    · exact Or.inl ⟨h1, fB v h1⟩
    by_cases h2 : v ∈ Z
    · exact Or.inr (Or.inl ⟨h2, _, fZ v h2⟩)
    by_cases h3 : v ∈ U
    · obtain ⟨c, hc⟩ := s062_mem_U.1 h3
      exact Or.inr (Or.inr (Or.inl ⟨c, hc, fω c v hc⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, fnone v h1 h2 h3⟩))
  -- a central successor
  have hcen : ∀ u, ∃ w, x (u, w) = true ∧ f w = none := by
    intro u
    have h : M + 1 ≤ (s147pool (univ \ B) (fun w => s187bCen B u w) x).card :=
      hC i hi u
    obtain ⟨w, hw, hwU⟩ : ∃ w ∈ s147pool (univ \ B) (fun w => s187bCen B u w) x, w ∉ U := by
      by_contra hno
      push Not at hno
      have := card_le_card (show s147pool (univ \ B) (fun w => s187bCen B u w) x ⊆ U from hno)
      omega
    simp only [s147pool, mem_filter, Finset.mem_sdiff, mem_univ, true_and] at hw
    obtain ⟨hwB, ⟨w', hw', hx'⟩, hx⟩ := hw
    have hwZ : w ∉ Z := fun hz => by
      rw [(s187b_mem_Z.1 hz).2 w' hw'] at hx'; exact Bool.false_ne_true hx'
    exact ⟨w, hx, fnone w hwB hwZ hwU⟩
  -- a successor in each host's part
  have hhs : ∀ u (l : Fin r), ∃ w, x (u, w) = true ∧ f w = some (hs l) := by
    intro u l
    obtain ⟨w, hwl, hwB, hwz, hx⟩ := hB i hi u l.val l.isLt
    have hz : w ∈ Z := s187b_mem_Z.2 ⟨hwB, hwz⟩
    refine ⟨w, hx, ?_⟩
    rw [fZ w hz]
    congr 2
    exact Fin.ext hwl
  -- the loop of `t`
  have hloop : RG (some t) (some t) → ∀ w ∈ B, x (w, w) = true := fun hl => by
    have := hOK; simp only [s187bOK, hl, decide_true, ↓reduceIte] at this; exact this
  have hnoloop : ¬ RG (some t) (some t) → ∀ w ∈ B, ∀ w' ∈ B, x (w, w') = false := fun hl => by
    have := hOK; simp only [s187bOK, hl, decide_false] at this; exact this
  have hne_ht : ∀ l, hs l ≠ t := by
    intro l h
    have h1 := (hhost l).2.2 (hs l)
    have h2 := (hhost l).1
    rw [h] at h1 h2
    exact h2 h1
  refine ⟨f, ?_, ⟨fun u v huv => ?_, fun u τ hτ => ?_⟩⟩
  · -- surjective
    intro τ
    rcases τ with _ | u
    · obtain ⟨w, -, hw⟩ := hcen ⟨0, by
        obtain ⟨v, -⟩ := s187b_blk_nonempty (n := n) hj hi; exact lt_of_le_of_lt (Nat.zero_le _)
          v.isLt⟩
      exact ⟨w, hw⟩
    rcases hcov u with rfl | ⟨l, rfl⟩ | ⟨c, rfl⟩
    · obtain ⟨v, hv⟩ := s187b_blk_nonempty (n := n) hj hi
      exact ⟨v, fB v hv⟩
    · obtain ⟨v, -⟩ := s187b_blk_nonempty (n := n) hj hi
      obtain ⟨w, -, hw⟩ := hhs v l
      exact ⟨w, hw⟩
    · obtain ⟨v, hv⟩ := hXne c
      exact ⟨v, fω c v hv⟩
  · -- forth
    rcases hcls u with ⟨hu, fu⟩ | ⟨hu, l, fu⟩ | ⟨a, hu, fu⟩ | ⟨-, -, -, fu⟩ <;>
    rcases hcls v with ⟨hv, fv⟩ | ⟨hv, l', fv⟩ | ⟨b, hv, fv⟩ | ⟨-, -, -, fv⟩ <;>
    rw [fu, fv] <;> try exact (hc _).1
    all_goals try exact (hc _).2
    · by_contra hl
      rw [hnoloop hl u hu v hv] at huv; exact Bool.false_ne_true huv
    · exact ht _ (hne_ht l')
    · exact ht _ (he b).1
    · rw [(s187b_mem_Z.1 hu).2 v hv] at huv; exact (Bool.false_ne_true huv).elim
    · exact (hhost l).2.1 _ (hne_ht l')
    · exact (hhost l).2.1 _ (he b).1
    · exact (he a).2
    · exact (hhost l').2.2 _
    · by_contra hab
      rw [hforth a b u v hu hv hab] at huv; exact Bool.false_ne_true huv
  · -- back
    rcases τ with _ | τ
    · obtain ⟨w, hx, hw⟩ := hcen u
      exact ⟨w, hx, hw⟩
    rcases hcov τ with rfl | ⟨l, rfl⟩ | ⟨c, rfl⟩
    · -- into `P_t`
      rcases hcls u with ⟨hu, fu⟩ | ⟨hu, l, fu⟩ | ⟨a, hu, fu⟩ | ⟨hu, hz, hU, fu⟩
      · rw [fu] at hτ
        exact ⟨u, hloop hτ u hu, fB u hu⟩
      · rw [fu] at hτ; exact absurd hτ (hhost l).1
      · obtain ⟨w, hw, hx⟩ := hhits u (s062_sub_U X a hu)
        exact ⟨w, hx, fB w hw⟩
      · have : ¬ (∀ w ∈ B, x (u, w) = false) := fun h => hz (s187b_mem_Z.2 ⟨hu, h⟩)
        push Not at this
        obtain ⟨w, hw, hx⟩ := this
        exact ⟨w, by simpa using hx, fB w hw⟩
    · obtain ⟨w, hx, hw⟩ := hhs u l
      exact ⟨w, hx, hw⟩
    · -- into a small cluster
      have hu : ∀ a, u ∈ X a → s187bRed RG e (some a) (some c) := by
        intro a ha
        rcases hcls u with ⟨hu, -⟩ | ⟨hu, -⟩ | ⟨a', ha', fu⟩ | ⟨-, -, hU, -⟩
        · exact absurd hu (hBU' u (s062_sub_U X a ha))
        · exact absurd hu (hZU u (s062_sub_U X a ha))
        · have : a = a' := by
            by_contra hne; exact Finset.disjoint_left.1 (hX a a' hne) ha ha'
          subst this
          rw [fu] at hτ; exact hτ
        · exact absurd (s062_sub_U X a ha) hU
      obtain ⟨w, hw, hx⟩ := hback u c hu
      exact ⟨w, hx, fω c w hw⟩


/-- **The partition** (Theorem 187 without a source), from a good configuration of a scheme of
Theorem 184 for `ℱ \ {t, hosts}`. -/
theorem s187b_mapsOnto {t : Fin m} (hs : Fin r → Fin m) (e : Fin k → Fin m)
    (hc : ∀ a, RG none a ∧ RG a none)
    (hcov : ∀ u, u = t ∨ (∃ l, hs l = u) ∨ ∃ i, e i = u)
    (hhost : ∀ l, ¬ RG (some (hs l)) (some t) ∧ (∀ u, u ≠ t → RG (some (hs l)) (some u)) ∧
      ∀ u, RG (some u) (some (hs l)))
    (ht : ∀ u, u ≠ t → RG (some t) (some u)) (he : ∀ i, e i ≠ t ∧ RG (some (e i)) (some t))
    {sc : S184Scheme k} {kk : Fin k → ℕ} (hk1 : ∀ c, 1 ≤ kk c) {ω : Fin k → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n kk) {x : Fin n × Fin n → Bool} (hG : s184Good (s187bRed RG e) sc ω x)
    {j : ℕ} (hj : 1 ≤ j) (hr : 0 < r)
    (hEv : s187bEv j (∑ c, kk c) r (decide (RG (some t) (some t))) x) :
    Modal.MapsOnto (fun u v : Fin n => x (u, v) = true) RG := by
  classical
  have hUc : (s062U ω).card = ∑ c, kk c := s062_card_U hω
  refine s187b_mapsOnto_abs hs e hc hcov hhost ht he (s062_mem_cfg.1 hω).2 (fun c => ?_)
    hUc.le ?_ (fun a b u v hu hv hab => hG.1 _ (s184_mem_A.2 ⟨a, b, hab, hu, hv⟩)) ?_ hj hr hEv
  · exact Finset.card_pos.1 (by rw [(s062_mem_cfg.1 hω).1 c]; exact hk1 c)
  · rw [← hUc]; simpa using card_le_univ (s062U ω)
  · intro u c h
    by_contra hno
    push Not at hno
    have hno' : ∀ w ∈ ω c, x (u, w) = false := fun w hw => by simpa using hno w hw
    obtain ⟨c', hc', hu⟩ := (s184_Z_iff hω hG c u).1 hno'
    exact hc' (h c' hu)

end part

end Modal.Random
