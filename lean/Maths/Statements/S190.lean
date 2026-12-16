import Maths.Random.S190Asym
import Maths.Modal.Congruence

/-!
# S190 = Theorem 190 (out-forests with hosts, with or without an anchor), monograph chapter 7

Source: `thesis/statements/190-out-forests-with-hosts.md`; monograph chapter 7 (`\stno{190}`).

## The statement (book)

Let `ℱ'` be a frame with a central point in which every non-central point has a loop. A *host*
is a non-central point `h` that receives an arrow from every non-central point and sends one to
every non-central point except exactly one, its *guest*; the other non-central points are
*ordinary*. `ℱ'` is an *out-forest with hosts* if every ordinary point is missed by at most one
other ordinary point (its parent) and no ordinary point is its own ancestor.

**Theorem 190.** Let `ℱ` have a central point and either (a) `ℱ` is an out-forest with hosts, or
(b) `ℱ` has a non-central point `y` with a host `h_y` (Theorem 17's sense) and `ℱ \ y` is an
out-forest with hosts. Then for every `0 < p < 1` the probability that the random frame has an
`ℱ`-partition tends to `1`.

## Formal statements (verified; no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`)

* `OutForestHosts RF x₀ Dm`: the book's definition for the subframe on the points satisfying
  `Dm` (`Dm = (· ≠ y)` for `ℱ \ y`, `Dm = True` for `ℱ`), with `BookHost`, `BookOrd`, `BookPar`;
  "no ordinary point is its own ancestor" as `¬ TransGen BookPar t t`.
* **`S190b`**: `IsCentral RF x₀ → s017IsHost RF x₀ h_y y → OutForestHosts RF x₀ (· ≠ y) →
  Present p RF`, every `0 < p < 1`; `S190b_chi`: `χ_ℱ ∉ ML^as`.
* **`S190a`**: `IsCentral RF x₀ → OutForestHosts RF x₀ (fun _ => True) → Present p RF`;
  `S190a_chi`. Nothing about the loop of `y` or the arrows at `y` is assumed in (b), as in the book.
* Data forms `S190b_data` (`S190Hyp`), `S190a_data` (`BData`), from which the book forms follow by
  `bdata_of_book`.
* **Seven-point classes** (`S190_seven`): the classes with presence codes 38654704631 and
  42882563579 (the two classes settled by (a)) and 33821294587, 42949599223, 16433149943,
  1400763871 (four of the 1,242 settled by (b), with 5, 5, 9 and 13 missing arrows) are present
  for every `0 < p < 1` (hypotheses by `decide`; the parents and guests were read off by a scratch
  script, `thesis/scripts/thm190_check.py`'s tests).

## How (differences from the book's proof)

* (a) is reduced to (b): `ℱ` with two extra points `y` (all arrows) and `h_y` (all arrows but
  `h_y → y`) maps onto `ℱ` (both to `x₀`), and satisfies (b) (`mapsOnto_ext`, `S190a_data`).
* (b): the anchor `v` is the first point of a fixed residue class `W_y` whose loop is as that of
  `y` (book: among the first `⌈log n⌉` points), and every cluster lies in a single *cell* of its
  own residue class (arrow to `v` as `t → y`, from `v` as `y → t`), as in the Lean proof of S58;
  so `v`'s arrows into clusters need no separate estimate. The free points other than `x₀, h_y`
  get their whole cell; the rest goes to `x₀` or `h_y` by its arrow to `v` (the book's `A`,
  `P_{h_y}`). Conditioning on the arrows at `v` fixes the cells; on fixed blocks the stages are
  conditioned on the arrows examined before (`Kle`, by rank) as in the book. A guest's cluster is a
  `ρ`-subset of `missed P_u (C_t)` hit by every point outside `P_u` and the cells of its hosts
  (Lemma 84 = `stage_cover` with fewer sources), and a host's cluster is the set of points of its
  cell that send no arrow into it (`stage_host`, a transposed `stage_last`).
* One constant per level (`lev = N₀ - rank`) instead of the book's `c_u, K_u` per point;
  Chebyshev instead of Chernoff; the book's upper bounds `|D_t|, |R_h| ≤ L²` are not needed.
* The partition is checked through the partition conditions of Lemma 38 (`s038PartCond` form),
  case by case as in the book (`fmap_pmorphism`).

## Not verified

* The rate (only the limit); the counts (2 + 1,242 seven-point classes, 5/5, 14/41, 41/409 at
  four to six points); that no absent or oscillating class satisfies the hypotheses; the classifier
  rules `hostedOutForest`, `anchoredHostedOutForest` against the definition.
-/

namespace Modal.S190

open Modal Modal.Random Filter Topology Finset

set_option linter.unusedSectionVars false

variable {S : Type*} [Fintype S] [DecidableEq S]

/-! ## The book's definitions -/

/-- A host of the subframe on `Dm` with central point `x₀`. -/
def BookHost (RF : S → S → Prop) (x0 : S) (Dm : S → Prop) (h : S) : Prop :=
  Dm h ∧ h ≠ x0 ∧ (∀ u, Dm u → u ≠ x0 → RF u h) ∧
    ∃ g, Dm g ∧ g ≠ x0 ∧ ¬ RF h g ∧ ∀ g', Dm g' → g' ≠ x0 → ¬ RF h g' → g' = g

/-- An ordinary point: non-central, not a host. -/
def BookOrd (RF : S → S → Prop) (x0 : S) (Dm : S → Prop) (a : S) : Prop :=
  Dm a ∧ a ≠ x0 ∧ ¬ BookHost RF x0 Dm a

/-- `u` is a parent of `t`: two different ordinary points, `u ↛ t`. -/
def BookPar (RF : S → S → Prop) (x0 : S) (Dm : S → Prop) (u t : S) : Prop :=
  BookOrd RF x0 Dm u ∧ BookOrd RF x0 Dm t ∧ u ≠ t ∧ ¬ RF u t

/-- **An out-forest with hosts** (the subframe on `Dm`, central point `x₀`). -/
structure OutForestHosts (RF : S → S → Prop) (x0 : S) (Dm : S → Prop) : Prop where
  loops : ∀ a, Dm a → a ≠ x0 → RF a a
  one_parent : ∀ t u u', BookPar RF x0 Dm u t → BookPar RF x0 Dm u' t → u = u'
  acyclic : ∀ t, ¬ Relation.TransGen (BookPar RF x0 Dm) t t

/-- The data form: the absent arrows inside `Dm` are the parent arrows and the host arrows. -/
structure BData (RF : S → S → Prop) (Dm : S → Prop) (D : HData S) : Prop where
  arrows : ∀ a b, Dm a → Dm b → (¬ RF a b ↔ D.par b = some a ∨ D.gst a = some b)
  ok : HOk D
  out_par : ∀ a, ¬ Dm a → D.par a = none
  out_gst : ∀ a, ¬ Dm a → D.gst a = none
  out_child : ∀ a, ¬ Dm a → ¬ HasChild D a
  out_host : ∀ a, ¬ Dm a → ¬ HasHost D a

/-- **The book's definition gives the data.** -/
theorem bdata_of_book {RF : S → S → Prop} {x0 : S} {Dm : S → Prop} (hx : IsCentral RF x0)
    (H : OutForestHosts RF x0 Dm) : ∃ D : HData S, BData RF Dm D := by
  classical
  let P := BookPar RF x0 Dm
  let par : S → Option S := fun t => if h : ∃ u, P u t then some h.choose else none
  let gst : S → Option S := fun h =>
    if hh : BookHost RF x0 Dm h then some hh.2.2.2.choose else none
  let A : S → Finset S := fun t => univ.filter fun a => Relation.TransGen P a t
  have hpar : ∀ t u, par t = some u ↔ P u t := by
    intro t u
    simp only [par]
    split_ifs with h
    · simp only [Option.some.injEq]
      exact ⟨fun e => e ▸ h.choose_spec, fun hu => H.one_parent t _ _ h.choose_spec hu⟩
    · simp only [false_iff]
      exact fun hu => h ⟨u, hu⟩
  have hgst : ∀ h g, gst h = some g ↔ BookHost RF x0 Dm h ∧ Dm g ∧ g ≠ x0 ∧ ¬ RF h g := by
    intro h g
    simp only [gst]
    split_ifs with hh
    · simp only [Option.some.injEq]
      have hs := hh.2.2.2.choose_spec
      exact ⟨fun e => e ▸ ⟨hh, hs.1, hs.2.1, hs.2.2.1⟩,
        fun ⟨_, h1, h2, h3⟩ => (hs.2.2.2 g h1 h2 h3).symm⟩
    · simp only [false_iff]
      exact fun h' => hh h'.1
  have hrank : ∀ c u, par c = some u → (A u).card < (A c).card := by
    intro c u hcu
    have hc : P u c := (hpar c u).1 hcu
    refine Finset.card_lt_card ⟨fun a ha => ?_, fun hsub => ?_⟩
    · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact Relation.TransGen.tail ha hc
    · have : u ∈ A c := by simp [A]; exact Relation.TransGen.single hc
      have := hsub this
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact H.acyclic u this
  let D : HData S := ⟨par, gst, fun t => (A t).card, hrank⟩
  have hostrecv : ∀ h g, gst h = some g → ∀ u, Dm u → u ≠ x0 → RF u h := fun h g hg =>
    ((hgst h g).1 hg).1.2.2.1
  have hostdm : ∀ h g, gst h = some g → Dm h ∧ h ≠ x0 := fun h g hg =>
    ⟨((hgst h g).1 hg).1.1, ((hgst h g).1 hg).1.2.1⟩
  refine ⟨D, ⟨?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩⟩
  · intro a b ha hb
    show ¬ RF a b ↔ par b = some a ∨ gst a = some b
    rw [hpar, hgst]
    constructor
    · intro hn
      have hax : a ≠ x0 := fun e => hn (e ▸ (hx.2 b).1)
      have hbx : b ≠ x0 := fun e => hn (e ▸ (hx.2 a).2)
      by_cases hah : BookHost RF x0 Dm a
      · exact Or.inr ⟨hah, hb, hbx, hn⟩
      · by_cases hbh : BookHost RF x0 Dm b
        · exact absurd (hbh.2.2.1 a ha hax) hn
        · have hab : a ≠ b := fun e => hn (e ▸ H.loops a ha hax)
          exact Or.inl ⟨⟨ha, hax, hah⟩, ⟨hb, hbx, hbh⟩, hab, hn⟩
    · rintro (h | h)
      · exact h.2.2.2
      · exact h.2.2.2
  · intro h g hg
    show par h = none
    rcases hp : par h with _ | u
    · rfl
    · exact absurd ((hgst h g).1 hg).1 ((hpar h u).1 hp).2.1.2.2
  · rintro h g hg ⟨h', hh'⟩
    have := (hgst h' h).1 hh'
    have hd := hostdm h' h hh'
    exact this.2.2.2 (hostrecv h g hg h' hd.1 hd.2)
  · rintro h g hg ⟨c, hc⟩
    exact ((hpar c h).1 hc).1.2.2 ((hgst h g).1 hg).1
  · intro a ha
    show par a = none
    rcases hp : par a with _ | u
    · rfl
    · exact absurd ((hpar a u).1 hp).2.1.1 ha
  · intro a ha
    show gst a = none
    rcases hp : gst a with _ | g
    · rfl
    · exact absurd ((hgst a g).1 hp).1.1 ha
  · rintro a ha ⟨c, hc⟩
    exact ha ((hpar c a).1 hc).1.1
  · rintro a ha ⟨h, hh⟩
    exact ha ((hgst h a).1 hh).2.1

/-! ## Theorem 190 (b) -/

variable {p : ℝ}

lemma present_of_eventually {RF : S → S → Prop}
    (h : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, prob p (fun E : Config n => ¬ MapsOnto (rel E) RF) ≤ ε)
    (hp0 : 0 < p) (hp1 : p < 1) : Present p RF := by
  unfold Present
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun a ha =>
    Eventually.of_forall fun n => (prob_le_one hp0.le hp1.le _).trans_lt ha⟩
  filter_upwards [h _ (by linarith : 0 < (1 - a) / 2)] with n hn
  have := prob_add_not (p := p) (fun E : Config n => MapsOnto (rel E) RF)
  linarith

/-- **Theorem 190 (b)**, data form. -/
theorem S190b_data (hp0 : 0 < p) (hp1 : p < 1) {RF : S → S → Prop} {x0 y hy : S} {D : HData S}
    (H : S190Hyp RF x0 y hy D) : Present p RF :=
  present_of_eventually (fun _ hε => s190_eventually hp0 hp1 H hε) hp0 hp1

/-- **Theorem 190 (b)**: a frame with a central point `x₀`, a point `y` with a host `h_y`, and
`ℱ \ y` an out-forest with hosts, is present, for every `0 < p < 1`. -/
theorem S190b (hp0 : 0 < p) (hp1 : p < 1) {RF : S → S → Prop} {x0 y hy : S}
    (hx : IsCentral RF x0) (hhost : s017IsHost RF x0 hy y)
    (H : OutForestHosts RF x0 (· ≠ y)) : Present p RF := by
  obtain ⟨D, hD⟩ := bdata_of_book hx H
  refine S190b_data hp0 hp1 (x0 := x0) (y := y) (hy := hy) (D := D)
    ⟨hx, hhost, fun a b ha hb => hD.arrows a b ha hb, hD.ok, hD.out_par y (by simp),
      hD.out_gst y (by simp), hD.out_child y (by simp), hD.out_host y (by simp)⟩

/-! ## Theorem 190 (a), by reduction to (b) -/

/-- `ℱ` with two new points: `none` (`y`, all arrows) and `some none` (`h_y`, all arrows but
`h_y → y`). -/
def ext (RF : S → S → Prop) : Option (Option S) → Option (Option S) → Prop
  | some (some a), some (some b) => RF a b
  | some none, none => False
  | _, _ => True

/-- The extension maps onto `ℱ` (the new points to `x₀`). -/
lemma mapsOnto_ext {RF : S → S → Prop} {x0 : S} (hx : IsCentral RF x0) :
    MapsOnto (ext RF) RF := by
  let π : Option (Option S) → S := fun a => match a with
    | some (some a) => a
    | _ => x0
  refine ⟨π, fun a => ⟨some (some a), rfl⟩, ⟨fun u w huw => ?_, fun u t ht => ?_⟩⟩
  · rcases u with _ | _ | a <;> rcases w with _ | _ | b
    all_goals first
      | exact hx.1
      | exact (hx.2 _).1
      | exact (hx.2 _).2
      | exact huw
  · refine ⟨some (some t), ?_, rfl⟩
    rcases u with _ | _ | a
    · trivial
    · trivial
    · exact ht

/-- The data of the extension. -/
def extData (D : HData S) : HData (Option (Option S)) where
  par := fun a => match a with
    | some (some t) => (D.par t).map fun u => some (some u)
    | _ => none
  gst := fun a => match a with
    | some (some t) => (D.gst t).map fun u => some (some u)
    | _ => none
  rank := fun a => match a with
    | some (some t) => D.rank t
    | _ => 0
  rank_lt := by
    intro c u h
    rcases c with _ | _ | c
    · exact absurd h (by simp)
    · exact absurd h (by simp)
    · obtain ⟨u', hu', rfl⟩ := Option.map_eq_some_iff.1 h
      exact D.rank_lt c u' hu'

lemma extData_par_some {D : HData S} {c : Option (Option S)} {u : Option (Option S)}
    (h : (extData D).par c = some u) : ∃ c' u', c = some (some c') ∧ u = some (some u') ∧
      D.par c' = some u' := by
  rcases c with _ | _ | c
  · exact absurd h (by simp [extData])
  · exact absurd h (by simp [extData])
  · obtain ⟨u', hu', rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨c, u', rfl, rfl, hu'⟩

lemma extData_gst_some {D : HData S} {c : Option (Option S)} {u : Option (Option S)}
    (h : (extData D).gst c = some u) : ∃ c' u', c = some (some c') ∧ u = some (some u') ∧
      D.gst c' = some u' := by
  rcases c with _ | _ | c
  · exact absurd h (by simp [extData])
  · exact absurd h (by simp [extData])
  · obtain ⟨u', hu', rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨c, u', rfl, rfl, hu'⟩

lemma extData_par (D : HData S) (c u : S) :
    (extData D).par (some (some c)) = some (some (some u)) ↔ D.par c = some u := by
  simp [extData]

lemma extData_gst (D : HData S) (c u : S) :
    (extData D).gst (some (some c)) = some (some (some u)) ↔ D.gst c = some u := by
  simp [extData]

/-- The extension satisfies the hypotheses of (b). -/
theorem ext_hyp {RF : S → S → Prop} {x0 : S} {D : HData S} (hx : IsCentral RF x0)
    (hD : BData RF (fun _ => True) D) :
    S190Hyp (ext RF) (some (some x0)) none (some none) (extData D) := by
  have nochild : ∀ a, (∀ t, a ≠ some (some t)) → ¬ HasChild (extData D) a := by
    rintro a ha ⟨c, hc⟩
    obtain ⟨_, u', _, rfl, _⟩ := extData_par_some hc
    exact ha u' rfl
  have nohost : ∀ a, (∀ t, a ≠ some (some t)) → ¬ HasHost (extData D) a := by
    rintro a ha ⟨c, hc⟩
    obtain ⟨_, u', _, rfl, _⟩ := extData_gst_some hc
    exact ha u' rfl
  refine ⟨⟨hx.1, fun u => ?_⟩, ⟨by simp, by simp, by simp, fun h => h, fun i _ _ => ?_,
    fun i _ => ?_⟩, ?_, ⟨?_, ?_, ?_⟩, rfl, rfl, nochild none (by simp), nohost none (by simp)⟩
  · rcases u with _ | _ | a
    · exact ⟨trivial, trivial⟩
    · exact ⟨trivial, trivial⟩
    · exact hx.2 a
  · rcases i with _ | _ | a <;> trivial
  · rcases i with _ | _ | a <;> trivial
  · intro a b ha hb
    rcases a with _ | _ | a
    · exact absurd rfl ha
    · rcases b with _ | _ | b
      · exact absurd rfl hb
      · simp [ext, extData]
      · simp [ext, extData]
    · rcases b with _ | _ | b
      · exact absurd rfl hb
      · simp [ext, extData]
      · simp only [ext, extData, Option.map_eq_some_iff, Option.some.injEq, exists_eq_right]
        exact hD.arrows a b trivial trivial
  · intro h g hg
    obtain ⟨h', g', rfl, rfl, hg'⟩ := extData_gst_some hg
    simp [extData, hD.ok.host_par h' g' hg']
  · rintro h g hg ⟨h'', hh''⟩
    obtain ⟨h', g', rfl, rfl, hg'⟩ := extData_gst_some hg
    obtain ⟨k, _, rfl, he, hk⟩ := extData_gst_some hh''
    simp only [Option.some.injEq] at he
    subst he
    exact hD.ok.host_nohost h' g' hg' ⟨k, hk⟩
  · rintro h g hg ⟨c, hc⟩
    obtain ⟨h', g', rfl, rfl, hg'⟩ := extData_gst_some hg
    obtain ⟨c', _, rfl, he, hc'⟩ := extData_par_some hc
    simp only [Option.some.injEq] at he
    subst he
    exact hD.ok.host_nochild h' g' hg' ⟨c', hc'⟩

/-- **Theorem 190 (a)**, data form. -/
theorem S190a_data (hp0 : 0 < p) (hp1 : p < 1) {RF : S → S → Prop} {x0 : S} {D : HData S}
    (hx : IsCentral RF x0) (hD : BData RF (fun _ => True) D) : Present p RF := by
  have hext : Present p (ext RF) := S190b_data hp0 hp1 (ext_hyp hx hD)
  have hon := mapsOnto_ext (RF := RF) hx
  unfold Present at hext ⊢
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hext tendsto_const_nhds
    (fun n => prob_mono hp0.le hp1.le fun E h => MapsOnto.trans h hon)
    (fun n => prob_le_one hp0.le hp1.le _)

/-- **Theorem 190 (a)**: an out-forest with hosts is present, for every `0 < p < 1`. -/
theorem S190a (hp0 : 0 < p) (hp1 : p < 1) {RF : S → S → Prop} {x0 : S}
    (hx : IsCentral RF x0) (H : OutForestHosts RF x0 (fun _ => True)) : Present p RF := by
  obtain ⟨D, hD⟩ := bdata_of_book hx H
  exact S190a_data hp0 hp1 hx hD

theorem S190a_chi (hp0 : 0 < p) (hp1 : p < 1) {RF : S → S → Prop} {x0 : S}
    (hx : IsCentral RF x0) (H : OutForestHosts RF x0 (fun _ => True)) : chi RF ∉ MLas p S := by
  intro hc
  have hab := (chi_mem_MLas_iff_absent hp0 hp1.le RF).1 hc
  have := tendsto_nhds_unique hab (S190a hp0 hp1 hx H)
  norm_num at this

theorem S190b_chi (hp0 : 0 < p) (hp1 : p < 1) {RF : S → S → Prop} {x0 y hy : S}
    (hx : IsCentral RF x0) (hhost : s017IsHost RF x0 hy y)
    (H : OutForestHosts RF x0 (· ≠ y)) : chi RF ∉ MLas p S := by
  intro hc
  have hab := (chi_mem_MLas_iff_absent hp0 hp1.le RF).1 hc
  have := tendsto_nhds_unique hab (S190b hp0 hp1 hx hhost H)
  norm_num at this

/-! ## Seven-point classes -/

/-- A map `Option (Fin 6) → Option (Option (Fin 6))` from a list of 0-based indices. -/
def ofList (L : List (Option ℕ)) : Option (Fin 6) → Option (Option (Fin 6))
  | none => none
  | some i => match L.getD i.val none with
    | none => none
    | some j => if h : j < 6 then some (some ⟨j, h⟩) else none

/-- A rank from a list. -/
def rkList (R : List ℕ) : Option (Fin 6) → ℕ
  | none => 0
  | some i => R.getD i.val 0

/-- Data from lists (parents, guests, ranks). -/
def mkData (P G : List (Option ℕ)) (R : List ℕ)
    (h : ∀ c u, ofList P c = some u → rkList R u < rkList R c) : HData (Option (Fin 6)) :=
  ⟨ofList P, ofList G, rkList R, h⟩

/-- Class 38654704631 (missing arrows 14 25 63 64 65; (a)). -/
def d38654704631 : HData (Option (Fin 6)) :=
  mkData [none, none, some 5, some 5, some 5, none] [some 3, some 4, none, none, none, none]
    [0, 0, 1, 1, 1, 0] (by decide)

/-- Class 42882563579 (missing arrows 13 24 53 64 65; (a)). -/
def d42882563579 : HData (Option (Fin 6)) :=
  mkData [none, none, some 4, some 5, some 5, none] [some 2, some 3, none, none, none, none]
    [0, 0, 2, 1, 1, 0] (by decide)

/-- Class 33821294587 (missing arrows 13 42 43 56 66; (b), `y = y₆`, `h_y = y₅`). -/
def d33821294587 : HData (Option (Fin 6)) :=
  mkData [none, some 3, some 3, none, none, none] [some 2, none, none, none, none, none]
    [0, 1, 1, 0, 0, 0] (by decide)

/-- Class 42949599223 (missing arrows 14 32 35 64 65; (b), `y = y₄`, `h_y = y₁`). -/
def d42949599223 : HData (Option (Fin 6)) :=
  mkData [none, some 2, none, none, some 2, none] [none, none, none, none, none, some 4]
    [0, 1, 0, 0, 1, 0] (by decide)

/-- Class 16433149943 (9 missing arrows 14 26 36 46 53 54 56 65 66; (b), `y = y₆`,
`h_y = y₂`). -/
def d16433149943 : HData (Option (Fin 6)) :=
  mkData [none, none, some 4, some 4, none, none] [some 3, none, none, none, none, none]
    [0, 0, 1, 1, 0, 0] (by decide)

/-- Class 1400763871 (13 missing arrows 16 24 26 36 46 53 54 56 62 63 64 65 66; (b), `y = y₆`,
`h_y = y₁`). -/
def d1400763871 : HData (Option (Fin 6)) :=
  mkData [none, none, some 4, some 4, none, none] [none, some 3, none, none, none, none]
    [0, 0, 1, 1, 0, 0] (by decide)

theorem hyp_a_38654704631 : BData (s017codeFrame 6 38654704631) (fun _ => True) d38654704631 :=
  ⟨by decide, ⟨by decide, by unfold HasHost; decide, by unfold HasChild; decide⟩,
    fun _ h => absurd trivial h, fun _ h => absurd trivial h, fun _ h => absurd trivial h,
    fun _ h => absurd trivial h⟩

theorem hyp_a_42882563579 : BData (s017codeFrame 6 42882563579) (fun _ => True) d42882563579 :=
  ⟨by decide, ⟨by decide, by unfold HasHost; decide, by unfold HasChild; decide⟩,
    fun _ h => absurd trivial h, fun _ h => absurd trivial h, fun _ h => absurd trivial h,
    fun _ h => absurd trivial h⟩

theorem hyp_b_33821294587 : S190Hyp (s017codeFrame 6 33821294587) none (some 5) (some 4)
    d33821294587 :=
  ⟨s017codeFrame_central 6 _, by unfold s017IsHost; decide, by decide,
    ⟨by decide, by unfold HasHost; decide, by unfold HasChild; decide⟩, by decide, by decide,
    by unfold HasChild; decide, by unfold HasHost; decide⟩

theorem hyp_b_42949599223 : S190Hyp (s017codeFrame 6 42949599223) none (some 3) (some 0)
    d42949599223 :=
  ⟨s017codeFrame_central 6 _, by unfold s017IsHost; decide, by decide,
    ⟨by decide, by unfold HasHost; decide, by unfold HasChild; decide⟩, by decide, by decide,
    by unfold HasChild; decide, by unfold HasHost; decide⟩

theorem hyp_b_16433149943 : S190Hyp (s017codeFrame 6 16433149943) none (some 5) (some 1)
    d16433149943 :=
  ⟨s017codeFrame_central 6 _, by unfold s017IsHost; decide, by decide,
    ⟨by decide, by unfold HasHost; decide, by unfold HasChild; decide⟩, by decide, by decide,
    by unfold HasChild; decide, by unfold HasHost; decide⟩

theorem hyp_b_1400763871 : S190Hyp (s017codeFrame 6 1400763871) none (some 5) (some 0)
    d1400763871 :=
  ⟨s017codeFrame_central 6 _, by unfold s017IsHost; decide, by decide,
    ⟨by decide, by unfold HasHost; decide, by unfold HasChild; decide⟩, by decide, by decide,
    by unfold HasChild; decide, by unfold HasHost; decide⟩

/-- **Six seven-point classes settled by Theorem 190** are present, for every `0 < p < 1`. -/
theorem S190_seven (hp0 : 0 < p) (hp1 : p < 1) :
    Present p (s017codeFrame 6 38654704631) ∧ Present p (s017codeFrame 6 42882563579) ∧
    Present p (s017codeFrame 6 33821294587) ∧ Present p (s017codeFrame 6 42949599223) ∧
    Present p (s017codeFrame 6 16433149943) ∧ Present p (s017codeFrame 6 1400763871) :=
  ⟨S190a_data hp0 hp1 (s017codeFrame_central 6 _) hyp_a_38654704631,
    S190a_data hp0 hp1 (s017codeFrame_central 6 _) hyp_a_42882563579,
    S190b_data hp0 hp1 hyp_b_33821294587, S190b_data hp0 hp1 hyp_b_42949599223,
    S190b_data hp0 hp1 hyp_b_16433149943, S190b_data hp0 hp1 hyp_b_1400763871⟩

end Modal.S190
