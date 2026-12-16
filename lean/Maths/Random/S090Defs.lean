import Maths.Statements.S088
import Maths.Random.S090Prob

/-!
# S90 (monograph Theorem 5.15, `thm:criterion-with-leaves`): the definitions

Source: `thesis/statements/090-*.md` and the monograph, chapter 5, section "Leaves"
(`def:sharply-bounded-with-leaves`). The notation of Theorem 88 (`Maths/Statements/S088.lean`)
is reused: `s088Excluded`, `s088Forced` (`R_S`), `s088Crude`, `s088CycleCover`, `s088NoReturn`.
Write `q = 1 - p` and `log_{1/q} x = s090lg q x`.

## The definition (`S090Data`, `S090Data.Valid`, `s090SharpLeaves`)

`S ⊊ V` is *sharply bounded with leaves* for `p` if it is not excluded and there are
* a core `R0 ⊆ R_S`, a disjoint union of cycles of absent arrows (`σ`, as in Theorem 88);
* roles for the points of `S \ R0`: leaves `Lf`, pendants `U`, paid points `Pd` (a partition);
  a leaf `u` has a core point `α u ∈ R0`; a pendant `u` a forced point `α u ∉ R0`, `α u ≠ u`,
  `α` injective on `U`, no pendant returns; each leaf and pendant has an *own pair*
  `own u ∈ {(u, α u), (α u, u)}`, an absent arrow;
* a set `Gv` of *given* pairs `(c, u) ∈ S × S`, `c ↛ u`, not both in `R0`, not an own pair,
  each given to one of its ends `rcv e`: to a leaf, or to a paid point if the other end
  (`s090other`) is forced (for `(u, u)`: `u` paid and forced);
* every paid point has `e_u ≥ 2` given pairs (`s090cnt`);
* a set `Mg ⊆ R0` of core points with merged leaves (`S090Data.Valid.merged`): at least two
  leaves, all forced, none the anchor of a pendant, own pairs of the same direction, every given
  pair with an end among them given to a paid point and in a complete *family*; the number of
  families (the given pairs at a representative leaf `rep t`) is `J ≥ 1` with `q^J ≤ 1/2`;
* costs `δ t` for `t ∈ R0`, each one of the lines that apply (`S090Data.Valid.cost`): merged
  `log_{1/q} ζ_m`; no leaf `0`; `Θ_t = ∑_{leaves u} q^{d_u} < 1`: `log_{1/q} 1/(1 - Θ_t)`; one
  leaf, capped (forced, with a forced pendant): `log_{1/q} 4`; one leaf `u`, tied (forced,
  `d_u + m_u ≥ 1`, `q^{d_u + m_u} ≤ 1/2`): `log_{1/q} 4 - d_u`;
* the requirement (S): `∑_{t ∈ R0} δ_t < ∑_{u paid} γ_u`, with the gain
  `γ_u = inf_{k ≥ 1} (k (e_u - 1) + i_u log_{1/q} 1/(1 - q^k))` (`s090gain`), `i_u` the pins
  of `u`: forced points `t ≠ u`, not merged leaves, with `t → u` (`s090pins`).

The book takes `δ_t` as the least of the lines that apply; since nothing else depends on the
choice of line, "(S) for the least lines" is the same as "(S) for some choice of lines", which
is what `cost` and `req` say. The number of families is counted as the number of given pairs
with an end at the representative leaf (each family has exactly one such pair).

`s090Criterion RF p`: every `S ⊊ V` is excluded, crudely bounded, or sharply bounded with
leaves for `p`.

## Also here

* `s090N4`, `s090_master`: the partition gives the events (N1)–(N3) of Theorem 88 and (N4).
* The merged clusters (`s090Phi`) and the event they satisfy (`s090_phi_event`).
-/

namespace Modal.Random

open Finset Filter Topology
open scoped Nat

section defs

variable {V : Type*} [Fintype V] [DecidableEq V] (RF : V → V → Prop) [DecidableRel RF]

/-- `log_{1/q} x`. -/
noncomputable def s090lg (q x : ℝ) : ℝ := Real.log x / Real.log (1 / q)

/-- `ζ_m = (1+m)^{1+m}/m^m`. -/
noncomputable def s090zeta (m : ℕ) : ℝ := ((1 : ℝ) + m) ^ (1 + m) / (m : ℝ) ^ m

/-- The gain `γ = inf_{k ≥ 1} (k (e - 1) + i log_{1/q} 1/(1 - q^k))` of a paid point with `e`
given pairs and `i` pins (the index `k + 1` runs over `k ≥ 1`). -/
noncomputable def s090gain (q : ℝ) (e i : ℕ) : ℝ :=
  ⨅ k : ℕ, (((k : ℝ) + 1) * ((e : ℝ) - 1) + i * s090lg q (1 / (1 - q ^ (k + 1))))

omit [Fintype V] in
/-- The other end of a pair `e` with respect to the end `v`. -/
def s090other (e : V × V) (v : V) : V := if v = e.1 then e.2 else e.1

omit [Fintype V] in
/-- The number of given pairs given to `u`. -/
def s090cnt (Gv : Finset (V × V)) (rcv : V × V → V) (u : V) : ℕ :=
  (Gv.filter fun e => rcv e = u).card

omit [Fintype V] in
/-- `m_u`: the given pairs between `u` and paid points that are given to the paid points. -/
def s090mcnt (Gv : Finset (V × V)) (rcv : V × V → V) (Pd : Finset V) (u : V) : ℕ :=
  (Gv.filter fun e => rcv e ∈ Pd ∧ s090other e (rcv e) = u).card

omit [Fintype V] in
/-- The leaves of a core point `t`. -/
def s090leaves (Lf : Finset V) (α : V → V) (t : V) : Finset V := Lf.filter fun u => α u = t

/-- The choices of `def:sharply-bounded-with-leaves`. -/
structure S090Data (V : Type*) where
  /-- the core -/
  R0 : Finset V
  /-- its cycles -/
  σ : Equiv.Perm V
  /-- the leaves -/
  Lf : Finset V
  /-- the pendants -/
  U : Finset V
  /-- the paid points -/
  Pd : Finset V
  /-- the anchors of leaves and pendants -/
  α : V → V
  /-- the own pairs of leaves and pendants -/
  own : V → V × V
  /-- the given pairs -/
  Gv : Finset (V × V)
  /-- the end a given pair is given to -/
  rcv : V × V → V
  /-- the core points whose leaves are merged -/
  Mg : Finset V
  /-- a representative leaf of each such core point -/
  rep : V → V
  /-- the costs -/
  δ : V → ℝ

namespace S090Data

variable {RF}
variable (d : S090Data V)

/-- The merged leaves. -/
def ML : Finset V := d.Lf.filter fun u => d.α u ∈ d.Mg

/-- `d_u`, the given pairs of a leaf `u`; `e_u` for a paid point. -/
def dcnt (u : V) : ℕ := s090cnt d.Gv d.rcv u

/-- `m_u`. -/
def mcnt (u : V) : ℕ := s090mcnt d.Gv d.rcv d.Pd u

/-- `Θ_t = ∑_{leaves u of t} q^{d_u}`. -/
noncomputable def Θ (q : ℝ) (t : V) : ℝ := ∑ u ∈ s090leaves d.Lf d.α t, q ^ d.dcnt u

/-- The number of families of a merged core point `t`: given pairs at `rep t`. -/
def J (t : V) : ℕ := (d.Gv.filter fun e => e.1 = d.rep t ∨ e.2 = d.rep t).card

variable (RF) in
/-- The pins of a paid point `u`: forced points `t ≠ u`, not merged leaves, with `t → u`. -/
def pins (S : Finset V) (u : V) : Finset V :=
  (s088Forced RF S \ d.ML).filter fun t => t ≠ u ∧ RF t u

variable (RF) in
/-- The conditions of `def:sharply-bounded-with-leaves` for the choices `d`, for `p`. -/
structure Valid (p : ℝ) (S : Finset V) : Prop where
  core_sub : d.R0 ⊆ s088Forced RF S
  cycles : s088CycleCover RF d.R0 d.σ
  roles : d.Lf ∪ d.U ∪ d.Pd = S \ d.R0
  disj_LU : Disjoint d.Lf d.U
  disj_LP : Disjoint d.Lf d.Pd
  disj_UP : Disjoint d.U d.Pd
  leaf : ∀ u ∈ d.Lf, d.α u ∈ d.R0
  pend : ∀ u ∈ d.U, d.α u ∈ s088Forced RF S ∧ d.α u ∉ d.R0 ∧ d.α u ≠ u
  pend_inj : Set.InjOn d.α d.U
  pend_noReturn : s088NoReturn d.U d.α
  own_mem : ∀ u ∈ d.Lf ∪ d.U, d.own u = (u, d.α u) ∨ d.own u = (d.α u, u)
  own_abs : ∀ u ∈ d.Lf ∪ d.U, ¬ RF (d.own u).1 (d.own u).2
  given : ∀ e ∈ d.Gv, e.1 ∈ S ∧ e.2 ∈ S ∧ ¬ RF e.1 e.2 ∧ ¬ (e.1 ∈ d.R0 ∧ e.2 ∈ d.R0) ∧
    ∀ w ∈ d.Lf ∪ d.U, e ≠ d.own w
  rcv_end : ∀ e ∈ d.Gv, d.rcv e = e.1 ∨ d.rcv e = e.2
  rcv_ok : ∀ e ∈ d.Gv, d.rcv e ∈ d.Lf ∨
    (d.rcv e ∈ d.Pd ∧ s090other e (d.rcv e) ∈ s088Forced RF S)
  paid_two : ∀ u ∈ d.Pd, 2 ≤ d.dcnt u
  Mg_sub : d.Mg ⊆ d.R0
  merged : ∀ t ∈ d.Mg,
    2 ≤ (s090leaves d.Lf d.α t).card ∧
    (∀ l ∈ s090leaves d.Lf d.α t, l ∈ s088Forced RF S ∧ ∀ w ∈ d.U, d.α w ≠ l) ∧
    ((∀ l ∈ s090leaves d.Lf d.α t, d.own l = (l, t)) ∨
      (∀ l ∈ s090leaves d.Lf d.α t, d.own l = (t, l))) ∧
    (∀ e ∈ d.Gv, (e.1 ∈ s090leaves d.Lf d.α t ∨ e.2 ∈ s090leaves d.Lf d.α t) →
      d.rcv e ∈ d.Pd ∧
      (d.rcv e = e.2 → ∀ l ∈ s090leaves d.Lf d.α t, (l, e.2) ∈ d.Gv ∧ d.rcv (l, e.2) = e.2) ∧
      (d.rcv e = e.1 → ∀ l ∈ s090leaves d.Lf d.α t, (e.1, l) ∈ d.Gv ∧ d.rcv (e.1, l) = e.1)) ∧
    d.rep t ∈ s090leaves d.Lf d.α t ∧ 1 ≤ d.J t ∧ (1 - p) ^ d.J t ≤ 1 / 2
  cost : ∀ t ∈ d.R0,
    (t ∈ d.Mg ∧ d.δ t = s090lg (1 - p) (s090zeta (s090leaves d.Lf d.α t).card)) ∨
    (t ∉ d.Mg ∧
      ((s090leaves d.Lf d.α t = ∅ ∧ d.δ t = 0) ∨
       (d.Θ (1 - p) t < 1 ∧ d.δ t = s090lg (1 - p) (1 / (1 - d.Θ (1 - p) t))) ∨
       (∃ l, s090leaves d.Lf d.α t = {l} ∧ l ∈ s088Forced RF S ∧
          (∃ w ∈ d.U, d.α w = l ∧ w ∈ s088Forced RF S) ∧ d.δ t = s090lg (1 - p) 4) ∨
       (∃ l, s090leaves d.Lf d.α t = {l} ∧ l ∈ s088Forced RF S ∧
          1 ≤ d.dcnt l + d.mcnt l ∧ (1 - p) ^ (d.dcnt l + d.mcnt l) ≤ 1 / 2 ∧
          d.δ t = s090lg (1 - p) 4 - d.dcnt l)))
  req : ∑ t ∈ d.R0, d.δ t < ∑ u ∈ d.Pd, s090gain (1 - p) (d.dcnt u) (d.pins RF S u).card

end S090Data

/-- **Sharply bounded with leaves** for `p` (`def:sharply-bounded-with-leaves`). -/
def s090SharpLeaves (p : ℝ) (S : Finset V) : Prop :=
  ¬ s088Excluded RF S ∧ ∃ d : S090Data V, d.Valid RF p S

/-- **The criterion with leaves** (hypothesis of Theorem 90): every `S ⊊ V` is excluded,
crudely bounded, or sharply bounded with leaves for `p`. -/
def s090Criterion (p : ℝ) : Prop :=
  ∀ S : Finset V, S ≠ univ → s088Excluded RF S ∨ s088Crude RF S ∨ s090SharpLeaves RF p S

end defs

/-! ## (N4) and the partition -/

section master

variable {V : Type*} [Fintype V] [DecidableEq V] (RF : V → V → Prop) [DecidableRel RF]

/-- (N4): for `t, u ∈ S` with `t → u`, every point of `P_t` has an arrow into `P_u`. -/
def s090N4 {n : ℕ} (S : Finset V) (P : V → Finset (Fin n)) (E : Config n) : Prop :=
  ∀ t ∈ S, ∀ u ∈ S, RF t u → ∀ a ∈ P t, ∃ b ∈ P u, E a b = true

omit [DecidableRel RF] in
open Classical in
/-- **The partition gives one of the events**, as `s088_master`, with (N4) in addition. -/
theorem s090_master (B : ℕ → ℕ) (hB : Monotone B) {n : ℕ}
    (hn : Fintype.card V * B (Fintype.card V) < n)
    (E : Config n) (h : MapsOnto (rel E) RF) :
    (∃ X Y : Finset (Fin n), X.card = B 0 ∧ Y.card = B 0 ∧ ∀ u ∈ X, ∀ v ∈ Y, E u v = false) ∨
    ∃ j ∈ range (Fintype.card V + 1), ∃ S ∈ (univ : Finset (Finset V)).filter
      (fun S => S ≠ univ ∧ ¬ s088E1 RF S),
      ∃ P ∈ s088Configs n (B j) S, s088Ev RF S P (B (j + 1)) E ∧ s090N4 RF S P E := by
  obtain ⟨f, hsurj, hf⟩ := h
  set Pf : V → Finset (Fin n) := fun t => univ.filter fun z => f z = t with hPf
  have hmemP : ∀ t z, z ∈ Pf t ↔ f z = t := fun t z => by simp [hPf]
  obtain ⟨j, hj, hgap⟩ := s088_gap (fun t => (Pf t).card) B hB
  have hjM : j ≤ Fintype.card V := by have := Finset.mem_range.1 hj; omega
  set S : Finset V := univ.filter fun t => (Pf t).card ≤ B j with hS
  have hmemS : ∀ t, t ∈ S ↔ (Pf t).card ≤ B j := fun t => by simp [hS]
  have hlarge : ∀ a, a ∉ S → B (j + 1) < (Pf a).card := by
    intro a ha
    rw [hmemS] at ha
    push Not at ha
    by_contra hle
    exact hgap a ⟨ha, by omega⟩
  have hsum : ∑ t, (Pf t).card = n := by
    have := Finset.card_eq_sum_card_fiberwise (f := f) (s := univ) (t := univ)
      (fun _ _ => Finset.mem_univ _)
    simpa [hPf] using this.symm
  have hSne : S ≠ univ := by
    intro hSu
    have : ∑ t, (Pf t).card ≤ ∑ _t : V, B (Fintype.card V) :=
      Finset.sum_le_sum fun t _ => ((hmemS t).1 (hSu ▸ Finset.mem_univ t)).trans (hB hjM)
    simp at this
    rw [hsum] at this
    omega
  have hB0 : B 0 ≤ B (j + 1) := hB (Nat.zero_le _)
  by_cases hE1 : s088E1 RF S
  · left
    obtain ⟨a, b, ha, hb, hab⟩ := hE1
    obtain ⟨X, hX, hXc⟩ := Finset.exists_subset_card_eq (s := Pf a) (n := B 0)
      (by have := hlarge a ha; omega)
    obtain ⟨Y, hY, hYc⟩ := Finset.exists_subset_card_eq (s := Pf b) (n := B 0)
      (by have := hlarge b hb; omega)
    refine ⟨X, Y, hXc, hYc, fun u hu v hv => ?_⟩
    by_contra hne
    have : rel E u v := by simpa [rel] using hne
    have h2 := hf.forth u v this
    rw [(hmemP a u).1 (hX hu), (hmemP b v).1 (hY hv)] at h2
    exact hab h2
  · right
    set P : V → Finset (Fin n) := fun t => if t ∈ S then Pf t else ∅ with hP
    have hPS : ∀ t ∈ S, P t = Pf t := fun t ht => by simp [hP, ht]
    have hU : ∀ z, z ∈ S.biUnion P ↔ f z ∈ S := by
      intro z
      simp only [Finset.mem_biUnion]
      constructor
      · rintro ⟨t, ht, hz⟩
        rw [hPS t ht, hmemP] at hz
        rw [hz]; exact ht
      · intro hz
        exact ⟨f z, hz, by rw [hPS _ hz, hmemP]⟩
    refine ⟨j, hj, S, Finset.mem_filter.2 ⟨Finset.mem_univ _, hSne, hE1⟩, P, ?_,
      ⟨?_, ?_, ?_⟩, ?_⟩
    · refine Finset.mem_filter.2 ⟨?_, ?_⟩
      · simp only [Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and]
        intro t
        by_cases ht : t ∈ S
        · simp only [ht, ↓reduceIte, hPS t ht, Finset.mem_Icc]
          refine ⟨?_, (hmemS t).1 ht⟩
          obtain ⟨z, hz⟩ := hsurj t
          exact Finset.card_pos.2 ⟨z, (hmemP t z).2 hz⟩
        · simp [hP, ht]
      · intro s hs t ht hst
        rw [hPS s hs, hPS t ht, Finset.disjoint_left]
        intro z h1 h2
        exact hst (((hmemP s z).1 h1).symm.trans ((hmemP t z).1 h2))
    · intro c hc u hu hcu a ha b hb
      by_contra hne
      have : rel E a b := by simpa [rel] using hne
      have h2 := hf.forth a b this
      rw [hPS c hc, hmemP] at ha
      rw [hPS u hu, hmemP] at hb
      rw [ha, hb] at h2
      exact hcu h2
    · intro z hz
      rw [hU] at hz
      refine ⟨f z, hz, fun t ht => ⟨?_, fun hzt => ?_⟩, fun t ht ⟨v, hv, hvz⟩ => ?_⟩
      · rintro ⟨v, hv, hzv⟩
        have := hf.forth z v (by simpa [rel] using hzv)
        rwa [(hmemP t v).1 (hPS t ht ▸ hv)] at this
      · obtain ⟨v, hzv, hv⟩ := hf.back z t hzt
        exact ⟨v, by rw [hPS t ht, hmemP]; exact hv, by simpa [rel] using hzv⟩
      · have := hf.forth v z (by simpa [rel] using hvz)
        rwa [(hmemP t v).1 (hPS t ht ▸ hv)] at this
    · intro a ha t ht
      obtain ⟨Z, hZ, hZc⟩ := Finset.exists_subset_card_eq (s := Pf a) (n := B (j + 1) + 1)
        (hlarge a ha)
      refine ⟨fun hat => ?_, fun hta => ?_⟩
      · refine ⟨Z, hZc, fun z hz v hv => ?_⟩
        by_contra hne
        have := hf.forth z v (by simpa [rel] using hne)
        rw [(hmemP a z).1 (hZ hz), (hmemP t v).1 (hPS t ht ▸ hv)] at this
        exact hat this
      · refine ⟨Z, hZc, fun z hz v hv => ?_⟩
        by_contra hne
        have := hf.forth v z (by simpa [rel] using hne)
        rw [(hmemP a z).1 (hZ hz), (hmemP t v).1 (hPS t ht ▸ hv)] at this
        exact hta this
    · -- (N4)
      intro t ht u hu htu a ha
      rw [hPS t ht, hmemP] at ha
      obtain ⟨b, hab, hb⟩ := hf.back a u (by rw [ha]; exact htu)
      exact ⟨b, by rw [hPS u hu, hmemP]; exact hb, hab⟩

end master

/-! ## Merged clusters: the configuration `Φ P` and the event it satisfies -/

section merge

variable {V : Type*} [Fintype V] [DecidableEq V] {RF : V → V → Prop} [DecidableRel RF]

namespace S090Data

variable (d : S090Data V)

/-- The representative leaves. -/
def Reps : Finset V := d.Mg.image d.rep

/-- The merged leaves that are not representatives. -/
def NR : Finset V := d.ML \ d.Reps

/-- `Φ P`: the cluster of `rep t` is the union `Z*` of the clusters of the leaves of `t`; the
other merged leaves get `∅`; all other clusters are unchanged. -/
def Phi {n : ℕ} (P : V → Finset (Fin n)) : V → Finset (Fin n) := fun v =>
  if v ∈ d.Reps then (s090leaves d.Lf d.α (d.α v)).biUnion P else if v ∈ d.ML then ∅ else P v

variable (RF) in
/-- The pairs of (N1) used for `Φ P`: the cycles, the own pairs of the leaves that are not
merged and of the pendants, the own pairs of the representatives, and the given pairs with no
end a merged leaf other than a representative. -/
def Dp : Finset (V × V) :=
  d.R0.image (s088pp RF d.σ) ∪ ((d.Lf \ d.ML) ∪ d.U).image d.own ∪
    d.Mg.image (fun t => d.own (d.rep t)) ∪ d.Gv.filter (fun e => e.1 ∉ d.NR ∧ e.2 ∉ d.NR)

variable (RF) in
/-- The forced points whose forcing is used for `Φ P`: all but the merged leaves. -/
def Rp (S : Finset V) : Finset V := s088Forced RF S \ d.ML

variable (RF) in
/-- The pairs of (N4) used: `(t, u)` for a paid `u` and a pin `t` of `u`. -/
def Pinsp (S : Finset V) : Finset (V × V) :=
  d.Pd.biUnion fun u => (d.pins RF S u).image fun t => (t, u)

variable {d}

lemma reps_sub_ML (hv : ∀ t ∈ d.Mg, d.rep t ∈ s090leaves d.Lf d.α t) : d.Reps ⊆ d.ML := by
  intro v hv'
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hv'
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (hv t ht)
  exact Finset.mem_filter.2 ⟨h1, by rw [h2]; exact ht⟩

lemma phi_of_not_ML (hv : ∀ t ∈ d.Mg, d.rep t ∈ s090leaves d.Lf d.α t) {n : ℕ}
    (P : V → Finset (Fin n)) {v : V} (h : v ∉ d.ML) : d.Phi P v = P v := by
  have : v ∉ d.Reps := fun h' => h (reps_sub_ML hv h')
  simp [Phi, this, h]

end S090Data

end merge

section merge2

variable {V : Type*} [Fintype V] [DecidableEq V] {RF : V → V → Prop} [DecidableRel RF]

namespace S090Data.Valid

variable {d : S090Data V} {p : ℝ} {S : Finset V} (hd : d.Valid RF p S)
include hd

lemma lf_sub : d.Lf ⊆ S \ d.R0 := hd.roles ▸ Finset.subset_union_left.trans
  Finset.subset_union_left
lemma u_sub : d.U ⊆ S \ d.R0 := hd.roles ▸ Finset.subset_union_right.trans
  Finset.subset_union_left
lemma pd_sub : d.Pd ⊆ S \ d.R0 := hd.roles ▸ Finset.subset_union_right
lemma lf_S {u : V} (h : u ∈ d.Lf) : u ∈ S := (Finset.mem_sdiff.1 (hd.lf_sub h)).1
lemma u_S {u : V} (h : u ∈ d.U) : u ∈ S := (Finset.mem_sdiff.1 (hd.u_sub h)).1
lemma pd_S {u : V} (h : u ∈ d.Pd) : u ∈ S := (Finset.mem_sdiff.1 (hd.pd_sub h)).1
lemma lf_R0 {u : V} (h : u ∈ d.Lf) : u ∉ d.R0 := (Finset.mem_sdiff.1 (hd.lf_sub h)).2
lemma u_R0 {u : V} (h : u ∈ d.U) : u ∉ d.R0 := (Finset.mem_sdiff.1 (hd.u_sub h)).2
lemma pd_R0 {u : V} (h : u ∈ d.Pd) : u ∉ d.R0 := (Finset.mem_sdiff.1 (hd.pd_sub h)).2
lemma R0_S {u : V} (h : u ∈ d.R0) : u ∈ S :=
  (Finset.mem_filter.1 (hd.core_sub h)).1
lemma ML_lf {u : V} (h : u ∈ d.ML) : u ∈ d.Lf := (Finset.mem_filter.1 h).1
lemma rep_mem {t : V} (ht : t ∈ d.Mg) : d.rep t ∈ s090leaves d.Lf d.α t :=
  (hd.merged t ht).2.2.2.2.1
lemma rep_alpha {t : V} (ht : t ∈ d.Mg) : d.α (d.rep t) = t :=
  (Finset.mem_filter.1 (hd.rep_mem ht)).2
lemma reps_rep {v : V} (hv : v ∈ d.Reps) : ∃ t ∈ d.Mg, v = d.rep t ∧ d.α v = t := by
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hv
  exact ⟨t, ht, rfl, hd.rep_alpha ht⟩
lemma leaves_ML {t l : V} (ht : t ∈ d.Mg) (hl : l ∈ s090leaves d.Lf d.α t) : l ∈ d.ML := by
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hl
  exact Finset.mem_filter.2 ⟨h1, by rw [h2]; exact ht⟩
lemma ML_leaves {l : V} (hl : l ∈ d.ML) : d.α l ∈ d.Mg ∧ l ∈ s090leaves d.Lf d.α (d.α l) := by
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hl
  exact ⟨h2, Finset.mem_filter.2 ⟨h1, rfl⟩⟩
lemma phi_eq {n : ℕ} (P : V → Finset (Fin n)) {v : V} (h : v ∉ d.ML) : d.Phi P v = P v :=
  S090Data.phi_of_not_ML (fun t ht => hd.rep_mem ht) P h
lemma phi_rep {n : ℕ} (P : V → Finset (Fin n)) {t : V} (ht : t ∈ d.Mg) :
    d.Phi P (d.rep t) = (s090leaves d.Lf d.α t).biUnion P := by
  have : d.rep t ∈ d.Reps := Finset.mem_image_of_mem _ ht
  simp [S090Data.Phi, this, hd.rep_alpha ht]

/-- `Φ P` covers the same points. -/
lemma phi_biUnion {n : ℕ} (P : V → Finset (Fin n)) : S.biUnion (d.Phi P) = S.biUnion P := by
  ext z
  simp only [Finset.mem_biUnion]
  constructor
  · rintro ⟨v, hv, hz⟩
    by_cases hR : v ∈ d.Reps
    · obtain ⟨t, ht, rfl, -⟩ := hd.reps_rep hR
      rw [hd.phi_rep P ht, Finset.mem_biUnion] at hz
      obtain ⟨l, hl, hz⟩ := hz
      exact ⟨l, hd.lf_S (Finset.mem_filter.1 hl).1, hz⟩
    · by_cases hM : v ∈ d.ML
      · simp [S090Data.Phi, hR, hM] at hz
      · exact ⟨v, hv, by rwa [hd.phi_eq P hM] at hz⟩
  · rintro ⟨v, hv, hz⟩
    by_cases hM : v ∈ d.ML
    · obtain ⟨hMg, hl⟩ := hd.ML_leaves hM
      refine ⟨d.rep (d.α v), hd.lf_S (Finset.mem_filter.1 (hd.rep_mem hMg)).1, ?_⟩
      rw [hd.phi_rep P hMg, Finset.mem_biUnion]
      exact ⟨v, hl, hz⟩
    · exact ⟨v, hv, by rwa [hd.phi_eq P hM]⟩

/-- `Φ P` is a configuration: its clusters are disjoint on `S`. -/
lemma phi_disj {n : ℕ} {P : V → Finset (Fin n)} (hP : s088Disj S P) :
    s088Disj S (d.Phi P) := by
  -- every point of `Φ P v` lies in some `P w` with `w ∈ S`, `w` in the class of `v`
  have hcls : ∀ v ∈ S, ∀ z ∈ d.Phi P v, ∃ w ∈ S, z ∈ P w ∧
      (if v ∈ d.ML then w ∈ d.ML ∧ d.α w = d.α v else w = v) := by
    intro v hv z hz
    by_cases hR : v ∈ d.Reps
    · obtain ⟨t, ht, rfl, hαv⟩ := hd.reps_rep hR
      rw [hd.phi_rep P ht, Finset.mem_biUnion] at hz
      obtain ⟨l, hl, hz⟩ := hz
      have hM : d.rep t ∈ d.ML := hd.leaves_ML ht (hd.rep_mem ht)
      refine ⟨l, hd.lf_S (Finset.mem_filter.1 hl).1, hz, ?_⟩
      simp only [hM, ↓reduceIte]; rw [hαv]
      exact ⟨hd.leaves_ML ht hl, (Finset.mem_filter.1 hl).2⟩
    · by_cases hM : v ∈ d.ML
      · simp [S090Data.Phi, hR, hM] at hz
      · rw [hd.phi_eq P hM] at hz
        exact ⟨v, hv, hz, by simp [hM]⟩
  intro v hv w hw hvw
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  obtain ⟨a, ha, hza, hca⟩ := hcls v hv z hz1
  obtain ⟨b, hb, hzb, hcb⟩ := hcls w hw z hz2
  have hab : a = b := by
    by_contra hne
    exact Finset.disjoint_left.1 (hP a ha b hb hne) hza hzb
  subst hab
  by_cases hvM : v ∈ d.ML <;> by_cases hwM : w ∈ d.ML <;>
    simp only [hvM, hwM, ↓reduceIte] at hca hcb
  · -- both merged: then both are representatives of the same core point
    have hvR : v ∈ d.Reps := by
      by_contra h
      simp [S090Data.Phi, h, hvM] at hz1
    have hwR : w ∈ d.Reps := by
      by_contra h
      simp [S090Data.Phi, h, hwM] at hz2
    obtain ⟨t, -, rfl, hαv⟩ := hd.reps_rep hvR
    obtain ⟨t', -, rfl, hαw⟩ := hd.reps_rep hwR
    apply hvw
    rw [← hαv, ← hca.2, hcb.2, hαw]
  · exact hwM (hcb ▸ hca.1)
  · exact hvM (hca ▸ hcb.1)
  · exact hvw (hca.symm.trans hcb)

/-- The size of the cluster of a representative. -/
lemma phi_card_rep {n : ℕ} {P : V → Finset (Fin n)} (hP : s088Disj S P) {t : V}
    (ht : t ∈ d.Mg) :
    (d.Phi P (d.rep t)).card = ∑ l ∈ s090leaves d.Lf d.α t, (P l).card := by
  rw [hd.phi_rep P ht, Finset.card_biUnion]
  intro l hl l' hl' hne
  exact hP l (hd.lf_S (Finset.mem_filter.1 hl).1) l' (hd.lf_S (Finset.mem_filter.1 hl').1) hne

end S090Data.Valid

end merge2

section merge3

variable {V : Type*} [Fintype V] [DecidableEq V] {RF : V → V → Prop} [DecidableRel RF]

namespace S090Data.Valid

variable {d : S090Data V} {p : ℝ} {S : Finset V} (hd : d.Valid RF p S)
include hd

lemma lf_not_pd {u : V} (h : u ∈ d.Lf) : u ∉ d.Pd := fun h' =>
  Finset.disjoint_left.1 hd.disj_LP h h'
lemma lf_not_u {u : V} (h : u ∈ d.Lf) : u ∉ d.U := fun h' =>
  Finset.disjoint_left.1 hd.disj_LU h h'
lemma forced_S {u : V} (h : u ∈ s088Forced RF S) : u ∈ S := (Finset.mem_filter.1 h).1

/-- The pairs of `Dp`: ordinary absent pairs with no end a merged leaf, or the pairs of a
representative standing for all the leaves of its core point. -/
lemma dp_cases {e : V × V} (he : e ∈ d.Dp RF) :
    (e.1 ∉ d.ML ∧ e.2 ∉ d.ML ∧ e.1 ∈ S ∧ e.2 ∈ S ∧ ¬ RF e.1 e.2) ∨
    (∃ t ∈ d.Mg, e.1 = d.rep t ∧ e.2 ∉ d.ML ∧ e.2 ∈ S ∧
      ∀ l ∈ s090leaves d.Lf d.α t, ¬ RF l e.2) ∨
    (∃ t ∈ d.Mg, e.2 = d.rep t ∧ e.1 ∉ d.ML ∧ e.1 ∈ S ∧
      ∀ l ∈ s090leaves d.Lf d.α t, ¬ RF e.1 l) := by
  have hR0ML : ∀ x ∈ d.R0, x ∉ d.ML := fun x hx h => hd.lf_R0 (hd.ML_lf h) hx
  simp only [S090Data.Dp, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at he
  rcases he with ((⟨x, hx, rfl⟩ | ⟨w, hw, rfl⟩) | ⟨t, ht, rfl⟩) | ⟨hG, h1, h2⟩
  · left
    have hσ := (hd.cycles x hx).1
    have hab := s088_cp_absent RF hd.cycles hx
    rcases s088pp_mem RF d.σ x with h | h <;> rw [h] at hab ⊢
    · exact ⟨hR0ML x hx, hR0ML _ hσ, hd.R0_S hx, hd.R0_S hσ, hab⟩
    · exact ⟨hR0ML _ hσ, hR0ML x hx, hd.R0_S hσ, hd.R0_S hx, hab⟩
  · left
    have hwLU : w ∈ d.Lf ∪ d.U := by
      rcases hw with hw | hw
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.1 hw).1
      · exact Finset.mem_union_right _ hw
    have hwML : w ∉ d.ML := by
      rcases hw with hw | hw
      · exact (Finset.mem_sdiff.1 hw).2
      · exact fun h => hd.lf_not_u (hd.ML_lf h) hw
    have hwS : w ∈ S := by
      rcases Finset.mem_union.1 hwLU with h | h
      · exact hd.lf_S h
      · exact hd.u_S h
    have hαML : d.α w ∉ d.ML := by
      rcases hw with hw | hw
      · exact hR0ML _ (hd.leaf w (Finset.mem_sdiff.1 hw).1)
      · intro h
        obtain ⟨hMg, hl⟩ := hd.ML_leaves h
        exact ((hd.merged _ hMg).2.1 _ hl).2 w hw rfl
    have hαS : d.α w ∈ S := by
      rcases hw with hw | hw
      · exact hd.R0_S (hd.leaf w (Finset.mem_sdiff.1 hw).1)
      · exact hd.forced_S (hd.pend w hw).1
    have hab := hd.own_abs w hwLU
    rcases hd.own_mem w hwLU with h | h <;> rw [h] at hab ⊢
    · exact ⟨hwML, hαML, hwS, hαS, hab⟩
    · exact ⟨hαML, hwML, hαS, hwS, hab⟩
  · have hm := hd.merged t ht
    have htS : t ∈ S := hd.R0_S (hd.Mg_sub ht)
    have htML : t ∉ d.ML := hR0ML t (hd.Mg_sub ht)
    rcases hm.2.2.1 with hdir | hdir
    · right; left
      refine ⟨t, ht, ?_⟩
      rw [hdir _ (hd.rep_mem ht)]
      refine ⟨rfl, htML, htS, fun l hl => ?_⟩
      have := hd.own_abs l (Finset.mem_union_left _ (Finset.mem_filter.1 hl).1)
      rwa [hdir l hl] at this
    · right; right
      refine ⟨t, ht, ?_⟩
      rw [hdir _ (hd.rep_mem ht)]
      refine ⟨rfl, htML, htS, fun l hl => ?_⟩
      have := hd.own_abs l (Finset.mem_union_left _ (Finset.mem_filter.1 hl).1)
      rwa [hdir l hl] at this
  · obtain ⟨hS1, hS2, hab, -, -⟩ := hd.given e hG
    by_cases hM1 : e.1 ∈ d.ML
    · right; left
      have hR : e.1 ∈ d.Reps := by
        by_contra h; exact h1 (Finset.mem_sdiff.2 ⟨hM1, h⟩)
      obtain ⟨t, ht, he1, -⟩ := hd.reps_rep hR
      have hl : e.1 ∈ s090leaves d.Lf d.α t := he1 ▸ hd.rep_mem ht
      obtain ⟨hpd, h2', h1'⟩ := (hd.merged t ht).2.2.2.1 e hG (Or.inl hl)
      have hr2 : d.rcv e = e.2 := by
        rcases hd.rcv_end e hG with h | h
        · exact absurd (h ▸ hpd) (hd.lf_not_pd (Finset.mem_filter.1 hl).1)
        · exact h
      refine ⟨t, ht, he1, fun h => hd.lf_not_pd (hd.ML_lf h) (hr2 ▸ hpd), hS2,
        fun l hl' => (hd.given _ (h2' hr2 l hl').1).2.2.1⟩
    · by_cases hM2 : e.2 ∈ d.ML
      · right; right
        have hR : e.2 ∈ d.Reps := by
          by_contra h; exact h2 (Finset.mem_sdiff.2 ⟨hM2, h⟩)
        obtain ⟨t, ht, he2, -⟩ := hd.reps_rep hR
        have hl : e.2 ∈ s090leaves d.Lf d.α t := he2 ▸ hd.rep_mem ht
        obtain ⟨hpd, h2', h1'⟩ := (hd.merged t ht).2.2.2.1 e hG (Or.inr hl)
        have hr1 : d.rcv e = e.1 := by
          rcases hd.rcv_end e hG with h | h
          · exact h
          · exact absurd (h ▸ hpd) (hd.lf_not_pd (Finset.mem_filter.1 hl).1)
        refine ⟨t, ht, he2, hM1, hS1, fun l hl' => (hd.given _ (h1' hr1 l hl').1).2.2.1⟩
      · left; exact ⟨hM1, hM2, hS1, hS2, hab⟩

/-- The pairs of `Dp` are absent arrows between small points. -/
lemma dp_abs {e : V × V} (he : e ∈ d.Dp RF) : e.1 ∈ S ∧ e.2 ∈ S ∧ ¬ RF e.1 e.2 := by
  rcases hd.dp_cases he with h | ⟨t, ht, h1, -, h2, h3⟩ | ⟨t, ht, h1, -, h2, h3⟩
  · exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  · rw [h1]
    exact ⟨hd.lf_S (Finset.mem_filter.1 (hd.rep_mem ht)).1, h2, h3 _ (hd.rep_mem ht)⟩
  · rw [h1]
    exact ⟨h2, hd.lf_S (Finset.mem_filter.1 (hd.rep_mem ht)).1, h3 _ (hd.rep_mem ht)⟩

/-- The pairs of `Pinsp` are arrows `t → u` between small points, neither a merged leaf. -/
lemma pins_mem {e : V × V} (he : e ∈ d.Pinsp RF S) :
    e.1 ∈ s088Forced RF S ∧ e.1 ∉ d.ML ∧ e.2 ∈ d.Pd ∧ RF e.1 e.2 := by
  simp only [S090Data.Pinsp, Finset.mem_biUnion, Finset.mem_image] at he
  obtain ⟨u, hu, t, ht, rfl⟩ := he
  simp only [S090Data.pins, Finset.mem_filter, Finset.mem_sdiff] at ht
  exact ⟨ht.1.1, ht.1.2, hu, ht.2.2⟩

lemma dp_sub : d.Dp RF ⊆ S ×ˢ S := fun e he =>
  Finset.mem_product.2 ⟨(hd.dp_abs he).1, (hd.dp_abs he).2.1⟩

lemma pins_sub : d.Pinsp RF S ⊆ S ×ˢ S := fun e he =>
  Finset.mem_product.2 ⟨hd.forced_S (hd.pins_mem he).1, hd.pd_S (hd.pins_mem he).2.2.1⟩

lemma dp_pins_disj : Disjoint (d.Dp RF) (d.Pinsp RF S) :=
  Finset.disjoint_left.2 fun _ h1 h2 => (hd.dp_abs h1).2.2 (hd.pins_mem h2).2.2.2

lemma rp_sub : d.Rp RF S ⊆ S := fun _ h => hd.forced_S (Finset.mem_sdiff.1 h).1

/-- **The event for `Φ P`.** If the clusters `P` satisfy (N1)–(N4), then `Φ P` satisfies
(N1) for the pairs `Dp`, the forcing at the points `Rp`, and (N4) for the pins `Pinsp`. -/
lemma phi_event (hS : ¬ s088Excluded RF S) {n B' : ℕ} {P : V → Finset (Fin n)}
    {E : Config n} (hEv : s088Ev RF S P B' E) (hN4 : s090N4 RF S P E) :
    (∀ cu ∈ d.Dp RF, ∀ a ∈ d.Phi P cu.1, ∀ b ∈ d.Phi P cu.2, E a b = false) ∧
    (∀ z, z ∉ S.biUnion (d.Phi P) → ∀ t ∈ d.Rp RF S, ∃ v ∈ d.Phi P t, E z v = true) ∧
    (∀ tu ∈ d.Pinsp RF S, ∀ a ∈ d.Phi P tu.1, ∃ b ∈ d.Phi P tu.2, E a b = true) := by
  refine ⟨fun cu hcu a ha b hb => ?_, fun z hz t ht => ?_, fun tu htu a ha => ?_⟩
  · rcases hd.dp_cases hcu with ⟨h1, h2, h3, h4, h5⟩ | ⟨t, ht, h1, h2, h3, h4⟩ |
      ⟨t, ht, h1, h2, h3, h4⟩
    · rw [hd.phi_eq P h1] at ha
      rw [hd.phi_eq P h2] at hb
      exact hEv.1 _ h3 _ h4 h5 a ha b hb
    · rw [h1, hd.phi_rep P ht, Finset.mem_biUnion] at ha
      obtain ⟨l, hl, ha⟩ := ha
      rw [hd.phi_eq P h2] at hb
      exact hEv.1 l (hd.lf_S (Finset.mem_filter.1 hl).1) _ h3 (h4 l hl) a ha b hb
    · rw [h1, hd.phi_rep P ht, Finset.mem_biUnion] at hb
      obtain ⟨l, hl, hb⟩ := hb
      rw [hd.phi_eq P h2] at ha
      exact hEv.1 _ h3 l (hd.lf_S (Finset.mem_filter.1 hl).1) (h4 l hl) a ha b hb
  · rw [hd.phi_biUnion P] at hz
    obtain ⟨htF, htML⟩ := Finset.mem_sdiff.1 ht
    obtain ⟨htS, htf⟩ := Finset.mem_filter.1 htF
    obtain ⟨a, ha, hpat, -⟩ := hEv.2.1 z hz
    have hat : RF a t := by
      by_contra hat
      exact hS (Or.inr (Or.inr ⟨t, htS, htf, a, ha, Or.inl hat⟩))
    rw [hd.phi_eq P htML]
    exact (hpat t htS).2 hat
  · obtain ⟨h1, h2, h3, h4⟩ := hd.pins_mem htu
    have h2' : tu.2 ∉ d.ML := fun h => hd.lf_not_pd (hd.ML_lf h) h3
    rw [hd.phi_eq P h2] at ha
    rw [hd.phi_eq P h2']
    exact hN4 _ (hd.forced_S h1) _ (hd.pd_S h3) h4 a ha

end S090Data.Valid

end merge3

section union

variable {V : Type*} [Fintype V] [DecidableEq V] {RF : V → V → Prop} [DecidableRel RF]

namespace S090Data

variable (d : S090Data V)

variable (RF) in
/-- The box of the sizes of `Φ P` for a good configuration `P`. -/
def box (S : Finset V) (K1 b : ℕ) (v : V) : Finset ℕ :=
  if v ∈ d.Reps then Icc ((s090leaves d.Lf d.α (d.α v)).card * K1)
    ((s090leaves d.Lf d.α (d.α v)).card * b)
  else if v ∈ d.ML then {0} else s088gBx S (s088Forced RF S) K1 b v

variable (RF) in
/-- The bound of `s090_good_core` as a function of the sizes. -/
noncomputable def W (S : Finset V) (p : ℝ) (n : ℕ) (k : V → ℕ) : ℝ :=
  (1 - p) ^ (∑ cu ∈ d.Dp RF, k cu.1 * k cu.2) *
    (∏ t ∈ d.Rp RF S, Real.exp (-(n * (1 - p) ^ k t))) *
    ∏ tu ∈ d.Pinsp RF S, (1 - (1 - p) ^ k tu.2) ^ k tu.1

end S090Data

namespace S090Data.Valid

variable {d : S090Data V} {p : ℝ} {S : Finset V} (hd : d.Valid RF p S)
include hd

open Classical in
/-- **The union bound for the good configurations**, with the merged clusters counted through
their unions. -/
theorem good_union (hp0 : 0 < p) (hp1 : p < 1) (hS : ¬ s088Excluded RF S)
    {n b B' K1 : ℕ} {τ : ℝ} (hτ : (n : ℝ) * (1 - p) ^ K1 ≤ τ) (hn : 1 ≤ n)
    (hfac : (Fintype.card V : ℝ) * (Fintype.card V * b) * (τ / n) ≤ Real.log 2) :
    prob p (fun E : Config n => ∃ P ∈ (s088Configs n b S).filter
        (fun P => ∀ t ∈ s088Forced RF S, K1 ≤ (P t).card),
        s088Ev RF S P B' E ∧ s090N4 RF S P E) ≤
      ∑ k ∈ Fintype.piFinset (d.box RF S K1 b),
        (∏ t, (n.choose (k t) : ℝ)) * (2 * d.W RF S p n k) := by
  set good := (s088Configs n b S).filter (fun P => ∀ t ∈ s088Forced RF S, K1 ≤ (P t).card)
  have hW0 : ∀ k, 0 ≤ 2 * d.W RF S p n k := by
    intro k
    have : ∀ m : ℕ, 0 ≤ 1 - (1 - p) ^ m := fun m => by
      have := pow_le_one₀ (n := m) (by linarith : (0 : ℝ) ≤ 1 - p) (by linarith); linarith
    unfold S090Data.W
    have h1 : (0 : ℝ) ≤ 1 - p := by linarith
    have h2 : 0 ≤ ∏ tu ∈ d.Pinsp RF S, (1 - (1 - p) ^ k tu.2) ^ k tu.1 :=
      Finset.prod_nonneg fun tu _ => pow_nonneg (this _) _
    positivity
  -- each `Φ P` of a good `P`
  have hone : ∀ P ∈ good, prob p (fun E : Config n =>
      (∀ cu ∈ d.Dp RF, ∀ a ∈ d.Phi P cu.1, ∀ b ∈ d.Phi P cu.2, E a b = false) ∧
      (∀ z, z ∉ S.biUnion (d.Phi P) → ∀ t ∈ d.Rp RF S, ∃ v ∈ d.Phi P t, E z v = true) ∧
      (∀ tu ∈ d.Pinsp RF S, ∀ a ∈ d.Phi P tu.1, ∃ b ∈ d.Phi P tu.2, E a b = true)) ≤
        2 * d.W RF S p n (fun t => (d.Phi P t).card) := by
    intro P hP
    obtain ⟨hPc, hPg⟩ := Finset.mem_filter.1 hP
    have hdisj : s088Disj S P := (Finset.mem_filter.1 hPc).2
    have hU : (S.biUnion (d.Phi P)).card ≤ Fintype.card V * b := by
      rw [hd.phi_biUnion P]; exact s088_card_U hPc
    have hRc : ((d.Rp RF S).card : ℝ) ≤ Fintype.card V := by
      exact_mod_cast Finset.card_le_univ _
    have hfac' : ((d.Rp RF S).card : ℝ) * ((Fintype.card V * b : ℕ) : ℝ) * (τ / n) ≤
        Real.log 2 := by
      have hτ0 : 0 ≤ τ / n := div_nonneg (le_trans (by positivity) hτ) (by positivity)
      push_cast
      refine le_trans ?_ hfac
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hRc (by positivity)) hτ0
    exact s090_good_core hp0 hp1 hτ hn S (d.Rp RF S) (d.Dp RF) (d.Pinsp RF S) (d.Phi P)
      (hd.phi_disj hdisj) hd.rp_sub hd.dp_sub hd.pins_sub hd.dp_pins_disj hU hfac'
      (fun t ht => by
        rw [hd.phi_eq P (Finset.mem_sdiff.1 ht).2]; exact hPg t (Finset.mem_sdiff.1 ht).1)
  -- the image lies in the box
  have hbox : ∀ P ∈ good, d.Phi P ∈ Fintype.piFinset fun v =>
      (univ : Finset (Finset (Fin n))).filter fun X => X.card ∈ d.box RF S K1 b v := by
    intro P hP
    obtain ⟨hPc, hPg⟩ := Finset.mem_filter.1 hP
    have hdisj : s088Disj S P := (Finset.mem_filter.1 hPc).2
    have hPbox := Fintype.mem_piFinset.1 (Finset.mem_filter.1 hPc).1
    rw [Fintype.mem_piFinset]
    intro v
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    unfold S090Data.box
    by_cases hR : v ∈ d.Reps
    · obtain ⟨t, ht, rfl, hαv⟩ := hd.reps_rep hR
      simp only [hR, ↓reduceIte]
      rw [hαv, hd.phi_card_rep hdisj ht, Finset.mem_Icc]
      have hlb : ∀ l ∈ s090leaves d.Lf d.α t, K1 ≤ (P l).card ∧ (P l).card ≤ b := by
        intro l hl
        have hlS := hd.lf_S (Finset.mem_filter.1 hl).1
        have := hPbox l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hlS, ↓reduceIte,
          Finset.mem_Icc] at this
        exact ⟨hPg l ((hd.merged t ht).2.1 l hl).1, this.2⟩
      constructor
      · calc (s090leaves d.Lf d.α t).card * K1 = ∑ _l ∈ s090leaves d.Lf d.α t, K1 := by
              simp
          _ ≤ _ := Finset.sum_le_sum fun l hl => (hlb l hl).1
      · calc ∑ l ∈ s090leaves d.Lf d.α t, (P l).card ≤ ∑ _l ∈ s090leaves d.Lf d.α t, b :=
              Finset.sum_le_sum fun l hl => (hlb l hl).2
          _ = _ := by simp
    · simp only [hR, ↓reduceIte]
      by_cases hM : v ∈ d.ML
      · simp [S090Data.Phi, hR, hM]
      · simp only [hM, ↓reduceIte]
        rw [hd.phi_eq P hM]
        have := hPbox v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
        simp only [s088gBx]
        by_cases hvS : v ∈ S
        · simp only [hvS, ↓reduceIte, Finset.mem_Icc] at this ⊢
          split_ifs with hF
          · exact Finset.mem_Icc.2 ⟨hPg v hF, this.2⟩
          · exact Finset.mem_Icc.2 this
        · simpa [hvS] using this
  calc prob p (fun E : Config n => ∃ P ∈ good, s088Ev RF S P B' E ∧ s090N4 RF S P E)
      ≤ prob p (fun E : Config n => ∃ Q ∈ good.image d.Phi,
          (∀ cu ∈ d.Dp RF, ∀ a ∈ Q cu.1, ∀ b ∈ Q cu.2, E a b = false) ∧
          (∀ z, z ∉ S.biUnion Q → ∀ t ∈ d.Rp RF S, ∃ v ∈ Q t, E z v = true) ∧
          (∀ tu ∈ d.Pinsp RF S, ∀ a ∈ Q tu.1, ∃ b ∈ Q tu.2, E a b = true)) := by
        refine prob_mono hp0.le hp1.le fun E ⟨P, hP, hEv, hN4⟩ => ⟨d.Phi P,
          Finset.mem_image_of_mem _ hP, hd.phi_event hS hEv hN4⟩
    _ ≤ ∑ Q ∈ good.image d.Phi, prob p (fun E : Config n =>
          (∀ cu ∈ d.Dp RF, ∀ a ∈ Q cu.1, ∀ b ∈ Q cu.2, E a b = false) ∧
          (∀ z, z ∉ S.biUnion Q → ∀ t ∈ d.Rp RF S, ∃ v ∈ Q t, E z v = true) ∧
          (∀ tu ∈ d.Pinsp RF S, ∀ a ∈ Q tu.1, ∃ b ∈ Q tu.2, E a b = true)) :=
        prob_exists_le hp0.le hp1.le _ _
    _ ≤ ∑ Q ∈ good.image d.Phi, 2 * d.W RF S p n (fun t => (Q t).card) := by
        refine Finset.sum_le_sum fun Q hQ => ?_
        obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hQ
        exact hone P hP
    _ ≤ ∑ Q ∈ Fintype.piFinset (fun v => (univ : Finset (Finset (Fin n))).filter
          fun X => X.card ∈ d.box RF S K1 b v), 2 * d.W RF S p n (fun t => (Q t).card) :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun Q hQ => by
          obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hQ
          exact hbox P hP) (fun _ _ _ => hW0 _)
    _ = _ := s088_sum_by_sizes (d.box RF S K1 b) (fun k => 2 * d.W RF S p n k)

end S090Data.Valid

end union

-- #MERGE#

end Modal.Random
