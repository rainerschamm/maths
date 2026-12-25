import Maths.Random.S143Eng
import Maths.Random.S187CProb
import Maths.Random.S187CLam
import Maths.Random.S041Seeds

/-!
# S143, part 2: the configurations with the thin anchor `P_y`

The frame `ℱ` of Theorem 143 without its host `K` is the frame on `Option (Fin (k + 1))` (`RP`):
the old points (frame 215 with its scheme `sc` of Theorem 184, `RF`) and `y = Fin.last k`, with
exactly one absent arrow between `y` and the old points, at the point `X` (`S143Ext`: every
other old point sees `y` and is seen by `y`, and at least one of `X → y`, `y → X` is present).
The configurations are those of Theorem 187 with a source (`s187cS`: the clusters of the
scheme and `P_y` of `j` points), the event is `G⁺_ω` of `s187cGood` (no arrow where `RP` has
none, the requirements of the scheme, and every point of a cluster of a point that sees `y`
sends an arrow into `P_y`) together with a **cap** (`s143Cap`): for each old point `c` without a
D-child, at most `capN` outside points receive no arrow from `P_c`.

* `s143_det`: a good configuration is determined by its seed set **and** `P_y` (for any
  position of the absent arrow; the book needs the orderings and the set `D` to determine
  `P_y` too, we count the choices of `P_y` instead);
* `s143_mult`: if `P_y` lies in a set `Q(S, x)` of at most `Q_b` points determined by the seed
  set `S`, at most `Q_b^j` good configurations share a seed set;
* `s143_valid`: the data satisfy `S143Val` with that multiplicity;
* `s143_A_eq`, `s143_card_A`: the forbidden arrows are those of the scheme, `P_y × P_X` or
  `P_X × P_y`, and `P_y × P_y` if `y` has no loop;
* `s143_card_AA`: two configurations have at most `4 j |U ∩ U'|` common forbidden arrows besides
  those of the scheme;
* `s143_pr_good_ge`: the cap is independent of `G⁺_ω` and fails with probability at most
  `∑_c n 2^{-k_c}/(capN + 1)` (Markov).
-/

namespace Modal.Random

open Finset Modal.S045

variable {n k : ℕ}

/-- `ℱ` without the host, compared with frame 215 (`RF`): exactly one absent arrow between `y`
and the old points, at `X`. -/
structure S143Ext (RF : Option (Fin k) → Option (Fin k) → Prop)
    (RP : Option (Fin (k + 1)) → Option (Fin (k + 1)) → Prop) (X : Fin k) : Prop where
  cc : ∀ a b : Fin k, RP (some a.castSucc) (some b.castSucc) ↔ RF (some a) (some b)
  cl : ∀ a : Fin k, a ≠ X → RP (some a.castSucc) (some (Fin.last k))
  lc : ∀ b : Fin k, b ≠ X → RP (some (Fin.last k)) (some b.castSucc)
  one : RP (some X.castSucc) (some (Fin.last k)) ∨ RP (some (Fin.last k)) (some X.castSucc)

/-- The outside points that receive no arrow from `P_c`. -/
noncomputable def s143Dout (ω : Fin (k + 1) → Finset (Fin n)) (c : Fin k)
    (x : Fin n × Fin n → Bool) : Finset (Fin n) := by
  classical
  exact (univ \ s062U ω).filter fun v => ∀ w ∈ ω c.castSucc, x (w, v) = false

/-- **The cap**: for every old point without a D-child, at most `capN` outside points receive
no arrow from its cluster. -/
def s143Cap (sc : S184Scheme k) (capN : ℕ) (ω : Fin (k + 1) → Finset (Fin n))
    (x : Fin n × Fin n → Bool) : Prop :=
  ∀ c : Fin k, ¬ sc.HasD c → (s143Dout ω c x).card ≤ capN

/-- **The event**: `G⁺_ω` and the cap. -/
def s143Good (RP : Option (Fin (k + 1)) → Option (Fin (k + 1)) → Prop) [DecidableRel RP]
    (sc : S184Scheme k) (capN : ℕ) (ω : Fin (k + 1) → Finset (Fin n))
    (x : Fin n × Fin n → Bool) : Prop :=
  s187cGood RP sc ω x ∧ s143Cap sc capN ω x

/-- **The data** with sizes `s`. -/
noncomputable def s143D (RP : Option (Fin (k + 1)) → Option (Fin (k + 1)) → Prop)
    [DecidableRel RP] (sc : S184Scheme k) (capN : ℕ) (n : ℕ) (s : Fin (k + 1) → ℕ) :
    S062Data n (k + 1) (s184R sc) where
  s := s
  a0 := sc.s.castSucc
  rq := s187cRq sc
  A := s184A RP
  Good := s143Good RP sc capN

section facts

variable {RF : Option (Fin k) → Option (Fin k) → Prop} [DecidableRel RF]
variable {RP : Option (Fin (k + 1)) → Option (Fin (k + 1)) → Prop} [DecidableRel RP]
variable {sc : S184Scheme k} {X : Fin k}

omit [DecidableRel RF] in
/-- **Determination**: a good configuration is determined by its seed set and `P_y`. -/
theorem s143_det (hsc : S184IsScheme RF sc)
    (hcc : ∀ a b : Fin k, RP (some a.castSucc) (some b.castSucc) ↔ RF (some a) (some b))
    {s : Fin (k + 1) → ℕ} {ω ω' : Fin (k + 1) → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n s) (hω' : ω' ∈ s062Cfg n s) {x : Fin n × Fin n → Bool}
    (hG : s187cGood RP sc ω x) (hG' : s187cGood RP sc ω' x)
    (hs : ω sc.s.castSucc = ω' sc.s.castSucc) (hl : ω (Fin.last k) = ω' (Fin.last k)) :
    ω = ω' := by
  classical
  have hold : ∀ t : Fin k, ω t.castSucc = ω' t.castSucc := by
    intro t
    induction h : sc.dep t using Nat.strong_induction_on generalizing t with
    | _ d ih =>
    by_cases ht : t = sc.s
    · rw [ht]; exact hs
    have IH : ∀ c, (c = sc.s ∨ sc.dep c < sc.dep t) → ω c.castSucc = ω' c.castSucc := by
      rintro c (rfl | hc)
      · exact hs
      · exact ih _ (h ▸ hc) c rfl
    set Y' := sc.par t with hYdef
    have hY : ω Y'.castSucc = ω' Y'.castSucc := IH Y' (Or.inr (hsc.dep_lt ht))
    cases hz : sc.zk t
    · -- `t` is the D-child of `Y'`
      have hD : sc.HasD Y' := ⟨t, ht, rfl, hz⟩
      have hoth : ∀ c, c ≠ t.castSucc → ¬ RP (some Y'.castSucc) (some c) → ω c = ω' c := by
        intro c hct hc
        induction c using Fin.lastCases with
        | last => exact hl
        | cast c =>
          rw [hcc] at hc
          have hct' : c ≠ t := fun e => hct (by rw [e])
          rcases hsc.absent hc with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
          · exact IH c (Or.inl h2)
          · exact absurd (hsc.uniq h1 ht (h3.trans hYdef) (h2.trans hz.symm)) hct'
          · refine IH c (Or.inr ((hsc.dep_lt h1).trans_eq' ?_ |>.trans (hsc.dep_lt ht)))
            rw [h3]
      have hc : ¬ RP (some Y'.castSucc) (some t.castSucc) := by
        rw [hcc]; exact hsc.ownD ht hz
      rw [s187c_key_D hω hG hD _ hc, s187c_key_D hω' hG' hD _ hc, hY]
      congr 1; ext u
      refine and_congr_right fun _ => forall_congr' fun c => ?_
      refine forall_congr' fun hct => forall_congr' fun hc => ?_
      rw [hoth c hct hc]
    · -- `t` is the Z-child of `Y'`
      have hoth : ∀ c, c ≠ t.castSucc → ¬ RP (some c) (some Y'.castSucc) → ω c = ω' c := by
        intro c hct hc
        induction c using Fin.lastCases with
        | last => exact hl
        | cast c =>
          rw [hcc] at hc
          have hct' : c ≠ t := fun e => hct (by rw [e])
          rcases hsc.absent hc with ⟨h1, -⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
          · exact IH c (Or.inl h1)
          · refine IH c (Or.inr ((hsc.dep_lt h1).trans_eq' ?_ |>.trans (hsc.dep_lt ht)))
            rw [h3]
          · exact absurd (hsc.uniq h1 ht (h3.trans hYdef) (h2.trans hz.symm)) hct'
      have hc : ¬ RP (some t.castSucc) (some Y'.castSucc) := by
        rw [hcc]; exact hsc.ownZ ht hz
      rw [s187c_key_Z hω hG Y' _ hc, s187c_key_Z hω' hG' Y' _ hc, hY]
      congr 1; ext u
      refine and_congr_right fun _ => forall_congr' fun c => ?_
      refine forall_congr' fun hct => forall_congr' fun hc => ?_
      rw [hoth c hct hc]
  funext c
  induction c using Fin.lastCases with
  | cast c => exact hold c
  | last => exact hl

omit [DecidableRel RF] in
/-- **Multiplicity**: if `P_y ⊆ Q(S, x)` with `|Q| ≤ Q_b`, at most `Q_b^j` good configurations
share the seed set `S`. -/
theorem s143_mult (hsc : S184IsScheme RF sc)
    (hcc : ∀ a b : Fin k, RP (some a.castSucc) (some b.castSucc) ↔ RF (some a) (some b))
    {capN : ℕ} {s : Fin (k + 1) → ℕ}
    (Qf : Finset (Fin n) → (Fin n × Fin n → Bool) → Finset (Fin n)) {Qb : ℕ}
    (hQb : ∀ S x, (Qf S x).card ≤ Qb)
    (hQ : ∀ ω ∈ s062Cfg n s, ∀ x, s143Good RP sc capN ω x →
      ω (Fin.last k) ⊆ Qf (ω sc.s.castSucc) x)
    (S : Finset (Fin n)) (x : Fin n × Fin n → Bool) (T : Finset (Fin (k + 1) → Finset (Fin n)))
    (hT : ∀ ω ∈ T, ω ∈ s062Cfg n s ∧ ω sc.s.castSucc = S ∧ s143Good RP sc capN ω x) :
    T.card ≤ Qb ^ s (Fin.last k) := by
  classical
  have hmaps : ∀ ω ∈ T, ω (Fin.last k) ∈ powersetCard (s (Fin.last k)) (Qf S x) := by
    intro ω hω
    obtain ⟨h1, h2, h3⟩ := hT ω hω
    refine mem_powersetCard.2 ⟨?_, (s062_mem_cfg.1 h1).1 _⟩
    rw [← h2]; exact hQ ω h1 x h3
  have hinj : Set.InjOn (fun ω : Fin (k + 1) → Finset (Fin n) => ω (Fin.last k)) T := by
    intro ω hω ω' hω' he
    obtain ⟨h1, h2, h3⟩ := hT ω hω
    obtain ⟨h1', h2', h3'⟩ := hT ω' hω'
    exact s143_det hsc hcc h1 h1' h3.1 h3'.1 (h2.trans h2'.symm) he
  have := card_le_card_of_injOn _ hmaps hinj
  rw [card_powersetCard] at this
  exact this.trans ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (hQb S x) _))

omit [DecidableRel RF] in
/-- **The data are valid with multiplicity `M`.** -/
theorem s143_valid (hsc : S184IsScheme RF sc) (hX : S143Ext RF RP X) (capN : ℕ) (n : ℕ)
    (s : Fin (k + 1) → ℕ) (M : ℕ)
    (hmult : ∀ (S : Finset (Fin n)) (x : Fin n × Fin n → Bool)
      (T : Finset (Fin (k + 1) → Finset (Fin n))),
      (∀ ω ∈ T, ω ∈ s062Cfg n s ∧ ω sc.s.castSucc = S ∧ s143Good RP sc capN ω x) →
        T.card ≤ M) :
    S143Val (s143D RP sc capN n s) M where
  rq_inj := s187c_rq_inj sc
  A_sub := by
    intro ω _ i hi
    obtain ⟨u, v⟩ := i
    obtain ⟨a, b, -, ha, hb⟩ := s184_mem_A.1 hi
    exact mem_product.2 ⟨s062_sub_U ω a ha, s062_sub_U ω b hb⟩
  ind_sub := by
    intro ω _ i hi
    obtain ⟨u, v⟩ := i
    obtain ⟨hu, hv⟩ := mem_product.1 hi
    refine s184_mem_A.2 ⟨sc.s.castSucc, sc.s.castSucc, ?_, hu, hv⟩
    rw [hX.cc]; exact hsc.seed
  good_A := fun ω _ x hG => hG.1.1
  good_E := by
    intro ω _ x hG v hv r
    exact hG.1.2.1 v r fun c hc => absurd (s062_sub_U ω c hc) hv
  mult := hmult
  close := by
    intro ω hω u hu w hw
    refine ⟨fun hU => ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
    · obtain ⟨a, b, -, ha, -⟩ := s184_mem_A.1 h
      exact hU (s062_sub_U ω a ha)
    · obtain ⟨a, b, -, -, hb⟩ := s184_mem_A.1 h
      exact hU (s062_sub_U ω b hb)
    · by_contra hc
      push Not at hc
      obtain ⟨h1, h2⟩ := hc
      obtain ⟨a, b, hab, ha, hb⟩ := s184_mem_A.1 h1
      obtain ⟨a', b', hab', ha', hb'⟩ := s184_mem_A.1 h2
      have eb : b = sc.s.castSucc := s184_eq_of_mem hω hb hw
      have ea' : a' = sc.s.castSucc := s184_eq_of_mem hω ha' hw
      have eab : b' = a := s184_eq_of_mem hω hb' ha
      subst eb ea' eab
      induction b' using Fin.lastCases with
      | last =>
        by_cases hsX : sc.s = X
        · rw [hsX] at hab hab'
          rcases hX.one with h | h
          · exact hab' h
          · exact hab h
        · exact hab' (hX.cl _ hsX)
      | cast c =>
        rw [hX.cc] at hab hab'
        have has : c ≠ sc.s := fun h => hu (by rw [h] at ha; exact ha)
        rcases hsc.absent hab with ⟨h3, -⟩ | ⟨h3, -, -⟩ | ⟨-, h4, -⟩
        · exact has h3
        · exact h3 rfl
        rcases hsc.absent hab' with ⟨-, h5⟩ | ⟨-, h6, -⟩ | ⟨h7, -, -⟩
        · exact has h5
        · rw [h4] at h6; exact Bool.noConfusion h6
        · exact h7 rfl

/-! ## The forbidden arrows -/

omit [DecidableRel RF] in
/-- The forbidden arrows: those of the scheme, `P_y × P_X` (if `y ↛ X`), `P_X × P_y`
(if `X ↛ y`), and `P_y × P_y` (if `y` has no loop). -/
theorem s143_A_eq [DecidableRel RF] (hX : S143Ext RF RP X) (ω : Fin (k + 1) → Finset (Fin n)) :
    s184A RP ω = s184A RF (s187cRes ω) ∪
      ((if RP (some (Fin.last k)) (some X.castSucc) then ∅
          else ω (Fin.last k) ×ˢ ω X.castSucc) ∪
        (if RP (some X.castSucc) (some (Fin.last k)) then ∅
          else ω X.castSucc ×ˢ ω (Fin.last k))) ∪
      (if RP (some (Fin.last k)) (some (Fin.last k)) then ∅
        else ω (Fin.last k) ×ˢ ω (Fin.last k)) := by
  ext ⟨u, v⟩
  simp only [s184_mem_A, mem_union]
  constructor
  · rintro ⟨a, b, hab, ha, hb⟩
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => right; simp only [hab, ↓reduceIte]; exact mem_product.2 ⟨ha, hb⟩
      | cast b =>
        have : b = X := by by_contra h; exact hab (hX.lc b h)
        subst this; left; right; left; simp only [hab, ↓reduceIte]; exact mem_product.2 ⟨ha, hb⟩
    | cast a =>
      induction b using Fin.lastCases with
      | last =>
        have : a = X := by by_contra h; exact hab (hX.cl a h)
        subst this; left; right; right; simp only [hab, ↓reduceIte]
        exact mem_product.2 ⟨ha, hb⟩
      | cast b =>
        left; left
        rw [hX.cc] at hab
        exact ⟨a, b, hab, ha, hb⟩
  · rintro ((⟨a, b, hab, ha, hb⟩ | (h | h)) | h)
    · exact ⟨a.castSucc, b.castSucc, by rwa [hX.cc], ha, hb⟩
    · split_ifs at h with hl
      · exact absurd h (Finset.notMem_empty _)
      · obtain ⟨hu, hv⟩ := mem_product.1 h
        exact ⟨Fin.last k, X.castSucc, hl, hu, hv⟩
    · split_ifs at h with hl
      · exact absurd h (Finset.notMem_empty _)
      · obtain ⟨hu, hv⟩ := mem_product.1 h
        exact ⟨X.castSucc, Fin.last k, hl, hu, hv⟩
    · split_ifs at h with hl
      · exact absurd h (Finset.notMem_empty _)
      · obtain ⟨hu, hv⟩ := mem_product.1 h
        exact ⟨Fin.last k, Fin.last k, hl, hu, hv⟩

omit [DecidableRel RF] in
/-- **The number of forbidden arrows.** -/
theorem s143_card_A [DecidableRel RF] (hX : S143Ext RF RP X) {s : Fin (k + 1) → ℕ}
    {ω : Fin (k + 1) → Finset (Fin n)} (hω : ω ∈ s062Cfg n s) :
    (s184A RP ω).card = (s184A RF (s187cRes ω)).card +
      ((if RP (some (Fin.last k)) (some X.castSucc) then 0
          else s (Fin.last k) * s X.castSucc) +
        (if RP (some X.castSucc) (some (Fin.last k)) then 0
          else s X.castSucc * s (Fin.last k))) +
      (if RP (some (Fin.last k)) (some (Fin.last k)) then 0
        else s (Fin.last k) * s (Fin.last k)) := by
  obtain ⟨hc, hd⟩ := s062_mem_cfg.1 hω
  have hdl : Disjoint (ω (Fin.last k)) (ω X.castSucc) :=
    hd _ _ (fun h => Fin.castSucc_ne_last X h.symm)
  have hOld : ∀ i ∈ s184A RF (s187cRes ω), i.1 ∉ ω (Fin.last k) ∧ i.2 ∉ ω (Fin.last k) := by
    intro i hi
    obtain ⟨a, b, -, ha, hb⟩ := s184_mem_A.1 (show (i.1, i.2) ∈ s184A RF (s187cRes ω) from hi)
    exact ⟨fun h => Finset.disjoint_left.1 (hd _ _ (Fin.castSucc_ne_last a)) ha h,
      fun h => Finset.disjoint_left.1 (hd _ _ (Fin.castSucc_ne_last b)) hb h⟩
  rw [s143_A_eq hX ω]
  set P1 : Finset (Fin n × Fin n) := if RP (some (Fin.last k)) (some X.castSucc) then ∅
    else ω (Fin.last k) ×ˢ ω X.castSucc with hP1
  set P2 : Finset (Fin n × Fin n) := if RP (some X.castSucc) (some (Fin.last k)) then ∅
    else ω X.castSucc ×ˢ ω (Fin.last k) with hP2
  set P3 : Finset (Fin n × Fin n) := if RP (some (Fin.last k)) (some (Fin.last k)) then ∅
    else ω (Fin.last k) ×ˢ ω (Fin.last k) with hP3
  have m1 : ∀ i ∈ P1, i.1 ∈ ω (Fin.last k) ∧ i.2 ∈ ω X.castSucc := fun i hi => by
    rw [hP1] at hi; split_ifs at hi
    · exact absurd hi (Finset.notMem_empty _)
    · exact mem_product.1 hi
  have m2 : ∀ i ∈ P2, i.1 ∈ ω X.castSucc ∧ i.2 ∈ ω (Fin.last k) := fun i hi => by
    rw [hP2] at hi; split_ifs at hi
    · exact absurd hi (Finset.notMem_empty _)
    · exact mem_product.1 hi
  have m3 : ∀ i ∈ P3, i.1 ∈ ω (Fin.last k) ∧ i.2 ∈ ω (Fin.last k) := fun i hi => by
    rw [hP3] at hi; split_ifs at hi
    · exact absurd hi (Finset.notMem_empty _)
    · exact mem_product.1 hi
  have c1 : P1.card = if RP (some (Fin.last k)) (some X.castSucc) then 0
      else s (Fin.last k) * s X.castSucc := by
    rw [hP1]; split_ifs
    · rfl
    · rw [card_product, hc, hc]
  have c2 : P2.card = if RP (some X.castSucc) (some (Fin.last k)) then 0
      else s X.castSucc * s (Fin.last k) := by
    rw [hP2]; split_ifs
    · rfl
    · rw [card_product, hc, hc]
  have c3 : P3.card = if RP (some (Fin.last k)) (some (Fin.last k)) then 0
      else s (Fin.last k) * s (Fin.last k) := by
    rw [hP3]; split_ifs
    · rfl
    · rw [card_product, hc]
  have d12 : Disjoint P1 P2 := Finset.disjoint_left.2 fun i h1 h2 =>
    Finset.disjoint_left.1 hdl (m1 i h1).1 (m2 i h2).1
  have d0 : Disjoint (s184A RF (s187cRes ω)) (P1 ∪ P2) := Finset.disjoint_left.2 fun i h1 h2 => by
    rcases mem_union.1 h2 with h | h
    · exact (hOld i h1).1 (m1 i h).1
    · exact (hOld i h1).2 (m2 i h).2
  have d3 : Disjoint (s184A RF (s187cRes ω) ∪ (P1 ∪ P2)) P3 :=
    Finset.disjoint_left.2 fun i h1 h3 => by
      rcases mem_union.1 h1 with h | h
      · exact (hOld i h).1 (m3 i h3).1
      · rcases mem_union.1 h with h | h
        · exact Finset.disjoint_left.1 hdl (m3 i h3).2 (m1 i h).2
        · exact Finset.disjoint_left.1 hdl (m3 i h3).1 (m2 i h).1
  rw [card_union_of_disjoint d3, card_union_of_disjoint d0, card_union_of_disjoint d12, c1, c2,
    c3]

omit [DecidableRel RP] in
/-- An arrow of `A` outside the scheme's has an end in `P_y`. -/
lemma s143_A_new [DecidableRel RP]
    (hcc : ∀ a b : Fin k, RP (some a.castSucc) (some b.castSucc) ↔ RF (some a) (some b))
    (ω : Fin (k + 1) → Finset (Fin n)) {i : Fin n × Fin n} (hi : i ∈ s184A RP ω)
    (hno : i ∉ s184A RF (s187cRes ω)) :
    i.1 ∈ ω (Fin.last k) ∨ i.2 ∈ ω (Fin.last k) := by
  obtain ⟨a, b, hab, ha, hb⟩ := s184_mem_A.1 (show (i.1, i.2) ∈ s184A RP ω from hi)
  induction a using Fin.lastCases with
  | last => exact Or.inl ha
  | cast a =>
    induction b using Fin.lastCases with
    | last => exact Or.inr hb
    | cast b =>
      exact absurd (s184_mem_A.2 ⟨a, b, by rwa [hcc] at hab, ha, hb⟩) hno

/-- **The common forbidden arrows**: those of the scheme and at most `4 j |U ∩ U'|` more. -/
theorem s143_card_AA
    (hcc : ∀ a b : Fin k, RP (some a.castSucc) (some b.castSucc) ↔ RF (some a) (some b))
    {s : Fin (k + 1) → ℕ}
    {ω ω' : Fin (k + 1) → Finset (Fin n)} (hω : ω ∈ s062Cfg n s) (hω' : ω' ∈ s062Cfg n s) :
    (s184A RP ω ∩ s184A RP ω').card ≤
      (s184A RF (s187cRes ω) ∩ s184A RF (s187cRes ω')).card +
        4 * s (Fin.last k) * (s062U ω ∩ s062U ω').card := by
  classical
  set V := s062U ω ∩ s062U ω' with hV
  set B := ω (Fin.last k)
  set B' := ω' (Fin.last k)
  have hsub : s184A RP ω ∩ s184A RP ω' ⊆
      (s184A RF (s187cRes ω) ∩ s184A RF (s187cRes ω')) ∪
        ((B ×ˢ V ∪ V ×ˢ B) ∪ (B' ×ˢ V ∪ V ×ˢ B')) := by
    intro i hi
    obtain ⟨h1, h2⟩ := mem_inter.1 hi
    have hV1 : i.1 ∈ V := mem_inter.2 ⟨(s187c_A_sub_U ω h1).1, (s187c_A_sub_U ω' h2).1⟩
    have hV2 : i.2 ∈ V := mem_inter.2 ⟨(s187c_A_sub_U ω h1).2, (s187c_A_sub_U ω' h2).2⟩
    by_cases o1 : i ∈ s184A RF (s187cRes ω)
    · by_cases o2 : i ∈ s184A RF (s187cRes ω')
      · exact mem_union_left _ (mem_inter.2 ⟨o1, o2⟩)
      · refine mem_union_right _ (mem_union_right _ ?_)
        rcases s143_A_new hcc ω' h2 o2 with h | h
        · exact mem_union_left _ (mem_product.2 ⟨h, hV2⟩)
        · exact mem_union_right _ (mem_product.2 ⟨hV1, h⟩)
    · refine mem_union_right _ (mem_union_left _ ?_)
      rcases s143_A_new hcc ω h1 o1 with h | h
      · exact mem_union_left _ (mem_product.2 ⟨h, hV2⟩)
      · exact mem_union_right _ (mem_product.2 ⟨hV1, h⟩)
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  have hc1 : B.card = s (Fin.last k) := (s062_mem_cfg.1 hω).1 _
  have hc2 : B'.card = s (Fin.last k) := (s062_mem_cfg.1 hω').1 _
  have e1 := card_union_le (B ×ˢ V ∪ V ×ˢ B) (B' ×ˢ V ∪ V ×ˢ B')
  have e2 := card_union_le (B ×ˢ V) (V ×ˢ B)
  have e3 := card_union_le (B' ×ˢ V) (V ×ˢ B')
  rw [card_product, card_product, hc1] at e2
  rw [card_product, card_product, hc2] at e3
  have e : 4 * s (Fin.last k) * V.card = s (Fin.last k) * V.card + V.card * s (Fin.last k) +
      (s (Fin.last k) * V.card + V.card * s (Fin.last k)) := by ring
  omega

/-- **Lemma C with the thin anchor**: `|A ∩ A'| ≤ (2i + τ M + 4j) |U ∩ U'|`. -/
theorem s143_card_AA_le
    (hcc : ∀ a b : Fin k, RP (some a.castSucc) (some b.castSucc) ↔ RF (some a) (some b))
    {kk : Fin k → ℕ} {j : ℕ}
    {ω ω' : Fin (k + 1) → Finset (Fin n)} (hω : ω ∈ s062Cfg n (s187cS j kk))
    (hω' : ω' ∈ s062Cfg n (s187cS j kk)) (s : Fin k) {κ : Fin k → ℝ} {τ M : ℝ}
    (hτ : S184Overlap RF s κ τ) (hτ0 : 0 ≤ τ) (hM : 0 < M) (hk : ∀ a, (kk a : ℝ) ≤ κ a * M) :
    ((s184A RP ω ∩ s184A RP ω').card : ℝ) ≤
      (2 * (ω s.castSucc ∩ ω' s.castSucc).card + τ * M + 4 * j) *
        (s062U ω ∩ s062U ω').card := by
  have hr := s187c_res_mem hω
  have hr' := s187c_res_mem hω'
  simp only [s187cS_cs] at hr hr'
  have h1 := s184_card_AA_le hr hr' s hτ hτ0 hM hk
  have h2 := s143_card_AA hcc hω hω'
  simp only [s187cS_last] at h2
  have h3 : (s062U (s187cRes ω) ∩ s062U (s187cRes ω')).card ≤ (s062U ω ∩ s062U ω').card :=
    card_le_card (inter_subset_inter (s187c_U_res ω) (s187c_U_res ω'))
  have h3' : ((s062U (s187cRes ω) ∩ s062U (s187cRes ω')).card : ℝ) ≤
      (s062U ω ∩ s062U ω').card := by exact_mod_cast h3
  have h2' : ((s184A RP ω ∩ s184A RP ω').card : ℝ) ≤
      ((s184A RF (s187cRes ω) ∩ s184A RF (s187cRes ω')).card : ℝ) +
        4 * j * (s062U ω ∩ s062U ω').card := by exact_mod_cast h2
  have hc0 : 0 ≤ 2 * ((s187cRes ω s ∩ s187cRes ω' s).card : ℝ) + τ * M := by positivity
  have h4 := mul_le_mul_of_nonneg_left h3' hc0
  simp only [s187cRes] at h1 h4
  nlinarith

end facts

end Modal.Random
