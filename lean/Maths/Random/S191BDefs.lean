import Maths.Random.S184App
import Maths.Random.S079Asym
import Maths.Random.S191Reduce
import Maths.Random.S191Pair

/-!
# S191B, part 1: the configurations of Theorem 191 as plain-scheme data

Monograph chapter 6 (`\stno{191}`), statement file `191-determined-schemes-with-a-pair-root.md`.

A scheme with a pair root `S : S191Scheme m` (roots `s1, s2`, sources `src`, depths; valid in
the sense of `s191Valid`: no leaf groups) is encoded as a plain scheme `s191bSc S`
(`S184Scheme`): the "seed" is `s1`, a derived point has its source and kind, and each root is
its own source (`par r = r`, kind `Z`). Then
* `HasD` of the encoding is "has a D-child" (`s191b_hasD_iff`), and the critical points are
  the roots and the points with a child (`s191b_crit_iff`);
* the data `s184D RF (s191bSc S) n k` has the forbidden arrows `P_a × P_b` for every absent
  arrow `a ↛ b` (the two root arrows and the own pairs), and the requirements (R2) for every
  `t` and (R3) for every `Y` with a D-child: its good event is "the root is closed and `G_ω`"
  (`s191b_good_closed`, `s191b_good_good`).

Here: the properties needed by the generic far-pair bound (`s191b_valid`, `S079Valid`), Lemma
A(a) (`s191b_uniq`, from `s191_unique`), Lemma A(b) (`s191b_mapsOnto`), the number of forbidden
arrows `|A(ω)| = ∑_t k_t k_{Y'_t}` with `Y'` the other root at a root and the source elsewhere
(`s191b_card_A`), and the bound for the forbidden arrows inside the arrows of a second root
(`s191b_card_Ar_A`: `|Ar(R') ∩ A(ω)| ≤ |Ar(R') ∩ Ar(R)| + K |(T₁ ∪ T₂) ∩ D(ω)|`, the book's
Lemma D count, with `D(ω)` the derived clusters).
-/

namespace Modal.Random

open Finset

variable {m n : ℕ}

/-- The plain-scheme encoding of a scheme with a pair root. -/
def s191bSc (S : S191Scheme m) : S184Scheme m where
  s := S.s1
  zk := fun t => match S.src t with | some (b, _) => b | none => true
  par := fun t => match S.src t with | some (_, Y) => Y | none => t
  dep := S.depth

/-- `Y'`: the other root at a root, the source elsewhere. -/
def s191bY (S : S191Scheme m) (t : Fin m) : Fin m :=
  if t = S.s1 then S.s2 else if t = S.s2 then S.s1 else (s191bSc S).par t

section scheme

variable {RF : Option (Fin m) → Option (Fin m) → Prop} {S : S191Scheme m}

lemma s191b_par_some {t Y : Fin m} {b : Bool} (h : S.src t = some (b, Y)) :
    (s191bSc S).par t = Y ∧ (s191bSc S).zk t = b := by
  simp [s191bSc, h]

lemma s191b_par_none {t : Fin m} (h : S.src t = none) :
    (s191bSc S).par t = t ∧ (s191bSc S).zk t = true := by
  simp [s191bSc, h]

lemma s191b_ne (hV : s191Valid RF S) : S.s1 ≠ S.s2 := hV.1

lemma s191b_root_none (hV : s191Valid RF S) {t : Fin m} :
    S.src t = none ↔ (t = S.s1 ∨ t = S.s2) := hV.2.2.2.2.1 t

lemma s191b_loop (hV : s191Valid RF S) (t : Fin m) : RF (some t) (some t) := hV.2.1 t

lemma s191b_r12 (hV : s191Valid RF S) : ¬ RF (some S.s1) (some S.s2) := hV.2.2.1

lemma s191b_r21 (hV : s191Valid RF S) : ¬ RF (some S.s2) (some S.s1) := hV.2.2.2.1

lemma s191b_srcZ (hV : s191Valid RF S) {t Y : Fin m} (h : S.src t = some (true, Y)) :
    ¬ RF (some t) (some Y) ∧ S.depth Y < S.depth t := hV.2.2.2.2.2.1 t Y h

lemma s191b_srcD (hV : s191Valid RF S) {t Y : Fin m} (h : S.src t = some (false, Y)) :
    ¬ RF (some Y) (some t) ∧ S.depth Y < S.depth t := hV.2.2.2.2.2.2.1 t Y h

lemma s191b_S4 (hV : s191Valid RF S) {a b : Fin m} (h : ¬ RF (some a) (some b)) :
    S.IsRootPair a b ∨ S.src b = some (false, a) ∨ S.src a = some (true, b) :=
  hV.2.2.2.2.2.2.2.2 a b h

lemma s191b_grp (hV : s191Valid RF S) {t t' Y : Fin m} {b : Bool} (h : S.src t = some (b, Y))
    (h' : S.src t' = some (b, Y)) : t = t' := hV.2.2.2.2.2.2.2.1 t t' Y b h h'

/-- `HasD` of the encoding is "has a D-child". -/
lemma s191b_hasD_iff (hV : s191Valid RF S) {c : Fin m} :
    (s191bSc S).HasD c ↔ ∃ t, S.src t = some (false, c) := by
  constructor
  · rintro ⟨u, -, hp, hz⟩
    rcases hs : S.src u with _ | ⟨b, Y⟩
    · rw [(s191b_par_none hs).2] at hz; exact absurd hz (by decide)
    · obtain ⟨h1, h2⟩ := s191b_par_some hs
      rw [h1] at hp; rw [h2] at hz; subst hp hz; exact ⟨u, hs⟩
  · rintro ⟨t, ht⟩
    have hts : t ≠ S.s1 := fun h => by
      have := (s191b_root_none hV).2 (Or.inl h); rw [this] at ht; simp at ht
    exact ⟨t, hts, (s191b_par_some ht).1, (s191b_par_some ht).2⟩

/-- The two arrows of a pair are absent only for the root pair. -/
lemma s191b_not_both (hV : s191Valid RF S) {a b : Fin m} (hab : ¬ RF (some a) (some b))
    (hba : ¬ RF (some b) (some a)) : S.IsRootPair a b := by
  rcases s191b_S4 hV hab with h | h | h
  · exact h
  · rcases s191b_S4 hV hba with h' | h' | h'
    · rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
      · exact Or.inl ⟨h2, h1⟩
    · have := (s191b_srcD hV h).2; have := (s191b_srcD hV h').2; omega
    · rw [h] at h'; exact absurd (Option.some.inj h') (by simp)
  · rcases s191b_S4 hV hba with h' | h' | h'
    · rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
      · exact Or.inl ⟨h2, h1⟩
    · rw [h] at h'; exact absurd (Option.some.inj h') (by simp)
    · have := (s191b_srcZ hV h).2; have := (s191b_srcZ hV h').2; omega

/-- The only absent arrows between two roots are the arrows of the pair. -/
lemma s191b_root_absent (hV : s191Valid RF S) {a b : Fin m} (hab : ¬ RF (some a) (some b))
    (ha : S.src a = none) (hb : S.src b = none) : S.IsRootPair a b := by
  rcases s191b_S4 hV hab with h | h | h
  · exact h
  · rw [hb] at h; simp at h
  · rw [ha] at h; simp at h

end scheme

/-! ## The good event -/

section good

variable {RF : Option (Fin m) → Option (Fin m) → Prop} [DecidableRel RF] {S : S191Scheme m}

/-- A good configuration has a closed root. -/
lemma s191b_good_closed (hV : s191Valid RF S) {ω : Fin m → Finset (Fin n)}
    {x : Fin n × Fin n → Bool} (hG : s184Good RF (s191bSc S) ω x) : s191Closed S ω x :=
  fun _ hu _ hv => ⟨hG.1 _ (s184_mem_A.2 ⟨_, _, s191b_r12 hV, hu, hv⟩),
    hG.1 _ (s184_mem_A.2 ⟨_, _, s191b_r21 hV, hv, hu⟩)⟩

/-- A good configuration satisfies the book's `G_ω`. -/
lemma s191b_good_good (hV : s191Valid RF S) {ω : Fin m → Finset (Fin n)}
    {x : Fin n × Fin n → Bool} (hG : s184Good RF (s191bSc S) ω x) : s191Good RF S ω x := by
  refine ⟨fun a b hab _ u hu v hv => hG.1 _ (s184_mem_A.2 ⟨a, b, hab, hu, hv⟩), ?_, ?_⟩
  · intro t u hu
    obtain ⟨r, hr⟩ := s184_rq_surj (s191bSc S) (tb := (t, true)) (Or.inl rfl)
    have happ : s184App RF ω u (s184rq (s191bSc S) r) := by
      intro c hc; rw [hr]; simp only [↓reduceIte]
      by_contra hn
      exact hu (mem_biUnion.2 ⟨c, mem_filter.2 ⟨mem_univ _, hn⟩, hc⟩)
    obtain ⟨i, hi, hx⟩ := hG.2 u r happ
    simp only [s062H, hr, ↓reduceIte, mem_product, mem_singleton] at hi
    exact ⟨i.2, hi.2, by rw [show (u, i.2) = i from Prod.ext hi.1.symm rfl]; exact hx⟩
  · intro Y hY u hu
    obtain ⟨r, hr⟩ := s184_rq_surj (s191bSc S) (tb := (Y, false))
      (Or.inr ((s191b_hasD_iff hV).2 hY))
    have happ : s184App RF ω u (s184rq (s191bSc S) r) := by
      intro c hc; rw [hr]; simp only [Bool.false_eq_true, ↓reduceIte]
      by_contra hn
      exact hu (mem_biUnion.2 ⟨c, mem_filter.2 ⟨mem_univ _, hn⟩, hc⟩)
    obtain ⟨i, hi, hx⟩ := hG.2 u r happ
    simp only [s062H, hr, Bool.false_eq_true, ↓reduceIte, mem_product, mem_singleton] at hi
    exact ⟨i.1, hi.1, by rw [show (i.1, u) = i from Prod.ext rfl hi.2.symm]; exact hx⟩

/-- **Lemma A(a)**: two good configurations with the same root are equal. -/
theorem s191b_uniq (hV : s191Valid RF S) {k : Fin m → ℕ} {ω ω' : Fin m → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n k) (hω' : ω' ∈ s062Cfg n k) {x : Fin n × Fin n → Bool}
    (hG : s184Good RF (s191bSc S) ω x) (hG' : s184Good RF (s191bSc S) ω' x)
    (h1 : ω S.s1 = ω' S.s1) (h2 : ω S.s2 = ω' S.s2) : ω = ω' :=
  s191_unique hV (s062_mem_cfg.1 hω).2 (s062_mem_cfg.1 hω').2 (s191b_good_closed hV hG)
    (s191b_good_good hV hG) (s191b_good_closed hV hG') (s191b_good_good hV hG') h1 h2

/-- The properties used by the generic far-pair bound. -/
theorem s191b_valid (S : S191Scheme m) (n : ℕ) (k : Fin m → ℕ) :
    S079Valid (s184D RF (s191bSc S) n k) where
  rq_inj := s184_rq_inj _
  A_sub := by
    intro ω i hi
    obtain ⟨u, v⟩ := i
    obtain ⟨a, b, -, ha, hb⟩ := s184_mem_A.1 hi
    exact mem_product.2 ⟨s062_sub_U ω a ha, s062_sub_U ω b hb⟩
  good_A := fun ω _ x hG => hG.1
  good_E := by
    intro ω _ x hG v hv r
    exact hG.2 v r fun c hc => absurd (s062_sub_U ω c hc) hv

/-- **Lemma A(b)**: a good configuration with nonempty clusters gives a partition, when every
point has a successor outside the configuration and some point lies outside it. -/
theorem s191b_mapsOnto (hcen : Modal.IsCentral RF none) {k : Fin m → ℕ}
    {ω : Fin m → Finset (Fin n)} (hω : ω ∈ s062Cfg n k) {x : Fin n × Fin n → Bool}
    (hG : s184Good RF (s191bSc S) ω x) (hne : ∀ t, (ω t).Nonempty) (hA : ∃ v, v ∉ s062U ω)
    (hout : ∀ u, ∃ v ∉ s062U ω, x (u, v) = true) :
    Modal.MapsOnto (fun u v : Fin n => x (u, v) = true) RF := by
  classical
  have hX : ∀ i j, i ≠ j → Disjoint (ω i) (ω j) := (s062_mem_cfg.1 hω).2
  have hnone : ∀ v, v ∉ s062U ω → s059toF ω v = none := fun v hv =>
    s059toF_none fun i hi => hv (s062_sub_U ω i hi)
  refine s059_mapsOnto_toF RF x ω hX hne ?_ ?_ ?_
  · obtain ⟨v, hv⟩ := hA
    exact ⟨v, fun i hi => hv (s062_sub_U ω i hi)⟩
  · intro u v h
    rcases hu : s059toF ω u with _ | a
    · rw [hu] at h; exact absurd (hcen.2 _).1 h
    rcases hv : s059toF ω v with _ | b
    · rw [hv] at h; exact absurd (hcen.2 _).2 h
    rw [hu, hv] at h
    exact hG.1 _ (s184_mem_A.2 ⟨a, b, h, (s059toF_eq_some hX u a).1 hu,
      (s059toF_eq_some hX v b).1 hv⟩)
  · intro u t ht
    rcases t with _ | c
    · obtain ⟨v, hv, hx⟩ := hout u
      exact ⟨v, hnone v hv, hx⟩
    · obtain ⟨r, hr⟩ := s184_rq_surj (s191bSc S) (tb := (c, true)) (Or.inl rfl)
      have happ : s184App RF ω u (s184rq (s191bSc S) r) := by
        intro a ha
        rw [hr]
        rw [s059toF_some hX ha] at ht
        exact ht
      obtain ⟨i, hi, hx⟩ := hG.2 u r happ
      simp only [s062H, hr, ↓reduceIte, mem_product, mem_singleton] at hi
      refine ⟨i.2, s059toF_some hX hi.2, ?_⟩
      rw [show (u, i.2) = i from Prod.ext hi.1.symm rfl]; exact hx

end good

/-! ## The number of forbidden arrows -/

section cardA

variable {RF : Option (Fin m) → Option (Fin m) → Prop} [DecidableRel RF] {S : S191Scheme m}

/-- **The number of forbidden arrows**: `|A(ω)| = ∑_t k_t k_{Y'_t}` (`2 k₁ k₂` for the root
pair, `k_t k_{Y_t}` for the own pair of a derived point). -/
theorem s191b_card_A (hV : s191Valid RF S) {k : Fin m → ℕ} {ω : Fin m → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n k) : (s184A RF ω).card = ∑ t, k t * k (s191bY S t) := by
  classical
  obtain ⟨hc, hd⟩ := s062_mem_cfg.1 hω
  rw [s184A, card_biUnion]
  swap
  · intro ab _ ab' _ hne
    rw [Function.onFun, disjoint_product]
    by_cases h1 : ab.1 = ab'.1
    · exact Or.inr (hd _ _ fun h2 => hne (Prod.ext h1 h2))
    · exact Or.inl (hd _ _ h1)
  simp only [card_product, hc]
  have hne := s191b_ne hV
  have hs1 : S.src S.s1 = none := (s191b_root_none hV).2 (Or.inl rfl)
  have hs2 : S.src S.s2 = none := (s191b_root_none hV).2 (Or.inr rfl)
  let i : Fin m × Fin m → Fin m := fun ab =>
    if ab = (S.s1, S.s2) then S.s1 else if ab = (S.s2, S.s1) then S.s2
    else if S.src ab.2 = some (false, ab.1) then ab.2 else ab.1
  let j : Fin m → Fin m × Fin m := fun t =>
    if t = S.s1 then (S.s1, S.s2) else if t = S.s2 then (S.s2, S.s1)
    else if (s191bSc S).zk t then (t, (s191bSc S).par t) else ((s191bSc S).par t, t)
  -- a derived point has a source
  have hder : ∀ t, t ≠ S.s1 → t ≠ S.s2 → ∃ b Y, S.src t = some (b, Y) := by
    intro t h1 h2
    rcases hs : S.src t with _ | ⟨b, Y⟩
    · rcases (s191b_root_none hV).1 hs with h | h
      · exact absurd h h1
      · exact absurd h h2
    · exact ⟨b, Y, rfl⟩
  have hjF : ∀ t, j t ∈ s184F RF := by
    intro t
    simp only [s184F, mem_filter, mem_univ, true_and, j]
    by_cases h1 : t = S.s1
    · simp only [h1, ↓reduceIte]; exact s191b_r12 hV
    simp only [h1, ↓reduceIte]
    by_cases h2 : t = S.s2
    · simp only [h2, ↓reduceIte]; exact s191b_r21 hV
    simp only [h2, ↓reduceIte]
    obtain ⟨b, Y, hs⟩ := hder t h1 h2
    obtain ⟨hp, hz⟩ := s191b_par_some hs
    rw [hp, hz]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact (s191b_srcD hV hs).1
    · simp only [↓reduceIte]; exact (s191b_srcZ hV hs).1
  have hleft : ∀ ab ∈ s184F RF, j (i ab) = ab := by
    rintro ⟨a, b⟩ hab
    have hab' : ¬ RF (some a) (some b) := by simpa [s184F] using hab
    rcases s191b_S4 hV hab' with (⟨h1, h2⟩ | ⟨h1, h2⟩) | h | h
    · subst h1 h2; simp [i, j]
    · subst h1 h2; simp [i, j, hne, Ne.symm hne]
    · -- `b` is the D-child of `a`
      have hb1 : b ≠ S.s1 := fun e => by rw [e, hs1] at h; simp at h
      have hb2 : b ≠ S.s2 := fun e => by rw [e, hs2] at h; simp at h
      have hi : i (a, b) = b := by
        simp only [i, Prod.mk.injEq, hb1, hb2, and_false, ↓reduceIte, h]
      rw [hi]
      obtain ⟨hp, hz⟩ := s191b_par_some h
      simp only [j, hb1, hb2, ↓reduceIte, hp, hz, Bool.false_eq_true]
    · -- `a` is the Z-child of `b`
      have ha1 : a ≠ S.s1 := fun e => by rw [e, hs1] at h; simp at h
      have ha2 : a ≠ S.s2 := fun e => by rw [e, hs2] at h; simp at h
      have hn : S.src b ≠ some (false, a) := fun h' => by
        have := (s191b_srcZ hV h).2; have := (s191b_srcD hV h').2; omega
      have hi : i (a, b) = a := by
        simp only [i, Prod.mk.injEq, ha1, ha2, false_and, ↓reduceIte, hn]
      rw [hi]
      obtain ⟨hp, hz⟩ := s191b_par_some h
      simp only [j, ha1, ha2, ↓reduceIte, hp, hz]
  have hright : ∀ t, i (j t) = t := by
    intro t
    by_cases h1 : t = S.s1
    · subst h1; simp [i, j]
    by_cases h2 : t = S.s2
    · subst h2; simp [i, j, Ne.symm hne]
    obtain ⟨b, Y, hs⟩ := hder t h1 h2
    obtain ⟨hp, hz⟩ := s191b_par_some hs
    cases b
    · simp [i, j, h1, h2, hp, hz, hs]
    · have hn : S.src Y ≠ some (false, t) := fun h' => by
        have := (s191b_srcZ hV hs).2; have := (s191b_srcD hV h').2; omega
      simp [i, j, h1, h2, hp, hz, hn]
  have hjk : ∀ t, k (j t).1 * k (j t).2 = k t * k (s191bY S t) := by
    intro t
    by_cases h1 : t = S.s1
    · simp [j, s191bY, h1]
    by_cases h2 : t = S.s2
    · simp [j, s191bY, h2, Ne.symm hne]
    by_cases hz : (s191bSc S).zk t = true
    · simp [j, s191bY, h1, h2, hz]
    · simp [j, s191bY, h1, h2, hz, mul_comm]
  refine Finset.sum_nbij' i j (fun _ _ => mem_univ _) (fun t _ => hjF t) hleft
    (fun t _ => hright t) fun ab hab => ?_
  have := hjk (i ab)
  rw [hleft ab hab] at this
  exact this

end cardA

/-! ## Forbidden arrows inside the arrows of another root -/

section arrows

variable {RF : Option (Fin m) → Option (Fin m) → Prop} [DecidableRel RF] {S : S191Scheme m}

/-- The derived clusters of a configuration. -/
def s191bDer (S : S191Scheme m) (ω : Fin m → Finset (Fin n)) : Finset (Fin n) :=
  s062U ω \ (ω S.s1 ∪ ω S.s2)

/-- The arrows of `R'` in `A(ω)` with an end at a point `w` outside the root of `ω`: at most one
for each point of the other set of `R'` (both directions would make `w` a root point). -/
lemma s191b_card_E (hV : s191Valid RF S) {k : Fin m → ℕ} {ω : Fin m → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n k) {T₁ T₂ : Finset (Fin n)} (hT : Disjoint T₁ T₂) {w : Fin n}
    (hwR : w ∉ ω S.s1 ∪ ω S.s2) :
    ((s191Ar T₁ T₂ ∩ s184A RF ω).filter (fun i => i.1 = w ∨ i.2 = w)).card ≤
      (if w ∈ T₁ then T₂ else T₁).card := by
  classical
  have dT : ∀ u, u ∈ T₁ → u ∉ T₂ := fun u h => Finset.disjoint_left.1 hT h
  set o : Fin n × Fin n → Fin n := fun i => if i.1 = w then i.2 else i.1 with ho
  refine card_le_card_of_injOn o ?_ ?_
  · rintro ⟨u, v⟩ hi
    simp only [coe_filter, Set.mem_ofPred_eq, mem_inter, s191Ar, mem_union,
      mem_product] at hi
    obtain ⟨⟨hAr, -⟩, hw⟩ := hi
    simp only [ho, mem_coe]
    by_cases hu : u = w
    · subst hu
      simp only [↓reduceIte]
      by_cases h1 : u ∈ T₁
      · simp only [h1, ↓reduceIte]; rcases hAr with h | h
        · exact h.2
        · exact absurd h.1 (dT u h1)
      · simp only [h1, ↓reduceIte]; rcases hAr with h | h
        · exact absurd h.1 h1
        · exact h.2
    · have hv : v = w := hw.resolve_left hu
      subst hv
      simp only [hu, ↓reduceIte]
      by_cases h1 : v ∈ T₁
      · simp only [h1, ↓reduceIte]; rcases hAr with h | h
        · exact absurd h.2 (dT v h1)
        · exact h.1
      · simp only [h1, ↓reduceIte]; rcases hAr with h | h
        · exact h.1
        · exact absurd h.2 h1
  · -- both directions would put `w` into the root
    have both : ∀ v, (w, v) ∈ s184A RF ω → (v, w) ∈ s184A RF ω → False := by
      intro v h1 h2
      obtain ⟨a, b, hab, ha, hb⟩ := s184_mem_A.1 h1
      obtain ⟨b', a', hba, hb', ha'⟩ := s184_mem_A.1 h2
      have e1 : a' = a := s184_eq_of_mem hω ha' ha
      have e2 : b' = b := s184_eq_of_mem hω hb' hb
      subst e1 e2
      rcases s191b_not_both hV hab hba with ⟨h1, -⟩ | ⟨h1, -⟩
      · subst h1; exact hwR (mem_union_left _ ha)
      · subst h1; exact hwR (mem_union_right _ ha)
    rintro ⟨u, v⟩ h1 ⟨u', v'⟩ h2 he
    simp only [coe_filter, Set.mem_ofPred_eq, mem_inter] at h1 h2
    obtain ⟨⟨-, hA⟩, hw⟩ := h1
    obtain ⟨⟨-, hA'⟩, hw'⟩ := h2
    simp only [ho] at he
    by_cases hu : u = w
    · by_cases hu' : u' = w
      · subst hu hu'; simp only [↓reduceIte] at he; rw [he]
      · have hv' : v' = w := hw'.resolve_left hu'
        subst hu hv'
        simp only [↓reduceIte, hu'] at he
        subst he
        exact (both _ hA hA').elim
    · have hv : v = w := hw.resolve_left hu
      by_cases hu' : u' = w
      · subst hv hu'
        simp only [↓reduceIte, hu] at he
        subst he
        exact (both _ hA' hA).elim
      · have hv' : v' = w := hw'.resolve_left hu'
        subst hv hv'
        simp only [hu, hu', ↓reduceIte] at he
        rw [he]

/-- **The forbidden arrows inside the arrows of a second root** `R' = (T₁, T₂)`: those with both
ends in the root of `ω` are arrows of the root, and every point of `R'` in a derived cluster
carries at most `K` of the others. -/
theorem s191b_card_Ar_A (hV : s191Valid RF S) {k : Fin m → ℕ} {ω : Fin m → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n k) {T₁ T₂ : Finset (Fin n)} (hT : Disjoint T₁ T₂) {K : ℕ}
    (hK₁ : T₁.card ≤ K) (hK₂ : T₂.card ≤ K) :
    (s191Ar T₁ T₂ ∩ s184A RF ω).card ≤
      (s191Ar T₁ T₂ ∩ s191Ar (ω S.s1) (ω S.s2)).card +
        K * ((T₁ ∪ T₂) ∩ s191bDer S ω).card := by
  classical
  set R := ω S.s1 ∪ ω S.s2 with hR
  set Dw := s191bDer S ω with hDw
  set X := s191Ar T₁ T₂ ∩ s184A RF ω with hX
  set E : Fin n → Finset (Fin n × Fin n) := fun w => X.filter fun i => i.1 = w ∨ i.2 = w
    with hEdef
  have hroot : ∀ c, c = S.s1 ∨ c = S.s2 → S.src c = none := fun c hc =>
    (s191b_root_none hV).2 hc
  have hsplit : X ⊆ (s191Ar T₁ T₂ ∩ s191Ar (ω S.s1) (ω S.s2)) ∪
      ((T₁ ∪ T₂) ∩ Dw).biUnion E := by
    rintro ⟨u, v⟩ hi
    have hi' := hi
    obtain ⟨hAr, hA⟩ := mem_inter.1 hi
    obtain ⟨a, b, hab, ha, hb⟩ := s184_mem_A.1 hA
    by_cases hu : u ∈ R
    · by_cases hv : v ∈ R
      · -- both ends in the root
        refine mem_union_left _ (mem_inter.2 ⟨hAr, ?_⟩)
        have ea : a = S.s1 ∨ a = S.s2 := by
          rcases mem_union.1 hu with h | h
          · exact Or.inl (s184_eq_of_mem hω ha h)
          · exact Or.inr (s184_eq_of_mem hω ha h)
        have eb : b = S.s1 ∨ b = S.s2 := by
          rcases mem_union.1 hv with h | h
          · exact Or.inl (s184_eq_of_mem hω hb h)
          · exact Or.inr (s184_eq_of_mem hω hb h)
        rcases s191b_root_absent hV hab (hroot a ea) (hroot b eb) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · subst h1 h2; simp [s191Ar, mem_product, ha, hb]
        · subst h1 h2; simp [s191Ar, mem_product, ha, hb]
      · refine mem_union_right _ (mem_biUnion.2 ⟨v, ?_, mem_filter.2 ⟨hi', Or.inr rfl⟩⟩)
        refine mem_inter.2 ⟨?_, mem_sdiff.2 ⟨s062_sub_U ω b hb, hv⟩⟩
        simp only [s191Ar, mem_union, mem_product] at hAr
        rcases hAr with h | h
        · exact mem_union_right _ h.2
        · exact mem_union_left _ h.2
    · refine mem_union_right _ (mem_biUnion.2 ⟨u, ?_, mem_filter.2 ⟨hi', Or.inl rfl⟩⟩)
      refine mem_inter.2 ⟨?_, mem_sdiff.2 ⟨s062_sub_U ω a ha, hu⟩⟩
      simp only [s191Ar, mem_union, mem_product] at hAr
      rcases hAr with h | h
      · exact mem_union_left _ h.1
      · exact mem_union_right _ h.1
  have hE : ∀ w ∈ (T₁ ∪ T₂) ∩ Dw, (E w).card ≤ K := by
    intro w hw
    have hwR : w ∉ R := (mem_sdiff.1 (mem_inter.1 hw).2).2
    refine (s191b_card_E hV hω hT hwR).trans ?_
    split_ifs
    · exact hK₂
    · exact hK₁
  calc X.card ≤ ((s191Ar T₁ T₂ ∩ s191Ar (ω S.s1) (ω S.s2)) ∪
        ((T₁ ∪ T₂) ∩ Dw).biUnion E).card := card_le_card hsplit
    _ ≤ (s191Ar T₁ T₂ ∩ s191Ar (ω S.s1) (ω S.s2)).card + (((T₁ ∪ T₂) ∩ Dw).biUnion E).card :=
        card_union_le _ _
    _ ≤ (s191Ar T₁ T₂ ∩ s191Ar (ω S.s1) (ω S.s2)).card + ∑ w ∈ (T₁ ∪ T₂) ∩ Dw, (E w).card :=
        Nat.add_le_add_left card_biUnion_le _
    _ ≤ (s191Ar T₁ T₂ ∩ s191Ar (ω S.s1) (ω S.s2)).card + ((T₁ ∪ T₂) ∩ Dw).card * K := by
        refine Nat.add_le_add_left ?_ _
        exact Finset.sum_le_card_nsmul _ _ _ hE
    _ = _ := by ring

end arrows

end Modal.Random
