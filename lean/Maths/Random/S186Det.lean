import Maths.Random.S186Defs

/-!
# S186 (general), part 2: what a seed determines (the book's Lemma A and formula (1))

For a scheme with one choice and two good configurations with the same seed (same `x`):
* `s186g_det`: every cluster outside the subtree of the choice (`c`, its children, the
  remainder) is the same, and so is the source set `X = c ∪ remainder ∪ Q`;
* `s186g_uniq`: if moreover the chosen sets agree, the configurations are equal;
* `s186g_mult`: hence at most `C(b, k_c)` good configurations have a given seed (`b = |X|`),
  the book's (1).
The proof is the induction on the depth of `s184_uniq`, with the exception at the choice node.
-/

namespace Modal.GenSM

open Finset Modal.Random Modal.S045

variable {m n : ℕ}
variable {RF : Option (Fin m) → Option (Fin m) → Prop} {ch : S186gScheme m}

/-! ## Scheme facts -/

/-- The absent arrows of the extended frame, by kind. -/
lemma s186g_absent_cases (hsc : S186gIs RF ch) {a b : Fin (m + 1)}
    (hab : ¬ s186gRF RF ch (some a) (some b)) :
    (a = ch.sc.s.castSucc ∧ b = ch.sc.s.castSucc) ∨
      (∃ w, w ≠ ch.sc.s ∧ ch.sc.zk w = false ∧ b = w.castSucc ∧
        a = (ch.sc.par w).castSucc) ∨
      (∃ w, w ≠ ch.sc.s ∧ ch.sc.zk w = true ∧ a = w.castSucc ∧
        b = (ch.sc.par w).castSucc) ∨
      (ch.u = none ∧ a = ch.Y.castSucc ∧ b = Fin.last m) := by
  rcases s186g_absent hab with ⟨a', b', rfl, rfl, h⟩ | h
  · rcases hsc.absent h with ⟨rfl, rfl⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨b', h1, h2, rfl, by rw [h3]⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨a', h1, h2, rfl, by rw [h3]⟩))
  · exact Or.inr (Or.inr (Or.inr h))

lemma s186g_par_ne_self (hsc : S186gIs RF ch) {t : Fin m} (ht : t ≠ ch.sc.s) :
    ch.sc.par t ≠ t := fun e => by
  have := hsc.dep_lt ht; rw [e] at this; exact lt_irrefl _ this

/-- The source of a point outside the subtree is outside the subtree. -/
lemma s186g_notSub_par (hsc : S186gIs RF ch) {t : Fin m} (ht : t ≠ ch.sc.s)
    (hn : ¬ ch.InSub t) : ¬ ch.InSub (ch.sc.par t) := by
  rintro (h | ⟨h1, h2⟩ | h)
  · exact hn (Or.inr (Or.inl ⟨ht, h⟩))
  · exact hsc.leafC h1 h2 ht rfl
  · exact (hsc.rem_some h).2.2.2.2 t ht rfl

lemma s186g_notSub_Y (hsc : S186gIs RF ch) : ¬ ch.InSub ch.Y := by
  rintro (h | ⟨h1, h2⟩ | h)
  · exact hsc.Y_ne_c h
  · have a := hsc.dep_lt h1
    have b := hsc.dep_lt hsc.c_ne
    rw [h2] at a; unfold S186gScheme.Y at a; omega
  · exact (hsc.rem_some h).2.2.2.2 ch.c hsc.c_ne rfl

lemma s186g_notSub_s (hsc : S186gIs RF ch) : ¬ ch.InSub ch.sc.s := by
  rintro (h | ⟨h1, -⟩ | h)
  · exact hsc.c_ne h.symm
  · exact h1 rfl
  · exact (hsc.rem_some h).1 rfl

lemma s186g_cs_inj {a b : Fin m} (h : a.castSucc = b.castSucc) : a = b :=
  Fin.castSucc_injective m h

/-- The indices of the source set. -/
def s186gXi (ch : S186gScheme m) (a : Fin (m + 1)) : Prop :=
  a = ch.c.castSucc ∨ a = s186gRi ch ∨ a = Fin.last m

lemma s186g_Ri_some {u₀ : Fin m} (hu : ch.u = some u₀) : s186gRi ch = u₀.castSucc := by
  unfold s186gRi; rw [hu]

lemma s186g_Ri_none (hu : ch.u = none) : s186gRi ch = Fin.last m := by
  unfold s186gRi; rw [hu]

/-- A child of the kind of `c` of its source is `c` or the remainder. -/
lemma s186g_sibling (hsc : S186gIs RF ch) {w : Fin m} (hw : w ≠ ch.sc.s)
    (hp : ch.sc.par w = ch.Y) (hz : ch.sc.zk w = ch.sc.zk ch.c) :
    s186gXi ch w.castSucc := by
  rcases hsc.uniq hw hsc.c_ne hp hz with rfl | ⟨rfl, -⟩ | ⟨h, -⟩
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl (by rw [s186g_Ri_some h]))

/-! ## The determined part -/

section det

variable [DecidableRel RF]

variable {k : Fin (m + 1) → ℕ}

lemma s186g_Q_empty {ω : Fin (m + 1) → Finset (Fin n)} (hω : ω ∈ s062Cfg n k)
    (hQ : ch.u = none ∨ k (Fin.last m) = 0) {u₀ : Fin m} (hu : ch.u = some u₀) :
    ω (Fin.last m) = ∅ := by
  rcases hQ with h | h
  · rw [h] at hu; exact absurd hu (by simp)
  · rw [← card_eq_zero, (s062_mem_cfg.1 hω).1, h]

/-- The `D`-child `t` of `Y_t` (unique of its kind): its cluster from the others. -/
lemma s186g_key_D {ω : Fin (m + 1) → Finset (Fin n)} (hω : ω ∈ s062Cfg n k)
    {x : Fin n × Fin n → Bool} (hG : s186gG RF ch ω x) (hsc : S186gIs RF ch) {t : Fin m}
    (ht : t ≠ ch.sc.s) (hz : ch.sc.zk t = false) :
    ω t.castSucc = univ.filter fun v =>
      (∀ w ∈ ω (ch.sc.par t).castSucc, x (if false then (v, w) else (w, v)) = false) ∧
      ∀ a, (a ≠ t.castSucc ∧ ¬ s186gRF RF ch (some (ch.sc.par t).castSucc) (some a)) →
        v ∉ ω a := by
  have hD : ch.sc.HasD (ch.sc.par t) := ⟨t, ht, rfl, hz⟩
  ext v
  simp only [mem_filter, mem_univ, true_and, Bool.false_eq_true, ite_false]
  rw [s186g_D_iff hG hD]
  constructor
  · intro hv
    refine ⟨⟨t.castSucc, by simpa using hsc.ownD ht hz, hv⟩, fun a ⟨hat, _⟩ ha => hat ?_⟩
    exact s186g_eq_of_mem hω ha hv
  · rintro ⟨⟨a, ha, hv⟩, hno⟩
    by_cases hat : a = t.castSucc
    · exact hat ▸ hv
    · exact absurd hv (hno a ⟨hat, ha⟩)

/-- The `Z`-child `t` of `Y_t`. -/
lemma s186g_key_Z {ω : Fin (m + 1) → Finset (Fin n)} (hω : ω ∈ s062Cfg n k)
    {x : Fin n × Fin n → Bool} (hG : s186gG RF ch ω x) (hsc : S186gIs RF ch) {t : Fin m}
    (ht : t ≠ ch.sc.s) (hz : ch.sc.zk t = true) :
    ω t.castSucc = univ.filter fun v =>
      (∀ w ∈ ω (ch.sc.par t).castSucc, x (if true then (v, w) else (w, v)) = false) ∧
      ∀ a, (a ≠ t.castSucc ∧ ¬ s186gRF RF ch (some a) (some (ch.sc.par t).castSucc)) →
        v ∉ ω a := by
  ext v
  simp only [mem_filter, mem_univ, true_and, ite_true]
  rw [s186g_Z_iff hG]
  constructor
  · intro hv
    refine ⟨⟨t.castSucc, by simpa using hsc.ownZ ht hz, hv⟩, fun a ⟨hat, _⟩ ha => hat ?_⟩
    exact s186g_eq_of_mem hω ha hv
  · rintro ⟨⟨a, ha, hv⟩, hno⟩
    by_cases hat : a = t.castSucc
    · exact hat ▸ hv
    · exact absurd hv (hno a ⟨hat, ha⟩)

/-- Two filters agree when their data agree. -/
lemma s186g_filter_congr {ω ω' : Fin (m + 1) → Finset (Fin n)} {x : Fin n × Fin n → Bool}
    (P : Fin (m + 1) → Prop) [DecidablePred P] (Y : Fin (m + 1)) (hY : ω Y = ω' Y)
    (hP : ∀ a, P a → ω a = ω' a) (out : Bool) :
    (univ.filter fun v => (∀ w ∈ ω Y, x (if out then (v, w) else (w, v)) = false) ∧
      ∀ a, P a → v ∉ ω a) =
    (univ.filter fun v => (∀ w ∈ ω' Y, x (if out then (v, w) else (w, v)) = false) ∧
      ∀ a, P a → v ∉ ω' a) := by
  ext v
  simp only [mem_filter, mem_univ, true_and, hY]
  refine and_congr_right fun _ => forall_congr' fun a => forall_congr' fun ha => ?_
  rw [hP a ha]

/-- **Lemma A(a), the determined part**: outside the subtree of the choice the clusters agree,
and so does the source set `X`. -/
theorem s186g_det (hsc : S186gIs RF ch) {ω ω' : Fin (m + 1) → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n k) (hω' : ω' ∈ s062Cfg n k) (hQ : ch.u = none ∨ k (Fin.last m) = 0)
    {x : Fin n × Fin n → Bool} (hG : s186gG RF ch ω x) (hG' : s186gG RF ch ω' x)
    (hs : ω ch.sc.s.castSucc = ω' ch.sc.s.castSucc) :
    (∀ t, ¬ ch.InSub t → ω t.castSucc = ω' t.castSucc) ∧ s186gX ch ω = s186gX ch ω' := by
  classical
  have part1 : ∀ t, ¬ ch.InSub t → ω t.castSucc = ω' t.castSucc := by
    intro t
    induction h : ch.sc.dep t using Nat.strong_induction_on generalizing t with
    | _ d ih =>
    intro hn
    by_cases ht : t = ch.sc.s
    · rw [ht]; exact hs
    have IH : ∀ w, ¬ ch.InSub w → ch.sc.dep w < ch.sc.dep t → ω w.castSucc = ω' w.castSucc :=
      fun w hw hd => ih _ (h ▸ hd) w rfl hw
    set Yt := ch.sc.par t with hYt
    have hnY : ¬ ch.InSub Yt := s186g_notSub_par hsc ht hn
    have hY : ω Yt.castSucc = ω' Yt.castSucc := IH Yt hnY (hsc.dep_lt ht)
    -- the source of the source
    have hPP : Yt ≠ ch.sc.s → ω (ch.sc.par Yt).castSucc = ω' (ch.sc.par Yt).castSucc :=
      fun hYs => IH _ (s186g_notSub_par hsc hYs hnY) ((hsc.dep_lt hYs).trans (hsc.dep_lt ht))
    cases hz : ch.sc.zk t
    · have hoth : ∀ a, a ≠ t.castSucc → ¬ s186gRF RF ch (some Yt.castSucc) (some a) →
          ω a = ω' a := by
        intro a hat ha
        rcases s186g_absent_cases hsc ha with ⟨h1, rfl⟩ | ⟨w, hw, hzw, rfl, h3⟩ |
            ⟨w, hw, hzw, h2, rfl⟩ | ⟨hu, h2, rfl⟩
        · exact hs
        · rcases hsc.uniq ht hw (s186g_cs_inj h3) (hz.trans hzw.symm) with rfl | ⟨h4, -⟩ |
              ⟨h4, -⟩
          · exact absurd rfl hat
          · exact absurd (Or.inl h4) hn
          · exact absurd (Or.inr (Or.inr h4)) hn
        · have e := s186g_cs_inj h2
          subst e
          exact hPP hw
        · have e := s186g_cs_inj h2
          have hc := hsc.zk_none hu
          rcases hsc.uniq ht hsc.c_ne e (hz.trans hc.symm) with rfl | ⟨h4, -⟩ | ⟨h4, -⟩
          · exact absurd (Or.inl rfl) hn
          · exact absurd (Or.inl h4) hn
          · rw [hu] at h4; exact absurd h4 (by simp)
      rw [s186g_key_D hω hG hsc ht hz, s186g_key_D hω' hG' hsc ht hz]
      exact s186g_filter_congr (x := x) (fun a => a ≠ t.castSucc ∧
        ¬ s186gRF RF ch (some (ch.sc.par t).castSucc) (some a)) _ hY
        (fun a ha => hoth a ha.1 ha.2) false
    · have hoth : ∀ a, a ≠ t.castSucc → ¬ s186gRF RF ch (some a) (some Yt.castSucc) →
          ω a = ω' a := by
        intro a hat ha
        rcases s186g_absent_cases hsc ha with ⟨rfl, -⟩ | ⟨w, hw, hzw, h2, rfl⟩ |
            ⟨w, hw, hzw, rfl, h3⟩ | ⟨-, -, h3⟩
        · exact hs
        · have e := s186g_cs_inj h2
          subst e
          exact hPP hw
        · rcases hsc.uniq ht hw (s186g_cs_inj h3) (hz.trans hzw.symm) with rfl | ⟨h4, -⟩ |
              ⟨h4, -⟩
          · exact absurd rfl hat
          · exact absurd (Or.inl h4) hn
          · exact absurd (Or.inr (Or.inr h4)) hn
        · exact absurd h3 (s186g_cs_ne_last _)
      rw [s186g_key_Z hω hG hsc ht hz, s186g_key_Z hω' hG' hsc ht hz]
      exact s186g_filter_congr (x := x) (fun a => a ≠ t.castSucc ∧
        ¬ s186gRF RF ch (some a) (some (ch.sc.par t).castSucc)) _ hY
        (fun a ha => hoth a ha.1 ha.2) true
  refine ⟨part1, ?_⟩
  -- the source set
  have hnY := s186g_notSub_Y hsc
  have hY : ω ch.Y.castSucc = ω' ch.Y.castSucc := part1 _ hnY
  have hPP : ch.Y ≠ ch.sc.s → ω (ch.sc.par ch.Y).castSucc = ω' (ch.sc.par ch.Y).castSucc :=
    fun hYs => part1 _ (s186g_notSub_par hsc hYs hnY)
  have hXmem : ∀ (ω₀ : Fin (m + 1) → Finset (Fin n)), ω₀ ∈ s062Cfg n k → ∀ v,
      v ∈ s186gX ch ω₀ ↔ ∃ a, s186gXi ch a ∧ v ∈ ω₀ a := by
    intro ω₀ _ v
    simp only [s186gX, mem_union, s186gXi]
    constructor
    · rintro ((h | h) | h)
      · exact ⟨_, Or.inl rfl, h⟩
      · exact ⟨_, Or.inr (Or.inl rfl), h⟩
      · exact ⟨_, Or.inr (Or.inr rfl), h⟩
    · rintro ⟨a, rfl | rfl | rfl, h⟩
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
  cases hzc : ch.sc.zk ch.c
  · -- kind `D`
    have hD : ch.sc.HasD ch.Y := ⟨ch.c, hsc.c_ne, rfl, hzc⟩
    have habs : ∀ (ω₀ : Fin (m + 1) → Finset (Fin n)), ω₀ ∈ s062Cfg n k → ∀ a, s186gXi ch a →
        ∀ v ∈ ω₀ a, ¬ s186gRF RF ch (some ch.Y.castSucc) (some a) := by
      intro ω₀ h₀ a ha v hv
      rcases ha with rfl | rfl | rfl
      · simpa [S186gScheme.Y] using hsc.ownD hsc.c_ne hzc
      · cases hu : ch.u with
        | none => rw [s186g_Ri_none hu]; simp [hu]
        | some u₀ =>
          rw [s186g_Ri_some hu]
          obtain ⟨h1, -, h3, h4, -⟩ := hsc.rem_some hu
          have := hsc.ownD h1 (h4.trans hzc)
          rw [h3] at this; simpa [S186gScheme.Y] using this
      · cases hu : ch.u with
        | none => simp [hu]
        | some u₀ => rw [s186g_Q_empty h₀ hQ hu] at hv; exact absurd hv (notMem_empty v)
    have key : ∀ (ω₀ : Fin (m + 1) → Finset (Fin n)), ω₀ ∈ s062Cfg n k →
        s186gG RF ch ω₀ x → s186gX ch ω₀ = univ.filter fun v =>
          (∀ w ∈ ω₀ ch.Y.castSucc, x (if false then (v, w) else (w, v)) = false) ∧
          ∀ a, (¬ s186gXi ch a ∧ ¬ s186gRF RF ch (some ch.Y.castSucc) (some a)) →
            v ∉ ω₀ a := by
      intro ω₀ h₀ hG₀
      ext v
      simp only [mem_filter, mem_univ, true_and, Bool.false_eq_true, ite_false]
      rw [hXmem ω₀ h₀, s186g_D_iff hG₀ hD]
      constructor
      · rintro ⟨a, ha, hv⟩
        refine ⟨⟨a, habs ω₀ h₀ a ha v hv, hv⟩, fun b ⟨hb, _⟩ hvb => hb ?_⟩
        rw [s186g_eq_of_mem h₀ hvb hv]; exact ha
      · rintro ⟨⟨a, ha, hv⟩, hno⟩
        by_cases hx : s186gXi ch a
        · exact ⟨a, hx, hv⟩
        · exact absurd hv (hno a ⟨hx, ha⟩)
    have hoth : ∀ a, ¬ s186gXi ch a → ¬ s186gRF RF ch (some ch.Y.castSucc) (some a) →
        ω a = ω' a := by
      intro a hxa ha
      rcases s186g_absent_cases hsc ha with ⟨h1, rfl⟩ | ⟨w, hw, hzw, rfl, h3⟩ |
          ⟨w, hw, hzw, h2, rfl⟩ | ⟨-, -, rfl⟩
      · exact hs
      · exact absurd (s186g_sibling hsc hw (s186g_cs_inj h3).symm (hzw.trans hzc.symm)) hxa
      · have e := s186g_cs_inj h2
        rw [← e]
        exact hPP (e ▸ hw)
      · exact absurd (Or.inr (Or.inr rfl)) hxa
    rw [key ω hω hG, key ω' hω' hG']
    exact s186g_filter_congr (x := x) (fun a => ¬ s186gXi ch a ∧
      ¬ s186gRF RF ch (some ch.Y.castSucc) (some a)) _ hY
      (fun a ha => hoth a ha.1 ha.2) false
  · -- kind `Z`: the remainder is a leaf and `Q` is empty
    obtain ⟨u₀, hu⟩ : ∃ u₀, ch.u = some u₀ := by
      cases hu : ch.u with
      | none => rw [hsc.zk_none hu] at hzc; exact absurd hzc (by simp)
      | some u₀ => exact ⟨u₀, rfl⟩
    have habs : ∀ (ω₀ : Fin (m + 1) → Finset (Fin n)), ω₀ ∈ s062Cfg n k → ∀ a, s186gXi ch a →
        ∀ v ∈ ω₀ a, ¬ s186gRF RF ch (some a) (some ch.Y.castSucc) := by
      intro ω₀ h₀ a ha v hv
      rcases ha with rfl | rfl | rfl
      · simpa [S186gScheme.Y] using hsc.ownZ hsc.c_ne hzc
      · rw [s186g_Ri_some hu]
        obtain ⟨h1, -, h3, h4, -⟩ := hsc.rem_some hu
        have := hsc.ownZ h1 (h4.trans hzc)
        rw [h3] at this; simpa [S186gScheme.Y] using this
      · rw [s186g_Q_empty h₀ hQ hu] at hv; exact absurd hv (notMem_empty v)
    have key : ∀ (ω₀ : Fin (m + 1) → Finset (Fin n)), ω₀ ∈ s062Cfg n k →
        s186gG RF ch ω₀ x → s186gX ch ω₀ = univ.filter fun v =>
          (∀ w ∈ ω₀ ch.Y.castSucc, x (if true then (v, w) else (w, v)) = false) ∧
          ∀ a, (¬ s186gXi ch a ∧ ¬ s186gRF RF ch (some a) (some ch.Y.castSucc)) →
            v ∉ ω₀ a := by
      intro ω₀ h₀ hG₀
      ext v
      simp only [mem_filter, mem_univ, true_and, ite_true]
      rw [hXmem ω₀ h₀, s186g_Z_iff hG₀]
      constructor
      · rintro ⟨a, ha, hv⟩
        refine ⟨⟨a, habs ω₀ h₀ a ha v hv, hv⟩, fun b ⟨hb, _⟩ hvb => hb ?_⟩
        rw [s186g_eq_of_mem h₀ hvb hv]; exact ha
      · rintro ⟨⟨a, ha, hv⟩, hno⟩
        by_cases hx : s186gXi ch a
        · exact ⟨a, hx, hv⟩
        · exact absurd hv (hno a ⟨hx, ha⟩)
    have hoth : ∀ a, ¬ s186gXi ch a → ¬ s186gRF RF ch (some a) (some ch.Y.castSucc) →
        ω a = ω' a := by
      intro a hxa ha
      rcases s186g_absent_cases hsc ha with ⟨rfl, -⟩ | ⟨w, hw, hzw, h2, rfl⟩ |
          ⟨w, hw, hzw, rfl, h3⟩ | ⟨-, -, h3⟩
      · exact hs
      · have e := s186g_cs_inj h2
        rw [← e]
        exact hPP (e ▸ hw)
      · exact absurd (s186g_sibling hsc hw (s186g_cs_inj h3).symm (hzw.trans hzc.symm)) hxa
      · exact absurd h3 (s186g_cs_ne_last _)
    rw [key ω hω hG, key ω' hω' hG']
    exact s186g_filter_congr (x := x) (fun a => ¬ s186gXi ch a ∧
      ¬ s186gRF RF ch (some a) (some ch.Y.castSucc)) _ hY
      (fun a ha => hoth a ha.1 ha.2) true

/-- The size of the source set. -/
lemma s186g_card_X (hsc : S186gIs RF ch) {ω : Fin (m + 1) → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n k) (hQ : ch.u = none ∨ k (Fin.last m) = 0) :
    (s186gX ch ω).card = k ch.c.castSucc + k (s186gRi ch) := by
  have hd := (s062_mem_cfg.1 hω).2
  have hc := (s062_mem_cfg.1 hω).1
  unfold s186gX
  cases hu : ch.u with
  | none =>
    rw [s186g_Ri_none hu, union_assoc, union_self,
      card_union_of_disjoint (hd _ _ (s186g_cs_ne_last _)), hc, hc]
  | some u₀ =>
    rw [s186g_Ri_some hu, s186g_Q_empty hω hQ hu, union_empty,
      card_union_of_disjoint (hd _ _ (fun e => (hsc.rem_some hu).2.1 (s186g_cs_inj e).symm)),
      hc, hc]

/-- **Uniqueness given the choice**: two good configurations with the same seed and the same
chosen set are equal. -/
theorem s186g_uniq (hsc : S186gIs RF ch) {ω ω' : Fin (m + 1) → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n k) (hω' : ω' ∈ s062Cfg n k) (hQ : ch.u = none ∨ k (Fin.last m) = 0)
    {x : Fin n × Fin n → Bool} (hG : s186gG RF ch ω x) (hG' : s186gG RF ch ω' x)
    (hs : ω ch.sc.s.castSucc = ω' ch.sc.s.castSucc)
    (hc : ω ch.c.castSucc = ω' ch.c.castSucc) : ω = ω' := by
  classical
  obtain ⟨h1, hX⟩ := s186g_det hsc hω hω' hQ hG hG' hs
  have hYY : ω ch.Y.castSucc = ω' ch.Y.castSucc := h1 _ (s186g_notSub_Y hsc)
  have hpc : ch.sc.par ch.c ≠ ch.c := s186g_par_ne_self hsc hsc.c_ne
  -- the children of `c`
  have hch : ∀ t, ch.ChildC t → ω t.castSucc = ω' t.castSucc := by
    rintro t ⟨ht, hpt⟩
    cases hz : ch.sc.zk t
    · have hoth : ∀ a, a ≠ t.castSucc ∧
          ¬ s186gRF RF ch (some (ch.sc.par t).castSucc) (some a) → ω a = ω' a := by
        rintro a ⟨hat, ha⟩
        rw [hpt] at ha
        rcases s186g_absent_cases hsc ha with ⟨h2, -⟩ | ⟨w, hw, hzw, rfl, h3⟩ |
            ⟨w, hw, hzw, h2, rfl⟩ | ⟨-, h2, -⟩
        · exact absurd (s186g_cs_inj h2) hsc.c_ne
        · have hpw : ch.sc.par w = ch.c := (s186g_cs_inj h3).symm
          rcases hsc.uniq ht hw (hpt.trans hpw.symm) (hz.trans hzw.symm) with rfl | ⟨h4, -⟩ |
              ⟨-, h4⟩
          · exact absurd rfl hat
          · rw [h4] at hpt; exact absurd hpt hpc
          · rw [h4] at hpw; exact absurd hpw hpc
        · rw [← s186g_cs_inj h2]; exact hYY
        · exact absurd (s186g_cs_inj h2).symm hsc.Y_ne_c
      rw [s186g_key_D hω hG hsc ht hz, s186g_key_D hω' hG' hsc ht hz]
      exact s186g_filter_congr (x := x) (fun a => a ≠ t.castSucc ∧
        ¬ s186gRF RF ch (some (ch.sc.par t).castSucc) (some a)) _ (by rw [hpt]; exact hc)
        hoth false
    · have hoth : ∀ a, a ≠ t.castSucc ∧
          ¬ s186gRF RF ch (some a) (some (ch.sc.par t).castSucc) → ω a = ω' a := by
        rintro a ⟨hat, ha⟩
        rw [hpt] at ha
        rcases s186g_absent_cases hsc ha with ⟨-, h2⟩ | ⟨w, hw, hzw, h2, rfl⟩ |
            ⟨w, hw, hzw, rfl, h3⟩ | ⟨-, -, h3⟩
        · exact absurd (s186g_cs_inj h2) hsc.c_ne
        · rw [← s186g_cs_inj h2]; exact hYY
        · have hpw : ch.sc.par w = ch.c := (s186g_cs_inj h3).symm
          rcases hsc.uniq ht hw (hpt.trans hpw.symm) (hz.trans hzw.symm) with rfl | ⟨h4, -⟩ |
              ⟨-, h4⟩
          · exact absurd rfl hat
          · rw [h4] at hpt; exact absurd hpt hpc
          · rw [h4] at hpw; exact absurd hpw hpc
        · exact absurd h3 (s186g_cs_ne_last _)
      rw [s186g_key_Z hω hG hsc ht hz, s186g_key_Z hω' hG' hsc ht hz]
      exact s186g_filter_congr (x := x) (fun a => a ≠ t.castSucc ∧
        ¬ s186gRF RF ch (some a) (some (ch.sc.par t).castSucc)) _ (by rw [hpt]; exact hc)
        hoth true
  -- the remainder
  have hrem : ∀ (ω₀ : Fin (m + 1) → Finset (Fin n)), ω₀ ∈ s062Cfg n k →
      ω₀ (s186gRi ch) = s186gX ch ω₀ \ ω₀ ch.c.castSucc := by
    intro ω₀ h₀
    have hd := (s062_mem_cfg.1 h₀).2
    unfold s186gX
    cases hu : ch.u with
    | none =>
      rw [s186g_Ri_none hu, union_assoc, union_self, union_sdiff_left,
        sdiff_eq_self_of_disjoint (hd _ _ (s186g_cs_ne_last _)).symm]
    | some u₀ =>
      rw [s186g_Ri_some hu, s186g_Q_empty h₀ hQ hu, union_empty, union_sdiff_left,
        sdiff_eq_self_of_disjoint
          (hd _ _ (fun e => (hsc.rem_some hu).2.1 (s186g_cs_inj e).symm)).symm]
  have hR : ω (s186gRi ch) = ω' (s186gRi ch) := by rw [hrem ω hω, hrem ω' hω', hX, hc]
  funext a
  rcases s186g_cases a with ⟨t, rfl⟩ | rfl
  · by_cases ht : ch.InSub t
    · rcases ht with rfl | h | h
      · exact hc
      · exact hch t h
      · rw [← s186g_Ri_some h]; exact hR
    · exact h1 t ht
  · cases hu : ch.u with
    | none => rw [← s186g_Ri_none hu]; exact hR
    | some u₀ => rw [s186g_Q_empty hω hQ hu, s186g_Q_empty hω' hQ hu]

/-- **The multiplicity bound (1)**: at most `C(b, k_c)` good configurations have a given seed,
`b = k_c + k_{rem}` the size of the source set. -/
theorem s186g_mult (hsc : S186gIs RF ch) (hQ : ch.u = none ∨ k (Fin.last m) = 0)
    (S : Finset (Fin n)) (x : Fin n × Fin n → Bool) (T : Finset (Fin (m + 1) → Finset (Fin n)))
    (hT : T ⊆ s062Cfg n k) (hTS : ∀ ω ∈ T, ω ch.sc.s.castSucc = S ∧ s186gG RF ch ω x) :
    T.card ≤ (k ch.c.castSucc + k (s186gRi ch)).choose (k ch.c.castSucc) := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | ⟨ω₀, hω₀⟩
  · simp
  calc T.card ≤ (powersetCard (k ch.c.castSucc) (s186gX ch ω₀)).card := by
        refine card_le_card_of_injOn (fun ω => ω ch.c.castSucc) (fun ω hω => ?_)
          fun ω hω ω' hω' he => ?_
        · have e := (s186g_det hsc (hT hω) (hT hω₀) hQ (hTS ω hω).2 (hTS ω₀ hω₀).2
            ((hTS ω hω).1.trans (hTS ω₀ hω₀).1.symm)).2
          rw [mem_coe, mem_powersetCard, ← e]
          refine ⟨fun v hv => ?_, (s062_mem_cfg.1 (hT hω)).1 _⟩
          unfold s186gX; exact mem_union_left _ (mem_union_left _ hv)
        · exact s186g_uniq hsc (hT hω) (hT hω') hQ (hTS ω hω).2 (hTS ω' hω').2
            ((hTS ω hω).1.trans (hTS ω' hω').1.symm) he
    _ = _ := by rw [card_powersetCard, s186g_card_X hsc (hT hω₀) hQ]

end det

/-! ## The partition (Lemma A(b)) -/

/-- **Lemma A(b)**: a good configuration with nonempty clusters gives a partition (`Q` goes to
the central cluster), when every point has a successor outside the configuration and some point
lies outside it. -/
theorem s186g_mapsOnto [DecidableRel RF] (hsc : S186gIs RF ch) {k : Fin (m + 1) → ℕ}
    {ω : Fin (m + 1) → Finset (Fin n)} (hω : ω ∈ s062Cfg n k) {x : Fin n × Fin n → Bool}
    (hG : s186gG RF ch ω x) (hne : ∀ t : Fin m, (ω t.castSucc).Nonempty)
    (hA : ∃ v, v ∉ s062U ω) (hout : ∀ u, ∃ v ∉ s062U ω, x (u, v) = true) :
    Modal.MapsOnto (fun u v : Fin n => x (u, v) = true) RF := by
  classical
  set X : Fin m → Finset (Fin n) := fun t => ω t.castSucc with hXdef
  have hd := (s062_mem_cfg.1 hω).2
  have hX : ∀ i j, i ≠ j → Disjoint (X i) (X j) := fun i j hij =>
    hd _ _ (fun e => hij (s186g_cs_inj e))
  have hnone : ∀ v, v ∉ s062U ω → s059toF X v = none := fun v hv =>
    s059toF_none fun i hi => hv (s062_sub_U ω _ hi)
  refine s059_mapsOnto_toF RF x X hX hne ?_ ?_ ?_
  · obtain ⟨v, hv⟩ := hA
    exact ⟨v, fun i hi => hv (s062_sub_U ω _ hi)⟩
  · intro u v h
    rcases hu : s059toF X u with _ | a
    · rw [hu] at h; exact absurd (hsc.central _).1 h
    rcases hv : s059toF X v with _ | b
    · rw [hv] at h; exact absurd (hsc.central _).2 h
    rw [hu, hv] at h
    exact s186g_neg hG (s184_mem_A.2 ⟨a.castSucc, b.castSucc, by simpa using h,
      (s059toF_eq_some hX u a).1 hu, (s059toF_eq_some hX v b).1 hv⟩)
  · intro u t ht
    rcases t with _ | c'
    · obtain ⟨v, hv, hx⟩ := hout u
      exact ⟨v, hnone v hv, hx⟩
    · have hu : u ∉ s186gNin RF ch ω c' := by
        rw [s186g_mem_Nin]
        rintro ⟨a, ha, hua⟩
        rcases s186g_cases a with ⟨a', rfl⟩ | rfl
        · rw [s059toF_some hX (show u ∈ X a' from hua)] at ht
          exact ha (by simpa using ht)
        · exact ha (s186g_rf_Q _)
      obtain ⟨w, hw, hx⟩ := s186g_R2 hG c' u hu
      exact ⟨w, s059toF_some hX hw, hx⟩

end Modal.GenSM
