import Maths.Random.S187DDefs

/-!
# S187D, part 2: what a seed determines, with the tiny cluster (Lemma A for `G⁺`)

The proof of `s186g_det`, `s186g_uniq` uses of a good configuration only the description of the
points without an arrow into `P_a` (`a` with a `Z`-child) and without an arrow from `P_a` (`a`
with a `D`-child); `S187dKeys` collects these. `s187d_detK`, `s187d_uniqK` are those proofs
(copied, with `S187dKeys` for `s186gG`). For `G⁺` the keys hold on the old clusters
(`s187d_keys`) when `Y` (the source of `t`) has no `Z`-child; and `P_t` is then determined like a
`Z`-child of `Y` (`s187d_det`, if `Y` is outside the subtree of the choice):
`P_t = {v : no arrow into P_Y} \ ⋃_{b ↛ Y} P_b`. Hence `s187d_uniq` and the multiplicity bound
`s187d_mult` (at most `C(b, k_c)` good configurations with a given seed), as in Theorem 186.
-/

namespace Modal.GenSM

open Finset Modal.Random Modal.S045

variable {m n : ℕ}
variable {RF : Option (Fin m) → Option (Fin m) → Prop} {ch : S186gScheme m}

/-- The description of the points without an arrow into, or from, a cluster. -/
def S187dKeys (RF : Option (Fin m) → Option (Fin m) → Prop) (ch : S186gScheme m)
    (ω : Fin (m + 1) → Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  (∀ a, ch.sc.HasD a → ∀ u, (∀ v ∈ ω a.castSucc, x (v, u) = false) ↔
      ∃ b, ¬ s186gRF RF ch (some a.castSucc) (some b) ∧ u ∈ ω b) ∧
    (∀ a, ch.sc.HasZ a → ∀ u, (∀ v ∈ ω a.castSucc, x (u, v) = false) ↔
      ∃ b, ¬ s186gRF RF ch (some b) (some a.castSucc) ∧ u ∈ ω b)

section det

variable [DecidableRel RF]

variable {k : Fin (m + 1) → ℕ}

/-- The `D`-child `t` of `Y_t` (unique of its kind): its cluster from the others. -/
lemma s187d_key_D {ω : Fin (m + 1) → Finset (Fin n)} (hω : ω ∈ s062Cfg n k)
    {x : Fin n × Fin n → Bool} (hG : S187dKeys RF ch ω x) (hsc : S186gIs RF ch) {t : Fin m}
    (ht : t ≠ ch.sc.s) (hz : ch.sc.zk t = false) :
    ω t.castSucc = univ.filter fun v =>
      (∀ w ∈ ω (ch.sc.par t).castSucc, x (if false then (v, w) else (w, v)) = false) ∧
      ∀ a, (a ≠ t.castSucc ∧ ¬ s186gRF RF ch (some (ch.sc.par t).castSucc) (some a)) →
        v ∉ ω a := by
  have hD : ch.sc.HasD (ch.sc.par t) := ⟨t, ht, rfl, hz⟩
  ext v
  simp only [mem_filter, mem_univ, true_and, Bool.false_eq_true, ite_false]
  rw [hG.1 _ hD]
  constructor
  · intro hv
    refine ⟨⟨t.castSucc, by simpa using hsc.ownD ht hz, hv⟩, fun a ⟨hat, _⟩ ha => hat ?_⟩
    exact s186g_eq_of_mem hω ha hv
  · rintro ⟨⟨a, ha, hv⟩, hno⟩
    by_cases hat : a = t.castSucc
    · exact hat ▸ hv
    · exact absurd hv (hno a ⟨hat, ha⟩)

/-- The `Z`-child `t` of `Y_t`. -/
lemma s187d_key_Z {ω : Fin (m + 1) → Finset (Fin n)} (hω : ω ∈ s062Cfg n k)
    {x : Fin n × Fin n → Bool} (hG : S187dKeys RF ch ω x) (hsc : S186gIs RF ch) {t : Fin m}
    (ht : t ≠ ch.sc.s) (hz : ch.sc.zk t = true) :
    ω t.castSucc = univ.filter fun v =>
      (∀ w ∈ ω (ch.sc.par t).castSucc, x (if true then (v, w) else (w, v)) = false) ∧
      ∀ a, (a ≠ t.castSucc ∧ ¬ s186gRF RF ch (some a) (some (ch.sc.par t).castSucc)) →
        v ∉ ω a := by
  ext v
  simp only [mem_filter, mem_univ, true_and, ite_true]
  rw [hG.2 _ ⟨t, ht, rfl, hz⟩]
  constructor
  · intro hv
    refine ⟨⟨t.castSucc, by simpa using hsc.ownZ ht hz, hv⟩, fun a ⟨hat, _⟩ ha => hat ?_⟩
    exact s186g_eq_of_mem hω ha hv
  · rintro ⟨⟨a, ha, hv⟩, hno⟩
    by_cases hat : a = t.castSucc
    · exact hat ▸ hv
    · exact absurd hv (hno a ⟨hat, ha⟩)

/-- **Lemma A(a), the determined part**: outside the subtree of the choice the clusters agree,
and so does the source set `X`. -/
theorem s187d_detK (hsc : S186gIs RF ch) {ω ω' : Fin (m + 1) → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n k) (hω' : ω' ∈ s062Cfg n k) (hQ : ch.u = none ∨ k (Fin.last m) = 0)
    {x : Fin n × Fin n → Bool} (hG : S187dKeys RF ch ω x) (hG' : S187dKeys RF ch ω' x)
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
      rw [s187d_key_D hω hG hsc ht hz, s187d_key_D hω' hG' hsc ht hz]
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
      rw [s187d_key_Z hω hG hsc ht hz, s187d_key_Z hω' hG' hsc ht hz]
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
        S187dKeys RF ch ω₀ x → s186gX ch ω₀ = univ.filter fun v =>
          (∀ w ∈ ω₀ ch.Y.castSucc, x (if false then (v, w) else (w, v)) = false) ∧
          ∀ a, (¬ s186gXi ch a ∧ ¬ s186gRF RF ch (some ch.Y.castSucc) (some a)) →
            v ∉ ω₀ a := by
      intro ω₀ h₀ hG₀
      ext v
      simp only [mem_filter, mem_univ, true_and, Bool.false_eq_true, ite_false]
      rw [hXmem ω₀ h₀, hG₀.1 _ hD]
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
        S187dKeys RF ch ω₀ x → s186gX ch ω₀ = univ.filter fun v =>
          (∀ w ∈ ω₀ ch.Y.castSucc, x (if true then (v, w) else (w, v)) = false) ∧
          ∀ a, (¬ s186gXi ch a ∧ ¬ s186gRF RF ch (some a) (some ch.Y.castSucc)) →
            v ∉ ω₀ a := by
      intro ω₀ h₀ hG₀
      ext v
      simp only [mem_filter, mem_univ, true_and, ite_true]
      rw [hXmem ω₀ h₀, hG₀.2 ch.Y ⟨ch.c, hsc.c_ne, rfl, hzc⟩]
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

/-- **Uniqueness given the choice**: two good configurations with the same seed and the same
chosen set are equal. -/
theorem s187d_uniqK (hsc : S186gIs RF ch) {ω ω' : Fin (m + 1) → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n k) (hω' : ω' ∈ s062Cfg n k) (hQ : ch.u = none ∨ k (Fin.last m) = 0)
    {x : Fin n × Fin n → Bool} (hG : S187dKeys RF ch ω x) (hG' : S187dKeys RF ch ω' x)
    (hs : ω ch.sc.s.castSucc = ω' ch.sc.s.castSucc)
    (hc : ω ch.c.castSucc = ω' ch.c.castSucc) : ω = ω' := by
  classical
  obtain ⟨h1, hX⟩ := s187d_detK hsc hω hω' hQ hG hG' hs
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
      rw [s187d_key_D hω hG hsc ht hz, s187d_key_D hω' hG' hsc ht hz]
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
      rw [s187d_key_Z hω hG hsc ht hz, s187d_key_Z hω' hG' hsc ht hz]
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

end det

/-! ## The tiny cluster -/

section plus

variable [DecidableRel RF] {Y : Fin m} {lp : Bool} {k : Fin (m + 1 + 1) → ℕ}

/-- **The keys hold for `G⁺`** on the old clusters, when `Y` has no `Z`-child. -/
lemma s187d_keys (hYZ : ¬ ch.sc.HasZ Y) {ω : Fin (m + 1 + 1) → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n k) {x : Fin n × Fin n → Bool} (hG : s187dG RF ch Y lp ω x) :
    S187dKeys RF ch (s187cRes ω) x := by
  refine ⟨fun a ha u => s187d_D_iff hω hG ha u, fun a ha u => ?_⟩
  refine (s187d_Z_iff hω hG a u).trans ?_
  constructor
  · rintro (h | ⟨rfl, -⟩)
    · exact h
    · exact absurd ha hYZ
  · exact Or.inl

omit [DecidableRel RF] in
/-- The clusters `b ↛ Y` are outside the subtree of the choice. -/
lemma s187d_into_Y (hsc : S186gIs RF ch) (hYn : ¬ ch.InSub Y) (hYZ : ¬ ch.sc.HasZ Y)
    {b : Fin (m + 1)} (hb : ¬ s186gRF RF ch (some b) (some Y.castSucc)) :
    ∃ w, b = w.castSucc ∧ ¬ ch.InSub w := by
  rcases s186g_absent_cases hsc hb with ⟨rfl, -⟩ | ⟨w, hw, hzw, h2, rfl⟩ |
      ⟨w, hw, hzw, rfl, h3⟩ | ⟨-, -, h3⟩
  · exact ⟨_, rfl, s186g_notSub_s hsc⟩
  · have e := s186g_cs_inj h2
    subst e
    exact ⟨_, rfl, s186g_notSub_par hsc hw hYn⟩
  · exact absurd ⟨w, hw, (s186g_cs_inj h3).symm, hzw⟩ hYZ
  · exact absurd h3 (s186g_cs_ne_last _)

/-- `P_t` from the other clusters. -/
lemma s187d_key_P {ω : Fin (m + 1 + 1) → Finset (Fin n)} (hω : ω ∈ s062Cfg n k)
    {x : Fin n × Fin n → Bool} (hG : s187dG RF ch Y lp ω x) :
    s187dP ω = univ.filter fun v =>
      (∀ w ∈ s187cRes ω Y.castSucc, x (if true then (v, w) else (w, v)) = false) ∧
      ∀ b, ¬ s186gRF RF ch (some b) (some Y.castSucc) → v ∉ s187cRes ω b := by
  ext v
  simp only [mem_filter, mem_univ, true_and, ite_true]
  have hZ := s187d_Z_iff hω hG Y v
  constructor
  · intro hv
    refine ⟨hZ.2 (Or.inr ⟨rfl, hv⟩), fun b _ hb => ?_⟩
    exact Finset.disjoint_left.1 (s187d_P_disj hω) (s062_sub_U _ b hb) hv
  · rintro ⟨h1, h2⟩
    rcases hZ.1 h1 with ⟨b, hb, hvb⟩ | ⟨-, hv⟩
    · exact absurd hvb (h2 b hb)
    · exact hv

/-- **Lemma A(a) with the tiny cluster**: outside the subtree the old clusters agree, so do the
source set and `P_t`. -/
theorem s187d_det (hsc : S186gIs RF ch) (hYn : ¬ ch.InSub Y) (hYZ : ¬ ch.sc.HasZ Y)
    {ω ω' : Fin (m + 1 + 1) → Finset (Fin n)} (hω : ω ∈ s062Cfg n k) (hω' : ω' ∈ s062Cfg n k)
    (hQ : ch.u = none ∨ k (Fin.last m).castSucc = 0) {x : Fin n × Fin n → Bool}
    (hG : s187dG RF ch Y lp ω x) (hG' : s187dG RF ch Y lp ω' x)
    (hs : ω ch.sc.s.castSucc.castSucc = ω' ch.sc.s.castSucc.castSucc) :
    (∀ t, ¬ ch.InSub t → ω t.castSucc.castSucc = ω' t.castSucc.castSucc) ∧
      s186gX ch (s187cRes ω) = s186gX ch (s187cRes ω') ∧ s187dP ω = s187dP ω' := by
  obtain ⟨h1, hX⟩ := s187d_detK hsc (s187c_res_mem hω) (s187c_res_mem hω') hQ
    (s187d_keys hYZ hω hG) (s187d_keys hYZ hω' hG') hs
  refine ⟨h1, hX, ?_⟩
  rw [s187d_key_P hω hG, s187d_key_P hω' hG']
  exact s186g_filter_congr (x := x) (fun b => ¬ s186gRF RF ch (some b) (some Y.castSucc)) _
    (h1 Y hYn) (fun b hb => by
      obtain ⟨w, rfl, hw⟩ := s187d_into_Y hsc hYn hYZ hb
      exact h1 w hw) true

/-- **Uniqueness given the choice, with the tiny cluster.** -/
theorem s187d_uniq (hsc : S186gIs RF ch) (hYn : ¬ ch.InSub Y) (hYZ : ¬ ch.sc.HasZ Y)
    {ω ω' : Fin (m + 1 + 1) → Finset (Fin n)} (hω : ω ∈ s062Cfg n k) (hω' : ω' ∈ s062Cfg n k)
    (hQ : ch.u = none ∨ k (Fin.last m).castSucc = 0) {x : Fin n × Fin n → Bool}
    (hG : s187dG RF ch Y lp ω x) (hG' : s187dG RF ch Y lp ω' x)
    (hs : ω ch.sc.s.castSucc.castSucc = ω' ch.sc.s.castSucc.castSucc)
    (hc : ω ch.c.castSucc.castSucc = ω' ch.c.castSucc.castSucc) : ω = ω' := by
  have hP := (s187d_det hsc hYn hYZ hω hω' hQ hG hG' hs).2.2
  have hr := s187d_uniqK hsc (s187c_res_mem hω) (s187c_res_mem hω') hQ
    (s187d_keys hYZ hω hG) (s187d_keys hYZ hω' hG') hs hc
  funext a
  induction a using Fin.lastCases with
  | last => exact hP
  | cast a => exact congrFun hr a

/-- **The multiplicity bound (1) with the tiny cluster.** -/
theorem s187d_mult (hsc : S186gIs RF ch) (hYn : ¬ ch.InSub Y) (hYZ : ¬ ch.sc.HasZ Y)
    (hQ : ch.u = none ∨ k (Fin.last m).castSucc = 0)
    (S : Finset (Fin n)) (x : Fin n × Fin n → Bool)
    (T : Finset (Fin (m + 1 + 1) → Finset (Fin n))) (hT : T ⊆ s062Cfg n k)
    (hTS : ∀ ω ∈ T, ω ch.sc.s.castSucc.castSucc = S ∧ s187dG RF ch Y lp ω x) :
    T.card ≤ (k ch.c.castSucc.castSucc + k (s186gRi ch).castSucc).choose
      (k ch.c.castSucc.castSucc) := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | ⟨ω₀, hω₀⟩
  · simp
  calc T.card ≤ (powersetCard (k ch.c.castSucc.castSucc)
        (s186gX ch (s187cRes ω₀))).card := by
        refine card_le_card_of_injOn (fun ω => ω ch.c.castSucc.castSucc) (fun ω hω => ?_)
          fun ω hω ω' hω' he => ?_
        · have e := (s187d_det hsc hYn hYZ (hT hω) (hT hω₀) hQ (hTS ω hω).2 (hTS ω₀ hω₀).2
            ((hTS ω hω).1.trans (hTS ω₀ hω₀).1.symm)).2.1
          rw [mem_coe, mem_powersetCard, ← e]
          refine ⟨fun v hv => ?_, (s062_mem_cfg.1 (hT hω)).1 _⟩
          unfold s186gX; exact mem_union_left _ (mem_union_left _ hv)
        · exact s187d_uniq hsc hYn hYZ (hT hω) (hT hω') hQ (hTS ω hω).2 (hTS ω' hω').2
            ((hTS ω hω).1.trans (hTS ω' hω').1.symm) he
    _ = _ := by
        rw [card_powersetCard, s186g_card_X hsc (s187c_res_mem (hT hω₀)) hQ]

end plus

end Modal.GenSM
