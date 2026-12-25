import Maths.Statements.S197
import Maths.Random.PathStages

/-!
# S198 (monograph Proposition 10.39, `prop:simple-upper-first`): a first upper bound for the
simple frames; the congruences of a simple frame with one more arrow

Notation as in `Maths/Statements/S197.lean` (`S225Simple`, `s197Proper`, `s197Add`, `s197XV`).
`ℱ` is simple with central point `x`, `z` its point without arrows to non-central points, and
`C = {u ∈ V ∖ {z} : u ↛ z}`.

**Proposition 198.**
(a) `S198a_C`: `C ≠ ∅` (`k ≥ 2`). `S198a_miss`: if `k ≥ 3`, some `y ∈ V ∖ {z}` misses `C`.
(b) `S198b`: for `k ≥ 3` the number `S_k` of labelled simple frames with `k` non-central points
  satisfies `S_k ≤ k(k-1)(3/4)^{k-1} 2^{k(k-1)}`. Labelled frames are the maps
  `e : Fin k × Fin k → Bool` (the arrows among the non-central points, loops included), the frame
  `s198Frame e` on `Option (Fin k)` with the central point `none`; `S_k = s198S k`.
(c) For `t ∈ V ∖ {z}` and `𝒢 = ℱ + (z → t)`:
  * `S198c_sink`: `𝒢` has a sink iff `t` has a loop and every non-central point other than `z`
    and `t` has an arrow to `t`; `S198c_sink_t`: the sink is then `t`.
  * `S198c_xV`: the division `{x}`, `V` is a proper congruence of `𝒢`, so `𝒢` is not simple.
  * `S198c_kinds`: every proper congruence `θ` of `𝒢` (`A` the block of `x`, `B` that of `z`) is of
    kind I (`B = A`: exactly one non-central block, the block of `t`; every point of `A` sees it;
    either every point of it sees it and the quotient is complete, or none does, `t` has no loop,
    and the quotient is `K₂`: `[a] → [b]` iff `a` or `b` is the block of `x`), kind II (`B ≠ A`,
    `t ∈ B`: every point of `B` sees `B` and has arrows into the blocks of `x` and `z` only) or
    kind III (`B ≠ A`, `t` in a non-central block `T ≠ B`: `B` has a second point, every point of
    `B` sees `T` and has arrows into the blocks of `x` and `t` only). The kinds are told apart by
    `θ z x`, `θ z t`, so exactly one applies.
  * `S198c_axiom`: if `𝒢` has no sink, it is an axiom frame for `p` iff no quotient by a proper
    congruence is absent (`0 < p < 1`, `W` finite).

**Not formalised.** The example `K₅` for `k = 2` after (a); the rewriting of the bound in (b) as
`(4/3) k(k-1) 2^{k²-(3-log 3)k}` (an identity of real numbers). That `K₂` is absent is Theorem 3
and is not restated here.

**Proof.** The book's. In (b) the count is done with the probability `pr` at `p = 1/2` of
`Maths/Random/Indep.lean`: the event "row `z` empty and `y` misses `C`" has probability
`2^{-k} (3/4)^{k-1}` by independence (`pr_and`, `pr_forall_finset`), and the union bound over the
`k(k-1)` pairs `(z, y)`; `pr` at `1/2` is the count divided by `2^{k²}` (`s198_pr_half`).

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Modal.Random Modal.S225

variable {W : Type*}

/-! ## (a) -/

section partA

variable {R : W → W → Prop} {x z : W}

/-- **Proposition 198(a)**, first part: `C ≠ ∅`. -/
theorem S198a_C (hx : IsCentral R x) (hs : S225Simple R x) (hzx : z ≠ x)
    (hz : ∀ y, y ≠ x → ¬ R z y) (hk : ∃ y, y ≠ x ∧ y ≠ z) : ∃ u, u ≠ x ∧ u ≠ z ∧ ¬ R u z := by
  by_contra hno
  push Not at hno
  refine s197_not_proper hs (s := s197XV z) ?_ ⟨fun h => ?_, fun h => ?_⟩
  · intro u u' v huu' huv
    simp only [s197XV_iff] at huu' ⊢
    by_cases hv : v = z
    · subst hv
      have huz : u ≠ v := fun h => hz v hzx (h ▸ huv)
      have hu'z : u' ≠ v := fun h => huz (huu'.2 h)
      refine ⟨v, ?_, Iff.rfl⟩
      by_cases hu'x : u' = x
      · exact hu'x ▸ (hx.2 v).1
      · exact hno u' hu'x hu'z
    · exact ⟨x, (hx.2 u').2, ⟨fun h => absurd h hv, fun h => absurd h.symm hzx⟩⟩
  · exact hzx ((h x z).2 rfl).symm
  · obtain ⟨y, hyx, hyz⟩ := hk
    exact hyx (h y x ⟨fun h => absurd h hyz, fun h => absurd h.symm hzx⟩)

/-- **Proposition 198(a)**, second part: for `k ≥ 3` some `y ∈ V ∖ {z}` misses `C`. -/
theorem S198a_miss (hx : IsCentral R x) (hs : S225Simple R x) (hzx : z ≠ x)
    (hz : ∀ y, y ≠ x → ¬ R z y)
    (hk : ∃ y1 y2, y1 ≠ x ∧ y2 ≠ x ∧ y1 ≠ z ∧ y2 ≠ z ∧ y1 ≠ y2) :
    ∃ y, y ≠ x ∧ y ≠ z ∧ ∀ u, u ≠ x → u ≠ z → ¬ R u z → ¬ R y u := by
  classical
  by_contra hno
  push Not at hno
  -- blocks: 0 = `{x} ∪ A₀`, 1 = `{z}`, 2 = `C`
  let f : W → ℕ := fun u => if u = z then 1 else if u = x ∨ R u z then 0 else 2
  have f0 : ∀ u, f u = 0 ↔ u ≠ z ∧ (u = x ∨ R u z) := fun u => by
    simp only [f]; split_ifs <;> simp_all
  have f1 : ∀ u, f u = 1 ↔ u = z := fun u => by
    simp only [f]; split_ifs <;> simp_all
  have f2 : ∀ u, f u = 2 ↔ u ≠ z ∧ u ≠ x ∧ ¬ R u z := fun u => by
    simp only [f]; split_ifs <;> (simp_all; try tauto)
  have fall : ∀ u, f u = 0 ∨ f u = 1 ∨ f u = 2 := fun u => by
    simp only [f]; split_ifs <;> simp
  have hfx : f x = 0 := (f0 x).2 ⟨hzx.symm, Or.inl rfl⟩
  refine s197_not_proper hs (s := s197Div f) ?_ ⟨fun h => ?_, fun h => ?_⟩
  · intro u u' v huu' huv
    simp only [s197Div_iff] at huu' ⊢
    rcases fall v with hv | hv | hv
    · exact ⟨x, (hx.2 u').2, hv.trans hfx.symm⟩
    · have hvz := (f1 v).1 hv
      subst hvz
      have huz : u ≠ v := fun h => hz v hzx (h ▸ huv)
      have hu0 : f u = 0 := (f0 u).2 ⟨huz, Or.inr huv⟩
      obtain ⟨_, hu'⟩ := (f0 u').1 (huu' ▸ hu0)
      rcases hu' with rfl | hu'
      · exact ⟨v, (hx.2 v).1, rfl⟩
      · exact ⟨v, hu', rfl⟩
    · have hu'z : u' ≠ z := fun h => by
        rw [h, (f1 z).2 rfl] at huu'
        have huz := (f1 u).1 huu'
        subst huz
        have hvx : v = x := by
          by_contra hvx; exact hz v hvx huv
        rw [hvx, hfx] at hv; exact absurd hv (by norm_num)
      by_cases hu'x : u' = x
      · subst hu'x
        exact ⟨v, (hx.2 v).1, rfl⟩
      obtain ⟨c, hcx, hcz, hcR, hR⟩ := hno u' hu'x hu'z
      exact ⟨c, hR, hv.trans ((f2 c).2 ⟨hcz, hcx, hcR⟩).symm⟩
  · have : f z = f x := h z x
    rw [hfx, (f1 z).2 rfl] at this
    exact absurd this (by norm_num)
  · obtain ⟨y1, y2, h1x, h2x, h1z, h2z, h12⟩ := hk
    rcases fall y1 with hy1 | hy1 | hy1
    · exact h1x (h y1 x (hy1.trans hfx.symm))
    · exact h1z ((f1 y1).1 hy1)
    rcases fall y2 with hy2 | hy2 | hy2
    · exact h2x (h y2 x (hy2.trans hfx.symm))
    · exact h2z ((f1 y2).1 hy2)
    · exact h12 (h y1 y2 (hy1.trans hy2.symm))

end partA

/-! ## (c) -/

section partC

variable {R : W → W → Prop} {x z t : W}

/-- **Proposition 198(c)**, sinks: `𝒢` has a sink iff `t` has a loop and every non-central point
other than `z` and `t` has an arrow to `t`. -/
theorem S198c_sink (hs : S225Simple R x) (htx : t ≠ x) (htz : t ≠ z) :
    (∃ s, s ≠ x ∧ ∀ y, y ≠ x → s197Add R z t y s) ↔
      (R t t ∧ ∀ y, y ≠ x → y ≠ z → y ≠ t → R y t) := by
  constructor
  · rintro ⟨s, hsx, hs'⟩
    by_cases hst : s = t
    · subst hst
      refine ⟨(s197Add_of_ne htz).1 (hs' s htx), fun y hy hyz _ => ?_⟩
      exact (s197Add_of_ne hyz).1 (hs' y hy)
    · obtain ⟨y', hy', hn⟩ := s197_sink_t (z := z) hs hsx hst
      exact absurd (hs' y' hy') hn
  · rintro ⟨hloop, hall⟩
    refine ⟨t, htx, fun y hy => ?_⟩
    by_cases hyz : y = z
    · exact Or.inr ⟨hyz, rfl⟩
    by_cases hyt : y = t
    · exact Or.inl (hyt ▸ hloop)
    exact Or.inl (hall y hy hyz hyt)

/-- **Proposition 198(c)**: the sink, if any, is `t`. -/
theorem S198c_sink_t (hs : S225Simple R x) {s : W} (hsx : s ≠ x)
    (hsink : ∀ y, y ≠ x → s197Add R z t y s) : s = t := by
  by_contra hst
  obtain ⟨y', hy', hn⟩ := s197_sink_t (z := z) hs hsx hst
  exact hn (hsink y' hy')

/-- **Proposition 198(c)**: `{x}`, `V` is a proper congruence of `𝒢`, and `𝒢` is not simple. -/
theorem S198c_xV (hx : IsCentral R x) (hs : S225Simple R x) (hzx : z ≠ x)
    (hz : ∀ y, y ≠ x → ¬ R z y) (htx : t ≠ x) (htz : t ≠ z) :
    IsCongruence (s197Add R z t) (s197XV x) ∧ s197Proper (s197XV x) ∧
      ¬ S225Simple (s197Add R z t) x := by
  obtain ⟨h1, h2⟩ := s197_xV hx hs hzx htz hz htx
  exact ⟨h1, h2, fun h => s197_not_proper h h1 h2⟩

/-- **Proposition 198(c)**, the three kinds of proper congruences of `𝒢`. -/
theorem S198c_kinds (hx : IsCentral R x) (hs : S225Simple R x) (hz : ∀ y, y ≠ x → ¬ R z y)
    (s : Setoid W) (hc : IsCongruence (s197Add R z t) s) (hp : s197Proper s) :
    -- kind I
    (s z x → ¬ s t x ∧ (∀ u, s u x ∨ s u t) ∧ (∀ u, s u x → ∃ v, s197Add R z t u v ∧ s v t) ∧
      (((∀ u, s u t → ∃ v, s197Add R z t u v ∧ s v t) ∧ ∀ a b, quotRel (s197Add R z t) s a b) ∨
       ((∀ u v, s u t → s197Add R z t u v → ¬ s v t) ∧ ¬ R t t ∧
        ∀ a b, quotRel (s197Add R z t) s a b ↔
          (a = Quotient.mk s x ∨ b = Quotient.mk s x)))) ∧
    -- kind II
    (¬ s z x → s z t → (∀ u, s u z → ∃ v, s197Add R z t u v ∧ s v z) ∧
      ∀ u v, s u z → s197Add R z t u v → s v x ∨ s v z) ∧
    -- kind III
    (¬ s z x → ¬ s z t → ¬ s t x ∧ (∃ u, u ≠ z ∧ s u z) ∧
      (∀ u, s u z → ∃ v, s197Add R z t u v ∧ s v t) ∧
      ∀ u v, s u z → s197Add R z t u v → s v x ∨ s v t) := by
  have hGx : IsCentral (s197Add R z t) x := s197Add_central hx
  have hnotR : ¬ IsCongruence R s := fun h => s197_not_proper hs h hp
  have htA : ¬ s t x := fun h => hnotR (s197_transfer hx hc fun _ _ _ _ _ => h)
  refine ⟨fun hzA => ?_, fun hzA hzt => ?_, fun hzA hzt => ?_⟩
  · have hall : ∀ u, s u x ∨ s u t := fun u => by
      by_cases hux : s u x
      · exact Or.inl hux
      obtain ⟨v', hv', huv'⟩ := hc x z u (s.symm hzA) (hGx.2 u).1
      rcases s197Add_z hz hv' with rfl | rfl
      · exact Or.inl huv'
      · exact Or.inr huv'
    have hAsee : ∀ u, s u x → ∃ v, s197Add R z t u v ∧ s v t := fun u hu => by
      obtain ⟨v', hv', h⟩ := hc x u t (s.symm hu) (hGx.2 t).1
      exact ⟨v', hv', s.symm h⟩
    refine ⟨htA, hall, hAsee, ?_⟩
    by_cases hsee : ∃ u, s u t ∧ ∃ v, s197Add R z t u v ∧ s v t
    · obtain ⟨u0, hu0, v0, hG0, hv0⟩ := hsee
      refine Or.inl ⟨fun u hu => ?_, s197_complete_of hGx hall ⟨u0, v0, hu0, hv0, hG0⟩⟩
      obtain ⟨v', hv', hvv'⟩ := hc u0 u v0 (s.trans hu0 (s.symm hu)) hG0
      exact ⟨v', hv', s.trans (s.symm hvv') hv0⟩
    push Not at hsee
    refine Or.inr ⟨fun u v hu huv => hsee u hu v huv, fun h => hsee t (s.refl t) t (Or.inl h) (s.refl t), fun a b => ?_⟩
    induction a using Quotient.ind with | _ a => ?_
    induction b using Quotient.ind with | _ b => ?_
    constructor
    · rintro ⟨u, v, hu, hv, huv⟩
      by_contra hn
      push Not at hn
      have hux : ¬ s u x := fun h => hn.1 (hu ▸ Quotient.sound h)
      have hvx : ¬ s v x := fun h => hn.2 (hv ▸ Quotient.sound h)
      exact hsee u ((hall u).resolve_left hux) v huv ((hall v).resolve_left hvx)
    · rintro (h | h)
      · exact s197_quotRel_mk (s.symm (Quotient.exact h)) (s.refl b) (hGx.2 b).1
      · exact s197_quotRel_mk (s.refl a) (s.symm (Quotient.exact h)) (hGx.2 a).2
  · refine ⟨fun u hu => ?_, fun u v hu huv => ?_⟩
    · obtain ⟨v, hv, hvt⟩ := s197_blockZ_sees hc hu
      exact ⟨v, hv, s.trans hvt (s.symm hzt)⟩
    · rcases s197_blockZ hz hc hu huv with h | h
      · exact Or.inl h
      · exact Or.inr (s.trans h (s.symm hzt))
  · refine ⟨htA, ?_, fun u hu => s197_blockZ_sees hc hu, fun u v hu huv => s197_blockZ hz hc hu huv⟩
    by_contra hB
    push Not at hB
    refine hnotR (s197_transfer hx hc fun u v hu hRuv hvt => ?_)
    have huz : u = z := by
      by_contra h
      exact hB u h hu
    subst huz
    have hvx : v = x := by
      by_contra h
      exact hz v h hRuv
    subst hvx
    exact s.symm hvt

/-- **Proposition 198(c)**, last sentence: if `𝒢` has no sink, it is an axiom frame for `p` iff no
quotient by a proper congruence is absent. -/
theorem S198c_axiom [Finite W] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hx : IsCentral R x)
    (hzx : z ≠ x) (hnosink : ∀ y, y ≠ x → ∃ y', y' ≠ x ∧ ¬ s197Add R z t y' y) :
    s168Axiom p (s197Add R z t) ↔
      ∀ s : Setoid W, IsCongruence (s197Add R z t) s → s197Proper s →
        ¬ Absent p (quotRel (s197Add R z t) s) := by
  classical
  have := Fintype.ofFinite W
  have hGx : IsCentral (s197Add R z t) x := s197Add_central hx
  constructor
  · intro h s hc hp
    exact h.not_absent hp0.le hp1.le (s197_card_of_proper hp).2 hc.mapsOnto
  · intro h
    have hsink : ∀ s, ¬ IsSink (s197Add R z t) x s := fun s ⟨hsx, hs⟩ => by
      obtain ⟨y', hy', hn⟩ := hnosink s hsx
      exact hn (hs y' hy')
    exact s168_axiom_of hp0 hp1 hGx (S099 hp0 hp1 hGx ⟨z, hzx⟩ hsink)
      fun s hc h2 hlt => h s hc (s197_proper_of_card h2 hlt)

end partC

end Modal
