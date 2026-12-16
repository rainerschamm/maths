import Maths.Statements.S217.Defs
import Maths.Modal.Congruence

/-!
# S217 (monograph Theorem 13.2), parts (c) and (d): the frames `ℛ_k`

* `Rk_central`: `x` is a central point of `ℛ_k`.
* `Rk_tau` (part (c)): under the valuation `Vk` the point `r` has the type `τ†`.
* `Rk_no_kernel` (part (c)): `ℛ_k` has no kernel.
* `Rk_congruence` (part (d)): the only congruences of `ℛ_k` are the two trivial ones.
* `Rk_mapsOnto`: so a p-morphic image of `ℛ_k` has `k + 5` points, or one point with a loop.

The proof of (d) follows the statement file in substance but is ordered differently: first the
block of `x` (if it contains `z`, there is one block), then that the blocks of `x` and `z` are
singletons, then the remaining pairs, with an induction along the path `w_k → … → w_1 → r`.
-/

namespace Modal.S217

open Formula RPt

variable {k : ℕ}

@[simp] lemma sat_P_Vk (u : RPt k) : Sat Rk Vk P u ↔ u ≠ x ∧ u ≠ z := by
  simp [P, Vk]

lemma Rk_x_left (v : RPt k) : Rk x v := by cases v <;> simp [Rk]

lemma Rk_x_right (v : RPt k) : Rk v x := by cases v <;> simp [Rk]

theorem Rk_central (k : ℕ) : IsCentral (Rk (k := k)) RPt.x :=
  ⟨Rk_x_left x, fun u => ⟨Rk_x_left u, Rk_x_right u⟩⟩

/-- The successors of `z`: only `x`. -/
lemma Rk_z (v : RPt k) (h : Rk z v) : v = x := by cases v <;> simp_all [Rk]

/-- Every `w i` has a successor other than `x`. -/
lemma Rk_w_next (i : Fin k) : ∃ y, Rk (w i) y ∧ y ≠ x := by
  obtain ⟨i, hi⟩ := i
  cases i with
  | zero => exact ⟨r, by simp [Rk], by simp⟩
  | succ n => exact ⟨w ⟨n, by omega⟩, by simp [Rk], by simp⟩

/-! ## Part (c): the type of `r` -/

/-- Unfold a formula given as a list conjunction into the conjunction of its members. -/
local macro "sat_simp " d:ident : tactic =>
  `(tactic| simp only [$d:ident, sat_bigAnd, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, sat_dia, sat_box, sat_neg, sat_P_Vk, sat_bigOr, exists_eq_or_imp,
    exists_eq_left])

lemma sat_gE0_z : Sat Rk (Vk (k := k)) gE0 z := by
  simp [gE0]
  exact ⟨⟨x, Rk_x_right z, by simp⟩, fun v hv => by cases v <;> simp_all [Rk]⟩

lemma sat_gG0_x : Sat Rk (Vk (k := k)) gG0 x := by
  simp [gG0]
  exact ⟨⟨b, Rk_x_left b, by simp⟩, ⟨x, Rk_x_left x, by simp⟩⟩

lemma sat_gD1_d : Sat Rk (Vk (k := k)) gD1 d := by
  simp [gD1]
  exact ⟨⟨x, Rk_x_right d, by simp⟩, fun v hv => by cases v <;> simp_all [Rk]⟩

lemma sat_gG1_Rk (u : RPt k) (hb : u ≠ x) (hz : u ≠ z) (hd : u ≠ d) :
    Sat Rk (Vk (k := k)) gG1 u := by
  sat_simp gG1
  refine ⟨⟨hb, hz⟩, ?_, ⟨x, Rk_x_right u, by simp⟩⟩
  cases u with
  | x | z | d => simp_all
  | b | r => exact ⟨b, by simp [Rk], by simp⟩
  | w i =>
    obtain ⟨y, hy, hyx⟩ := Rk_w_next i
    refine ⟨y, hy, hyx, ?_⟩
    rintro rfl
    simp [Rk] at hy

lemma one_type (u : RPt k) :
    Sat Rk (Vk (k := k)) gG0 u ∨ Sat Rk Vk gG1 u ∨ Sat Rk Vk gD1 u ∨ Sat Rk Vk gE0 u := by
  cases u with
  | x => exact Or.inl sat_gG0_x
  | z => exact Or.inr (Or.inr (Or.inr sat_gE0_z))
  | d => exact Or.inr (Or.inr (Or.inl sat_gD1_d))
  | b => exact Or.inr (Or.inl (sat_gG1_Rk _ (by simp) (by simp) (by simp)))
  | r => exact Or.inr (Or.inl (sat_gG1_Rk _ (by simp) (by simp) (by simp)))
  | w i => exact Or.inr (Or.inl (sat_gG1_Rk _ (by simp) (by simp) (by simp)))

lemma sat_alpha_x : Sat Rk (Vk (k := k)) alpha x := by
  sat_simp alpha
  exact ⟨by simp, ⟨x, Rk_x_left x, sat_gG0_x⟩,
    ⟨b, Rk_x_left b, sat_gG1_Rk _ (by simp) (by simp) (by simp)⟩,
    ⟨d, Rk_x_left d, sat_gD1_d⟩, ⟨z, Rk_x_left z, sat_gE0_z⟩, fun v _ => one_type v⟩

lemma sat_beta_b : Sat Rk (Vk (k := k)) beta b := by
  sat_simp beta
  refine ⟨by simp, ⟨x, Rk_x_right b, sat_gG0_x⟩,
    ⟨b, by simp [Rk], sat_gG1_Rk _ (by simp) (by simp) (by simp)⟩, fun v hv => ?_⟩
  cases v with
  | x => exact Or.inl sat_gG0_x
  | b => exact Or.inr (sat_gG1_Rk _ (by simp) (by simp) (by simp))
  | _ => simp [Rk] at hv

lemma sat_zeta_z : Sat Rk (Vk (k := k)) zeta z := by
  sat_simp zeta
  refine ⟨by simp, ⟨x, Rk_x_right z, sat_gG0_x⟩, fun v hv => ?_⟩
  rw [Rk_z v hv]
  exact sat_gG0_x

/-- **S217(c)**, first half: `r` has the type `τ†` in `ℛ_k` under `Vk`. -/
theorem Rk_tau (k : ℕ) : Sat Rk (Vk (k := k)) tauHat RPt.r := by
  sat_simp tauHat
  refine ⟨by simp, ⟨x, Rk_x_right r, sat_alpha_x⟩, ⟨b, by simp [Rk], sat_beta_b⟩,
    ⟨z, by simp [Rk], sat_zeta_z⟩, fun v hv => ?_⟩
  cases v with
  | x => exact Or.inl sat_alpha_x
  | b => exact Or.inr (Or.inl sat_beta_b)
  | z => exact Or.inr (Or.inr sat_zeta_z)
  | _ => simp [Rk] at hv

/-- **S217(c)**, second half: `ℛ_k` has no kernel. A kernel contains neither `x` nor `b` (both
have loops), but then `b` has no arrow into it, since its successors are `x` and `b`. -/
theorem Rk_no_kernel (k : ℕ) : ¬ ∃ C, IsKernel (Rk (k := k)) C := by
  rintro ⟨C, -, hind, hsee⟩
  have hx : x ∉ C := fun h => hind x h x h (Rk_x_left x)
  have hb : b ∉ C := fun h => hind b h b h (by simp [Rk])
  obtain ⟨v, hv, hbv⟩ := hsee b hb
  cases v <;> simp_all [Rk]

/-! ## Part (d): the congruences of `ℛ_k` -/

/-- `w i` has only one successor other than `x`. -/
lemma Rk_w_unique (i : Fin k) (v v' : RPt k) (hv : Rk (w i) v) (hv' : Rk (w i) v')
    (hvx : v ≠ x) (hvx' : v' ≠ x) : v = v' := by
  cases v <;> cases v' <;> simp_all [Rk]
  · exact Fin.ext (by omega)

/-- **S217(d)**: `ℛ_k` has only the two trivial congruences, the one with a single block and the
one whose blocks are the points. -/
theorem Rk_congruence (k : ℕ) (s : Setoid (RPt k)) (hs : IsCongruence Rk s) :
    (∀ u v, s u v) ∨ (∀ u v, s u v → u = v) := by
  have sy : ∀ {u v}, s u v → s v u := fun h => s.symm h
  have tr : ∀ {u v w}, s u v → s v w → s u w := fun h h' => s.trans h h'
  -- If `z` is in the block of `x`, then every point is: `x` sees `u`, and `z` sees only `x`.
  by_cases hxz : s x z
  · left
    have hall : ∀ u, s u x := by
      intro u
      obtain ⟨v', h1, h2⟩ := hs x z u hxz (Rk_x_left u)
      rwa [Rk_z v' h1] at h2
    exact fun u v => tr (hall u) (sy (hall v))
  right
  -- A point of the block of `z` sees only the block of `x`.
  have toZ : ∀ u v, s z u → Rk u v → s v x := by
    intro u v h huv
    obtain ⟨v', h1, h2⟩ := hs u z v (sy h) huv
    rwa [Rk_z v' h1] at h2
  -- A point of the block of `x` sees every block.
  have fromX : ∀ u v, s x u → ∃ v', Rk u v' ∧ s v v' :=
    fun u v h => hs x u v h (Rk_x_left v)
  have hxb : ¬ s x b := by
    intro h
    obtain ⟨v', h1, h2⟩ := fromX b z h
    cases v' <;> simp [Rk] at h1
    · exact hxz (sy h2)
    · exact hxz (tr h (sy h2))
  have hzb : ¬ s z b := fun h => hxb (sy (toZ b b h (by simp [Rk])))
  have hzd : ¬ s z d := fun h => hxz (sy (toZ d z h (by simp [Rk])))
  have hbd : ¬ s b d := by
    intro h
    obtain ⟨v', h1, h2⟩ := hs d b z (sy h) (by simp [Rk])
    cases v' <;> simp [Rk] at h1
    · exact hxz (sy h2)
    · exact hzb h2
  have hxd : ¬ s x d := by
    intro h
    obtain ⟨v', h1, h2⟩ := fromX d b h
    cases v' <;> simp [Rk] at h1
    · exact hxb (sy h2)
    · exact hzb (sy h2)
  have hxr : ¬ s x r := by
    intro h
    obtain ⟨v', h1, h2⟩ := fromX r d h
    cases v' <;> simp [Rk] at h1
    · exact hxd (sy h2)
    · exact hbd (sy h2)
    · exact hzd (sy h2)
  have hxw : ∀ i, ¬ s x (w i) := by
    intro i h
    obtain ⟨v1, h1, h1'⟩ := fromX (w i) z h
    obtain ⟨v2, h2, h2'⟩ := fromX (w i) b h
    have hv1 : v1 ≠ x := by rintro rfl; exact hxz (sy h1')
    have hv2 : v2 ≠ x := by rintro rfl; exact hxb (sy h2')
    rw [Rk_w_unique i v1 v2 h1 h2 hv1 hv2] at h1'
    exact hzb (tr h1' (sy h2'))
  -- The block of `x` is `{x}`.
  have hx : ∀ u, s x u → u = x := by
    intro u h
    cases u with
    | x => rfl
    | b => exact absurd h hxb
    | z => exact absurd h hxz
    | d => exact absurd h hxd
    | r => exact absurd h hxr
    | w i => exact absurd h (hxw i)
  -- The block of `z` is `{z}`.
  have hz : ∀ u, s z u → u = z := by
    intro u h
    cases u with
    | x => exact absurd (sy h) hxz
    | b => exact absurd h hzb
    | z => rfl
    | d => exact absurd h hzd
    | r => exact absurd (sy (toZ r b h (by simp [Rk]))) hxb
    | w i =>
      obtain ⟨y, hy, hyx⟩ := Rk_w_next i
      exact absurd (hx y (sy (toZ (w i) y h hy))) hyx
  -- A point in the block of a point that sees `z` sees `z`.
  have seesZ : ∀ u u', s u u' → Rk u z → Rk u' z := by
    intro u u' h hu
    obtain ⟨v', h1, h2⟩ := hs u u' z h hu
    rwa [hz v' h2] at h1
  have hbr : ¬ s b r := fun h => by simpa [Rk] using seesZ r b (sy h) (by simp [Rk])
  have hrw : ∀ i, ¬ s r (w i) := fun i h => by simpa [Rk] using seesZ r (w i) h (by simp [Rk])
  have hdw : ∀ i, ¬ s d (w i) := fun i h => by simpa [Rk] using seesZ d (w i) h (by simp [Rk])
  have hdr : ¬ s d r := by
    intro h
    obtain ⟨v', h1, h2⟩ := hs r d b (sy h) (by simp [Rk])
    cases v' <;> simp [Rk] at h1
    · exact hxb (sy h2)
    · exact hzb (sy h2)
  -- No `w i` is in the block of `b`, by induction along the path.
  have hbw : ∀ n (i : Fin k), i.val = n → ¬ s b (w i) := by
    intro n
    induction n with
    | zero =>
      intro i hi h
      obtain ⟨v', h1, h2⟩ := hs (w i) b r (sy h) (by simp [Rk, hi])
      cases v' <;> simp [Rk] at h1
      · exact hxr (sy h2)
      · exact hbr (sy h2)
    | succ n ih =>
      intro i hi h
      obtain ⟨v', h1, h2⟩ := hs (w i) b (w ⟨n, by omega⟩) (sy h) (by simp [Rk, hi])
      cases v' <;> simp [Rk] at h1
      · exact hxw _ (sy h2)
      · exact ih _ rfl (sy h2)
  -- Two points `w i`, `w j` in one block are equal, by induction on `i`.
  have hww : ∀ n (i j : Fin k), i.val = n → s (w i) (w j) → i = j := by
    intro n
    induction n with
    | zero =>
      intro i j hi h
      obtain ⟨v', h1, h2⟩ := hs (w i) (w j) r h (by simp [Rk, hi])
      cases v' <;> simp [Rk] at h1
      · exact absurd (sy h2) hxr
      · exact Fin.ext (by omega)
      · exact absurd h2 (hrw _)
    | succ n ih =>
      intro i j hi h
      obtain ⟨v', h1, h2⟩ := hs (w i) (w j) (w ⟨n, by omega⟩) h (by simp [Rk, hi])
      cases v' with
      | x => exact absurd (sy h2) (hxw _)
      | r => exact absurd (sy h2) (hrw _)
      | w j' =>
        simp [Rk] at h1
        have := ih _ j' rfl h2
        subst this
        exact Fin.ext (by simp at h1 ⊢; omega)
      | _ => simp [Rk] at h1
  intro u v h
  cases u <;> cases v
  all_goals first
    | rfl
    | exact (hx _ h).symm
    | exact hx _ (sy h)
    | exact (hz _ h).symm
    | exact hz _ (sy h)
    | exact absurd h hbd | exact absurd (sy h) hbd
    | exact absurd h hbr | exact absurd (sy h) hbr
    | exact absurd h hdr | exact absurd (sy h) hdr
    | exact absurd h (hbw _ _ rfl) | exact absurd (sy h) (hbw _ _ rfl)
    | exact absurd h (hdw _) | exact absurd (sy h) (hdw _)
    | exact absurd h (hrw _) | exact absurd (sy h) (hrw _)
    | exact congrArg w (hww _ _ _ rfl h)

/-! ## Consequence: the p-morphic images of `ℛ_k` -/

/-- `ℛ_k` has `k + 5` points. -/
theorem card_RPt (k : ℕ) : Fintype.card (RPt k) = k + 5 := by
  let e : RPt k ≃ Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Fin k :=
    { toFun := fun
        | x => .inl () | b => .inr (.inl ()) | z => .inr (.inr (.inl ()))
        | d => .inr (.inr (.inr (.inl ()))) | r => .inr (.inr (.inr (.inr (.inl ()))))
        | w i => .inr (.inr (.inr (.inr (.inr i))))
      invFun := fun
        | .inl () => x | .inr (.inl ()) => b | .inr (.inr (.inl ())) => z
        | .inr (.inr (.inr (.inl ()))) => d | .inr (.inr (.inr (.inr (.inl ())))) => r
        | .inr (.inr (.inr (.inr (.inr i)))) => w i
      left_inv := fun u => by cases u <;> rfl
      right_inv := by rintro (⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ | i) <;> rfl }
  rw [Fintype.card_congr e]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
  omega

/-- **S217(d)**, as used later: a p-morphic image of `ℛ_k` is isomorphic to it (it has `k + 5`
points), or it has one point, with a loop. -/
theorem Rk_mapsOnto {S : Type*} [Fintype S] {RF : S → S → Prop}
    (h : MapsOnto (Rk (k := k)) RF) :
    Fintype.card S = k + 5 ∨ (Fintype.card S = 1 ∧ ∀ t, RF t t) := by
  obtain ⟨f, hsurj, hf⟩ := h
  rcases Rk_congruence k (Setoid.ker f) hf.ker_congruence with hall | hdisc
  · right
    have hconst : ∀ t, t = f x := by
      intro t
      obtain ⟨u, rfl⟩ := hsurj t
      exact hall u x
    refine ⟨Fintype.card_eq_one_iff.2 ⟨f x, hconst⟩, fun t => ?_⟩
    rw [hconst t]
    exact hf.forth x x (Rk_x_left x)
  · left
    have hinj : Function.Injective f := fun u v huv => hdisc u v huv
    rw [← Fintype.card_of_bijective ⟨hinj, hsurj⟩, card_RPt]

end Modal.S217
