import Maths.Statements.S215.Structure
import Maths.Modal.Congruence

/-!
# S215(c) and S216(a): `τ*` on `ℱ*` and on frames that contain it; the frames `𝒬_k`

* `tauStar_of_chain` (S216(a), in a general form): in any frame with a central point `x` and
  points `r, b, d` whose successors are exactly `{x, b}`, `{x, d}` and `{x}`, the point `r` has the
  type `τ*` under the valuation true at all points but `x`. Every frame obtained from `ℱ*` by
  one-point extensions `ℱ^{O,ℓ}` is such a frame (no old non-central point sees a new point):
  `extR`, `ChainFrame`, `ChainFrame.hyp` and **`S216a`** (S216(a) as stated).
* `Qk_central`, `Qk_tau`, `Qk_no_kernel`: `𝒬_k` has the central point `x`, `τ*` at `v 2`, and no
  kernel. For `k = 0` this is S215(c) for `ℱ* = 𝒬_0`.
* `Qk_congruence`: `𝒬_k` has only the two trivial congruences (the remark "A simpler family" of
  statement 216); `Qk_mapsOnto`: so its p-morphic images have `k + 5` points or one point with a
  loop.
-/

namespace Modal.S215

open Formula Modal.S217 QPt

section general

variable {W : Type*} {R : W → W → Prop}

/-- **S216(a)**, general form: the type `τ*` at `r` in every frame with a central point `x` in
which the successors of `r`, `b`, `d` are exactly `{x, b}`, `{x, d}`, `{x}`. -/
theorem tauStar_of_chain {x r b d : W} (hx : IsCentral R x) (hrx : r ≠ x) (hbx : b ≠ x)
    (hdx : d ≠ x) (hr : ∀ v, R r v ↔ v = x ∨ v = b) (hb : ∀ v, R b v ↔ v = x ∨ v = d)
    (hd : ∀ v, R d v ↔ v = x) : Sat R (Vq x) tauStar r := by
  have hcol : ∀ u, col (Vq x) u ↔ u ≠ x := fun u => Iff.rfl
  have hxx : R x x := hx.1
  have hxu : ∀ u, R x u := fun u => (hx.2 u).1
  have hux : ∀ u, R u x := fun u => (hx.2 u).2
  have g0x : Sat R (Vq x) gG0 x := (sat_gG0 x).2
    ⟨fun h => h rfl, ⟨b, hxu b, hbx⟩, ⟨x, hxx, fun h => h rfl⟩⟩
  -- every point other than `x` has the type `g₁` or `d₁`
  have g1d1 : ∀ u, u ≠ x → Sat R (Vq x) gG1 u ∨ Sat R (Vq x) gD1 u := by
    intro u hu
    by_cases h : ∃ v, R u v ∧ v ≠ x
    · exact Or.inl ((sat_gG1 u).2 ⟨hu, h, ⟨x, hux u, fun h => h rfl⟩⟩)
    · push Not at h
      exact Or.inr ((sat_gD1 u).2 ⟨hu, ⟨x, hux u, fun h => h rfl⟩,
        fun v huv hv => hv (h v huv)⟩)
  have d1d : Sat R (Vq x) gD1 d := (sat_gD1 d).2
    ⟨hdx, ⟨x, hux d, fun h => h rfl⟩, fun v hv h => h ((hd v).1 hv)⟩
  have g1b : Sat R (Vq x) gG1 b := (sat_gG1 b).2
    ⟨hbx, ⟨d, (hb d).2 (Or.inr rfl), hdx⟩, ⟨x, hux b, fun h => h rfl⟩⟩
  have alx : Sat R (Vq x) alphaA x := by
    refine (sat_alphaA x).2 ⟨fun h => h rfl, ⟨x, hxx, g0x⟩, ⟨b, hxu b, g1b⟩, ⟨d, hxu d, d1d⟩,
      fun v _ => ?_⟩
    by_cases hv : v = x
    · exact Or.inl (hv ▸ g0x)
    · exact Or.inr (g1d1 v hv)
  have beb : Sat R (Vq x) betaB b := by
    refine (sat_betaB b).2 ⟨hbx, ⟨x, hux b, g0x⟩, ⟨d, (hb d).2 (Or.inr rfl), d1d⟩,
      fun v hv => ?_⟩
    rcases (hb v).1 hv with rfl | rfl
    · exact Or.inl g0x
    · exact Or.inr d1d
  refine (sat_tauStar r).2 ⟨hrx, ⟨x, hux r, alx⟩, ⟨b, (hr b).2 (Or.inr rfl), beb⟩, fun v hv => ?_⟩
  rcases (hr v).1 hv with rfl | rfl
  · exact Or.inl alx
  · exact Or.inr beb

end general

variable {k : ℕ}

lemma Qk_x_left (u : QPt k) : Qk x u := by cases u <;> simp [Qk]

lemma Qk_x_right (u : QPt k) : Qk u x := by cases u <;> simp [Qk]

theorem Qk_central (k : ℕ) : IsCentral (Qk (k := k)) QPt.x :=
  ⟨Qk_x_left x, fun u => ⟨Qk_x_left u, Qk_x_right u⟩⟩

/-- The successors of `v (i+1)`: `x` and `v i`. -/
lemma Qk_v_succ (i : Fin (k + 3)) (hi : i.val + 1 < k + 3) (u : QPt k) :
    Qk (v ⟨i.val + 1, hi⟩) u ↔ u = x ∨ u = v i := by
  cases u with
  | x => simp [Qk]
  | l => simp [Qk]
  | v j => simp only [Qk, reduceCtorEq, false_or, v.injEq]; omega

/-- The index `0`. -/
abbrev z0 : Fin (k + 3) := ⟨0, by omega⟩

/-- The successors of `v 0`: only `x`. -/
lemma Qk_v0 (u : QPt k) : Qk (v z0) u ↔ u = x := by
  cases u with
  | x => simp [Qk]
  | l => simp [Qk]
  | v j => simp [Qk]

/-- **S215(c)**, first half (for `ℱ* = 𝒬_0`), and `τ*` on every `𝒬_k`: the point `v 2` has the
type `τ*` under the valuation true at all non-central points. -/
theorem Qk_tau (k : ℕ) : Sat (Qk (k := k)) (Vq x) tauStar (v ⟨2, by omega⟩) :=
  tauStar_of_chain (b := v ⟨1, by omega⟩) (Qk_central k) (by simp) (by simp) (by simp)
    (fun u => Qk_v_succ (k := k) ⟨1, by omega⟩ (by simp) u)
    (fun u => Qk_v_succ (k := k) ⟨0, by omega⟩ (by simp) u) Qk_v0

/-- **S215(c)**, second half (for `ℱ* = 𝒬_0`): `𝒬_k` has no kernel. A kernel contains neither `x`
nor `l` (both have loops), but then `l` has no arrow into it. -/
theorem Qk_no_kernel (k : ℕ) : ¬ ∃ C, IsKernel (Qk (k := k)) C := by
  rintro ⟨C, -, hind, hsee⟩
  have hx : x ∉ C := fun h => hind x h x h (Qk_x_left x)
  have hl : l ∉ C := fun h => hind l h l h (by simp [Qk])
  obtain ⟨u, hu, hlu⟩ := hsee l hl
  cases u <;> simp_all [Qk]

/-- `𝒬_k` has only the two trivial congruences. -/
theorem Qk_congruence (k : ℕ) (s : Setoid (QPt k)) (hs : IsCongruence Qk s) :
    (∀ u u', s u u') ∨ (∀ u u', s u u' → u = u') := by
  have sy : ∀ {u u'}, s u u' → s u' u := fun h => s.symm h
  have tr : ∀ {u u' u''}, s u u' → s u' u'' → s u u'' := fun h h' => s.trans h h'
  by_cases hx0 : s x (v z0)
  · left
    have hall : ∀ u, s u x := by
      intro u
      obtain ⟨w, h1, h2⟩ := hs x (v z0) u hx0 (Qk_x_left u)
      rwa [(Qk_v0 w).1 h1] at h2
    exact fun u u' => tr (hall u) (sy (hall u'))
  right
  -- a point of the block of `v 0` sees only the block of `x`
  have toV0 : ∀ u w, s (v z0) u → Qk u w → s w x := by
    intro u w h huw
    obtain ⟨w', h1, h2⟩ := hs u (v z0) w (sy h) huw
    rwa [(Qk_v0 w').1 h1] at h2
  have fromX : ∀ u w, s x u → ∃ w', Qk u w' ∧ s w w' :=
    fun u w h => hs x u w h (Qk_x_left w)
  have hxl : ¬ s x l := by
    intro h
    obtain ⟨w', h1, h2⟩ := fromX l (v z0) h
    cases w' <;> simp [Qk] at h1
    · exact hx0 (sy h2)
    · exact hx0 (tr h (sy h2))
  have hl0 : ¬ s l (v z0) := fun h => hxl (sy (toV0 l l (sy h) (by simp [Qk])))
  have hxv : ∀ i : Fin (k + 3), ¬ s x (v i) := by
    intro ⟨i, hi⟩ h
    cases i with
    | zero => exact hx0 h
    | succ i =>
      obtain ⟨w1, h1, h1'⟩ := fromX _ l h
      obtain ⟨w2, h2, h2'⟩ := fromX _ (v z0) h
      rw [Qk_v_succ ⟨i, by omega⟩ hi] at h1 h2
      rcases h1 with rfl | rfl
      · exact hxl (sy h1')
      rcases h2 with rfl | rfl
      · exact hx0 (sy h2')
      exact hl0 (tr h1' (sy h2'))
  have hx : ∀ u, s x u → u = x := by
    intro u h
    cases u with
    | x => rfl
    | l => exact absurd h hxl
    | v i => exact absurd h (hxv i)
  have hv0 : ∀ u, s (v z0) u → u = v z0 := by
    intro u h
    cases u with
    | x => exact absurd (sy h) hx0
    | l => exact absurd (sy (toV0 l l h (by simp [Qk]))) hxl
    | v j =>
      obtain ⟨j, hj⟩ := j
      cases j with
      | zero => rfl
      | succ j =>
        have := hx _ (sy (toV0 _ (v ⟨j, by omega⟩) h ((Qk_v_succ ⟨j, by omega⟩ hj _).2
          (Or.inr rfl))))
        simp at this
  have hlv : ∀ n (i : Fin (k + 3)), i.val = n → ¬ s l (v i) := by
    intro n
    induction n with
    | zero =>
      intro i hi h
      have : i = 0 := Fin.ext hi
      subst this
      exact hl0 h
    | succ n ih =>
      intro i hi h
      obtain ⟨w', h1, h2⟩ := hs l (v i) l h (by simp [Qk])
      have hi' : (⟨n, by omega⟩ : Fin (k + 3)).val + 1 < k + 3 := by simp; omega
      have hvi : v i = v ⟨n + 1, by omega⟩ := by congr 1; exact Fin.ext hi
      rw [hvi, Qk_v_succ ⟨n, by omega⟩ hi'] at h1
      rcases h1 with rfl | rfl
      · exact hxl (sy h2)
      · exact ih _ rfl h2
  have hvv : ∀ n (i j : Fin (k + 3)), i.val = n → s (v i) (v j) → i = j := by
    intro n
    induction n with
    | zero =>
      intro i j hi h
      have : i = 0 := Fin.ext hi
      subst this
      have := hv0 _ h
      simp only [v.injEq] at this
      exact this.symm
    | succ n ih =>
      intro i j hi h
      have hi' : (⟨n, by omega⟩ : Fin (k + 3)).val + 1 < k + 3 := by simp; omega
      have hvi : v i = v ⟨n + 1, by omega⟩ := by congr 1; exact Fin.ext hi
      obtain ⟨w', h1, h2⟩ := hs (v i) (v j) (v ⟨n, by omega⟩) h
        (by rw [hvi, Qk_v_succ ⟨n, by omega⟩ hi']; exact Or.inr rfl)
      obtain ⟨j, hj⟩ := j
      cases j with
      | zero =>
        rw [show (⟨0, hj⟩ : Fin (k + 3)) = z0 from rfl, Qk_v0] at h1
        subst h1
        exact absurd (sy h2) (hxv _)
      | succ j =>
        rw [Qk_v_succ ⟨j, by omega⟩ hj] at h1
        rcases h1 with rfl | rfl
        · exact absurd (sy h2) (hxv _)
        · have := ih _ _ rfl h2
          simp only [Fin.ext_iff] at this
          exact Fin.ext (by simp only; omega)
  intro u u' h
  cases u <;> cases u'
  all_goals first
    | rfl
    | exact (hx _ h).symm
    | exact hx _ (sy h)
    | exact absurd h (hlv _ _ rfl) | exact absurd (sy h) (hlv _ _ rfl)
    | exact congrArg v (hvv _ _ _ rfl h)

/-- `𝒬_k` has `k + 5` points. -/
theorem card_QPt (k : ℕ) : Fintype.card (QPt k) = k + 5 := by
  let e : QPt k ≃ Unit ⊕ Unit ⊕ Fin (k + 3) :=
    { toFun := fun
        | x => .inl () | l => .inr (.inl ()) | v i => .inr (.inr i)
      invFun := fun
        | .inl () => x | .inr (.inl ()) => l | .inr (.inr i) => v i
      left_inv := fun u => by cases u <;> rfl
      right_inv := by rintro (⟨⟩ | ⟨⟩ | i) <;> rfl }
  rw [Fintype.card_congr e]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
  omega

/-- A p-morphic image of `𝒬_k` has `k + 5` points, or it has one point, with a loop. -/
theorem Qk_mapsOnto {S : Type*} [Fintype S] {RF : S → S → Prop}
    (h : MapsOnto (Qk (k := k)) RF) :
    Fintype.card S = k + 5 ∨ (Fintype.card S = 1 ∧ ∀ t, RF t t) := by
  obtain ⟨f, hsurj, hf⟩ := h
  rcases Qk_congruence k (Setoid.ker f) hf.ker_congruence with hall | hdisc
  · right
    have hconst : ∀ t, t = f x := by
      intro t
      obtain ⟨u, rfl⟩ := hsurj t
      exact hall u x
    refine ⟨Fintype.card_eq_one_iff.2 ⟨f x, hconst⟩, fun t => ?_⟩
    rw [hconst t]
    exact hf.forth x x (Qk_x_left x)
  · left
    have hinj : Function.Injective f := fun u u' huu => hdisc u u' huu
    rw [← Fintype.card_of_bijective ⟨hinj, hsurj⟩, card_QPt]

/-! ## S216(a): one-point extensions of `ℱ*` -/

/-- The one-point extension `ℱ^{O,ℓ}` of a frame with central point `x`: a new point `none` that no
old point other than `x` sees; it sees `x`, the old points outside `O`, and itself iff `ℓ`. -/
def extR {W : Type} (R : W → W → Prop) (x : W) (O : Set W) (ℓ : Prop) :
    Option W → Option W → Prop
  | some a, some c => R a c
  | some a, none => a = x
  | none, some c => c = x ∨ c ∉ O
  | none, none => ℓ

/-- The frames obtained from `ℱ* = 𝒬_0` by any number of one-point extensions, with their points
`x`, `r`, `b`, `d`. -/
inductive ChainFrame : (W : Type) → (W → W → Prop) → W → W → W → W → Prop
  | base : ChainFrame (QPt 0) Qk QPt.x (v ⟨2, by omega⟩) (v ⟨1, by omega⟩) (v ⟨0, by omega⟩)
  | ext {W : Type} {R : W → W → Prop} {x r b d : W} (O : Set W) (ℓ : Prop) :
      ChainFrame W R x r b d → ChainFrame (Option W) (extR R x O ℓ) (some x) (some r) (some b)
        (some d)

/-- The hypotheses of `tauStar_of_chain` hold along every chain of one-point extensions. -/
theorem ChainFrame.hyp {W : Type} {R : W → W → Prop} {x r b d : W}
    (h : ChainFrame W R x r b d) :
    IsCentral R x ∧ r ≠ x ∧ b ≠ x ∧ d ≠ x ∧ (∀ u, R r u ↔ u = x ∨ u = b) ∧
      (∀ u, R b u ↔ u = x ∨ u = d) ∧ (∀ u, R d u ↔ u = x) := by
  induction h with
  | base =>
    exact ⟨Qk_central 0, by simp, by simp, by simp, fun u => Qk_v_succ ⟨1, by omega⟩ (by simp) u,
      fun u => Qk_v_succ ⟨0, by omega⟩ (by simp) u, Qk_v0⟩
  | ext O ℓ _ ih =>
    obtain ⟨hc, hrx, hbx, hdx, hr, hb, hd⟩ := ih
    refine ⟨⟨hc.1, fun u => ?_⟩, by simpa using hrx, by simpa using hbx, by simpa using hdx,
      fun u => ?_, fun u => ?_, fun u => ?_⟩
    · cases u with
      | none => exact ⟨rfl, Or.inl rfl⟩
      | some a => exact ⟨(hc.2 a).1, (hc.2 a).2⟩
    · cases u with
      | none => simp [extR, hrx]
      | some a => simp [extR, hr a]
    · cases u with
      | none => simp [extR, hbx]
      | some a => simp [extR, hb a]
    · cases u with
      | none => simp [extR, hdx]
      | some a => simp [extR, hd a]

/-- **S216(a)**: in every frame obtained from `ℱ*` by one-point extensions, `r` has the type `τ*`
under the valuation true at all non-central points; so the frame refutes `φ*`. -/
theorem S216a {W : Type} {R : W → W → Prop} {x r b d : W} (h : ChainFrame W R x r b d) :
    Sat R (Vq x) tauStar r := by
  obtain ⟨hc, hrx, hbx, hdx, hr, hb, hd⟩ := h.hyp
  exact tauStar_of_chain hc hrx hbx hdx hr hb hd

end Modal.S215
