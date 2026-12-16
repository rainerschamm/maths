import Maths.Random.S206Prof
import Maths.Random.Indep
import Maths.Random.PathStages

/-!
# S219 (monograph Proposition 12.4, `prop:three-types`): the 3-types with one variable that frames
with a central point realise

Types are those of `Maths/Random/S236Types.lean`: colour `true` = `1`; a 1-type `(c, K)`, a 2-type
`(c, S)`, a 3-type `(c, T)`; `t1of σ = (σ.1, col σ.2)` is the 1-type of a point of type `σ`.
`𝒞`: finite frames with a central point, here on `Fin k`.

**Statement (book).**
* (a) If every two points of a frame have a common successor, then under no valuation are there
  points `u`, `v` with `u` having no successor of colour 0 and `v` none of colour 1. Frames of `𝒞`
  have the property, and `𝒢_n` has it with probability at least `1 - n²(1-p²)ⁿ`.
* (b) `τ = (c, T)` is realised by a frame of `𝒞` iff some `σ_x = (c_x, Π) ∈ T` satisfies, with
  `t_x = (c_x, col Π)`: (1) `t_x ∈ Π`; (2) every `(c_ρ, X_ρ) ∈ Π` has `c_x ∈ X_ρ ⊆ col Π`;
  (3) every `σ = (c_σ, S_σ) ∈ T` has `t_x ∈ S_σ ⊆ Π` and `(c_σ, col S_σ) ∈ Π`;
  (4) `(c, col T) ∈ Π`. If so, `τ` is realised on a frame of `𝒞` with at most `|T| + |Π| + 1`
  points. (In a realisation `σ_x` is the 2-type of the central point and `Π` the set of 1-types.)
* (c) Exactly 131,520 3-types satisfy (b); the set is closed under exchanging the colours
  (65,760 orbits, 65,761 normal forms). Apart from `(0, {(0, {e₀})})` and its exchange, every such
  type is, possibly after exchanging the colours, one whose 2-types are among the sixteen `(c, S)`
  with `g₀ ∈ S ⊆ {g₀, g₁, d₁, e₀}`; if colour 1 is the one that can be missed, the central point
  has the type `g₀`.
* (d) (statement file only; `p = 1/2`) counts of types realised by known frames: a computation and
  a history, not formalised.

**Formal statements.**
* (a) `S219a` (any frame, any valuation), `S219a_central`, `S219a_prob`
  (`Pr(¬ every two points have a common successor) ≤ n²(1-p²)ⁿ`, `0 ≤ p ≤ 1`).
* (b) `s219Cond τ σ_x` is (1)–(4) (with (1), (2) as `s206PiCond`), `s219Crit τ` is
  `∃ σ_x ∈ T, s219Cond τ σ_x`. `S219b`: `τ` is realised at some point of some frame on `Fin k`
  with a central point, under some valuation, iff `s219Crit τ`. `S219b_size`: for every `σ_x ∈ T`
  satisfying (1)–(4) there is such a frame with `k ≤ |T| + |Π| + 1`. `S219b_nec`: in every
  realisation (any frame with a central point `x`, finite or not) `σ_x = tp₂(x)` satisfies (1)–(4)
  and `Π` is the profile (the parenthetical remark).
* (c) `S219c_exchange`: `s219Crit τ ↔ s219Crit (exchange τ)`. `S219c_desc`: if `s219Crit τ`, then
  `τ = (0, {(0, {e₀})})`, or `τ` is its exchange, or for `τ` or for its exchange every 2-type
  `(c, S)` of `T` has `g₀ ∈ S ⊆ {g₀, g₁, d₁, e₀}`, the 1-type of the point is among these four, and
  there is a `σ_x` satisfying (1)–(4) with colour 0 and `t_x = g₀`.

**Not verified.** The numbers of (c) (131,520; 65,760; 65,761) and everything in (d).

**Differences from the book.** In (b) the frame of the sufficiency proof takes for `S_ρ`, when
`X_ρ` contains the colour other than `c_x`, `t_x` together with **all** 1-types of `Π` of that
colour (the book chooses one); the bound `|T| + |Π| + 1` is unchanged. (a) for random frames uses
`(1-p)ⁿ ≤ (1-p²)ⁿ` for the pairs `u = v`, as the book. Valuations are `ℕ → Set W`; only the
variable `0` matters.

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal.S219

open Modal Modal.S236 Modal.S206 Modal.Random Finset

/-! ## (a) One colour can be missed -/

section partA

variable {W : Type*} {R : W → W → Prop}

/-- **S219(a)**: if every two points have a common successor, no valuation has a point without a
successor of colour 0 and a point without a successor of colour 1. -/
theorem S219a (h : ∀ u v, ∃ z, R u z ∧ R v z) (V : ℕ → Set W) :
    ¬ ∃ u v, (∀ z, R u z → z ∈ V 0) ∧ (∀ z, R v z → z ∉ V 0) := by
  rintro ⟨u, v, hu, hv⟩
  obtain ⟨z, huz, hvz⟩ := h u v
  exact hv z hvz (hu z huz)

/-- Frames with a central point have common successors. -/
theorem S219a_central {x : W} (hx : IsCentral R x) : ∀ u v, ∃ z, R u z ∧ R v z :=
  fun u v => ⟨x, (hx.2 u).2, (hx.2 v).2⟩

/-- **S219(a), random frames**: some two points have no common successor with probability at most
`n²(1-p²)ⁿ`. -/
theorem S219a_prob {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    prob p (fun E : Config n => ¬ ∀ u v, ∃ z, rel E u z ∧ rel E v z) ≤
      n ^ 2 * (1 - p ^ 2) ^ n := by
  classical
  have hpair : ∀ u v : Fin n,
      prob p (fun E : Config n => ∀ z, ¬ (E u z = true ∧ E v z = true)) ≤ (1 - p ^ 2) ^ n := by
    intro u v
    rw [prob_eq_pr]
    have hK : ∀ z : Fin n, pr p (fun x : Fin n × Fin n → Bool =>
        ¬ (x (u, z) = true ∧ x (v, z) = true)) ≤ 1 - p ^ 2 := by
      intro z
      have hc := pr_add_not (p := p) (fun x : Fin n × Fin n → Bool =>
        ∀ i ∈ ({(u, z), (v, z)} : Finset (Fin n × Fin n)), x i = true)
      rw [pr_allTrue] at hc
      have heq : pr p (fun x : Fin n × Fin n → Bool => ¬ (x (u, z) = true ∧ x (v, z) = true)) =
          pr p (fun x : Fin n × Fin n → Bool =>
            ¬ ∀ i ∈ ({(u, z), (v, z)} : Finset (Fin n × Fin n)), x i = true) :=
        pr_congr fun x => by simp
      rw [heq]
      have hcard : p ^ 2 ≤ p ^ ({(u, z), (v, z)} : Finset (Fin n × Fin n)).card := by
        have h1 : 1 ≤ ({(u, z), (v, z)} : Finset (Fin n × Fin n)).card :=
          Finset.card_pos.2 ⟨_, Finset.mem_insert_self _ _⟩
        have h2 : ({(u, z), (v, z)} : Finset (Fin n × Fin n)).card ≤ 2 := Finset.card_le_two
        exact pow_le_pow_of_le_one hp hp1 h2
      linarith
    have hind := pr_forall_finset (p := p) (univ : Finset (Fin n))
      (fun z (x : Fin n × Fin n → Bool) => ¬ (x (u, z) = true ∧ x (v, z) = true))
      (fun z => ({(u, z), (v, z)} : Set (Fin n × Fin n)))
      (fun z _ => fun x y hxy => by
        dsimp only
        rw [hxy (u, z) (by simp), hxy (v, z) (by simp)])
      (fun z _ z' _ hzz' => by
        rw [Set.disjoint_left]
        rintro ⟨a, b⟩ h1 h2
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h1 h2
        rcases h1 with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rcases h2 with ⟨-, h⟩ | ⟨-, h⟩ <;>
          exact hzz' h)
    have : pr p (fun x : Fin n × Fin n → Bool => ∀ z, ¬ (x (u, z) = true ∧ x (v, z) = true)) =
        ∏ z : Fin n, pr p (fun x : Fin n × Fin n → Bool =>
          ¬ (x (u, z) = true ∧ x (v, z) = true)) := by
      rw [← hind]; exact pr_congr fun x => by simp
    rw [this]
    calc ∏ z : Fin n, pr p (fun x : Fin n × Fin n → Bool => ¬ (x (u, z) = true ∧ x (v, z) = true))
        ≤ ∏ _z : Fin n, (1 - p ^ 2) :=
          Finset.prod_le_prod₀ (fun z _ => pr_nonneg hp hp1 _) (fun z _ => hK z)
      _ = (1 - p ^ 2) ^ n := by simp
  calc prob p (fun E : Config n => ¬ ∀ u v, ∃ z, rel E u z ∧ rel E v z)
      ≤ prob p (fun E : Config n => ∃ uv ∈ (univ : Finset (Fin n × Fin n)),
          ∀ z, ¬ (E uv.1 z = true ∧ E uv.2 z = true)) := by
        refine prob_mono hp hp1 fun E h => ?_
        simp only [rel, not_forall, not_exists] at h
        obtain ⟨u, v, h⟩ := h
        exact ⟨(u, v), mem_univ _, fun z hz => h z hz⟩
    _ ≤ ∑ uv ∈ (univ : Finset (Fin n × Fin n)), (1 - p ^ 2) ^ n :=
        (prob_exists_le hp hp1 _ _).trans (Finset.sum_le_sum fun uv _ => hpair uv.1 uv.2)
    _ = n ^ 2 * (1 - p ^ 2) ^ n := by simp [Finset.sum_const, Finset.card_univ, sq]

end partA

/-! ## (b) The criterion -/

/-- Conditions (1)–(4) of Proposition 219(b) for `τ = (c, T)` and `σ_x = (c_x, Π)`. -/
def s219Cond (τ : T3) (σx : T2) : Prop :=
  s206PiCond σx.1 σx.2 ∧ (∀ σ ∈ τ.2, t1of σx ∈ σ.2 ∧ σ.2 ⊆ σx.2 ∧ t1of σ ∈ σx.2) ∧
    t1of τ ∈ σx.2

/-- The criterion of Proposition 219(b). -/
def s219Crit (τ : T3) : Prop := ∃ σx ∈ τ.2, s219Cond τ σx

section necessity

variable {W : Type*} {R : W → W → Prop} {V : ℕ → Set W} {x : W}

/-- The 2-type of a central point is `(c_x, Π)`, `Π` the profile. -/
lemma s219_tp2_central (hx : IsCentral R x) : tp2 R V x = (col V x, s206profile R V) := by
  refine Prod.ext rfl ?_
  ext ρ
  rw [mem_tp2, s206_mem_profile]
  exact ⟨fun ⟨w, _, h⟩ => ⟨w, h⟩, fun ⟨w, h⟩ => ⟨w, (hx.2 w).1, h⟩⟩

/-- **S219(b), necessity**, with the parenthetical remark: in a realisation on a frame with a
central point `x`, `σ_x = tp₂(x)` lies in `T`, satisfies (1)–(4), and `Π` is the profile. -/
theorem S219b_nec (hx : IsCentral R x) (r : W) :
    tp2 R V x ∈ (tp3 R V r).2 ∧ s219Cond (tp3 R V r) (tp2 R V x) ∧
      (tp2 R V x).2 = s206profile R V := by
  have htx : t1of (tp2 R V x) = tp1 R V x := t1of_tp2 x
  refine ⟨(mem_tp3 r _).2 ⟨x, (hx.2 r).2, rfl⟩, ⟨?_, fun σ hσ => ?_, ?_⟩, by
    rw [s219_tp2_central hx]⟩
  · rw [s219_tp2_central hx]; exact s206_profile_piCond hx
  · obtain ⟨v, -, rfl⟩ := (mem_tp3 r σ).1 hσ
    refine ⟨?_, fun ρ hρ => ?_, ?_⟩
    · rw [htx]; exact (mem_tp2 v _).2 ⟨x, (hx.2 v).2, rfl⟩
    · obtain ⟨w, -, rfl⟩ := (mem_tp2 v ρ).1 hρ
      rw [s219_tp2_central hx]; exact s206_tp1_mem_profile w
    · rw [t1of_tp2, s219_tp2_central hx]; exact s206_tp1_mem_profile v
  · rw [t1of_tp3, s219_tp2_central hx]; exact s206_tp1_mem_profile r

end necessity

/-! ## (b) Sufficiency: the frame of the proof -/

section construction

variable (τ : T3) (σx : T2)

/-- `S_ρ`: `t_x`, and, if `X_ρ` contains the colour other than `c_x`, all 1-types of `Π` of that
colour. -/
def s219S (ρ : T1) : Finset T1 :=
  if (!σx.1) ∈ ρ.2 then insert (t1of σx) (σx.2.filter fun a => a.1 = !σx.1) else {t1of σx}

/-- `σ_ρ = (c_ρ, S_ρ)`. -/
def s219sig (ρ : T1) : T2 := (ρ.1, s219S σx ρ)

/-- `Σ = T ∪ {σ_ρ : ρ ∈ Π}`. -/
def s219Sig : Finset T2 := τ.2 ∪ σx.2.image (s219sig σx)

/-- The points: `none` is `r`, `some σ` is `v_σ` (`σ ∈ Σ`). -/
abbrev s219Pt := Option {σ // σ ∈ s219Sig τ σx}

/-- The arrows: `x = v_{σ_x}` to and from every point; `v_σ → u_ρ = v_{σ_ρ}` for `ρ ∈ S_σ`;
`r → v_σ` for `σ ∈ T`. -/
def s219R : s219Pt τ σx → s219Pt τ σx → Prop
  | none, none => False
  | none, some b => b.val ∈ τ.2
  | some a, none => a.val = σx
  | some a, some b => a.val = σx ∨ b.val = σx ∨ ∃ ρ ∈ a.val.2, b.val = s219sig σx ρ

/-- The colours. -/
def s219col : s219Pt τ σx → Bool
  | none => τ.1
  | some a => a.val.1

/-- The valuation. -/
def s219V : ℕ → Set (s219Pt τ σx) := fun _ => {u | s219col τ σx u = true}

variable {τ σx}

lemma s219_col (u : s219Pt τ σx) : col (s219V τ σx) u = s219col τ σx u := by
  classical
  cases h : s219col τ σx u <;> simp [col, s219V, h]

lemma s219_sig_mem {ρ : T1} (hρ : ρ ∈ σx.2) : s219sig σx ρ ∈ s219Sig τ σx :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem _ hρ)

lemma s219_T_mem {σ : T2} (hσ : σ ∈ τ.2) : σ ∈ s219Sig τ σx := Finset.mem_union_left _ hσ

lemma s219_not_eq (b c : Bool) (h : b ≠ c) : b = !c := by cases b <;> cases c <;> simp_all

variable (hx : σx ∈ τ.2) (hc : s219Cond τ σx)
include hc

/-- `σ_ρ` has the 1-type `ρ`, contains `t_x`, and lies inside `Π`. -/
lemma s219_sig_props {ρ : T1} (hρ : ρ ∈ σx.2) :
    t1of (s219sig σx ρ) = ρ ∧ t1of σx ∈ (s219sig σx ρ).2 ∧ (s219sig σx ρ).2 ⊆ σx.2 := by
  obtain ⟨⟨h1, h2⟩, -, -⟩ := hc
  obtain ⟨h2a, h2b⟩ := h2 ρ hρ
  refine ⟨Prod.ext rfl ?_, ?_, ?_⟩
  · ext b
    simp only [s219sig, t1of, s206_mem_colSet, s219S]
    constructor
    · rintro ⟨a, ha, rfl⟩
      split_ifs at ha with hn
      · rcases Finset.mem_insert.1 ha with rfl | ha
        · exact h2a
        · rw [(Finset.mem_filter.1 ha).2]; exact hn
      · rw [Finset.mem_singleton.1 ha]; exact h2a
    · intro hb
      by_cases hbc : b = σx.1
      · refine ⟨t1of σx, ?_, hbc.symm⟩
        split_ifs <;> simp [t1of]
      · have hb' := s219_not_eq b σx.1 hbc
        subst hb'
        simp only [hb, ↓reduceIte]
        obtain ⟨a, ha, hab⟩ := (s206_mem_colSet _ _).1 (h2b hb)
        exact ⟨a, Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨ha, hab⟩), hab⟩
  · simp only [s219sig, s219S]; split_ifs <;> simp
  · intro a ha
    simp only [s219sig, s219S] at ha
    split_ifs at ha
    · rcases Finset.mem_insert.1 ha with rfl | ha
      · exact h1
      · exact (Finset.mem_filter.1 ha).1
    · rw [Finset.mem_singleton.1 ha]; exact h1

/-- Every `σ ∈ Σ` contains `t_x`, lies inside `Π`, and has its 1-type in `Π`. -/
lemma s219_Sig_props {σ : T2} (hσ : σ ∈ s219Sig τ σx) :
    t1of σx ∈ σ.2 ∧ σ.2 ⊆ σx.2 ∧ t1of σ ∈ σx.2 := by
  rcases Finset.mem_union.1 hσ with hσ | hσ
  · exact hc.2.1 σ hσ
  · obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.1 hσ
    obtain ⟨e1, e2, e3⟩ := s219_sig_props hc hρ
    exact ⟨e2, e3, by rw [e1]; exact hρ⟩

include hx

/-- The central point `x = v_{σ_x}`. -/
def s219x : s219Pt τ σx := some ⟨σx, s219_T_mem hx⟩

omit hc in
lemma s219_central : IsCentral (s219R τ σx) (s219x hx) := by
  refine ⟨Or.inl rfl, fun u => ?_⟩
  rcases u with _ | a
  · exact ⟨rfl, hx⟩
  · exact ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩

omit hx in
/-- Every point `v_σ` has the 1-type of `σ`. -/
lemma s219_tp1_some (a : {σ // σ ∈ s219Sig τ σx}) :
    tp1 (s219R τ σx) (s219V τ σx) (some a) = t1of a.val := by
  refine Prod.ext (s219_col _) ?_
  ext b
  rw [mem_tp1]
  simp only [t1of, s206_mem_colSet]
  by_cases ha : a.val = σx
  · constructor
    · rintro ⟨w, -, rfl⟩
      rw [s219_col]
      rcases w with _ | w
      · exact ⟨t1of τ, by rw [ha]; exact hc.2.2, rfl⟩
      · exact ⟨t1of w.val, by rw [ha]; exact (s219_Sig_props hc w.property).2.2, rfl⟩
    · rintro ⟨ρ, hρ, rfl⟩
      rw [ha] at hρ
      refine ⟨some ⟨s219sig σx ρ, s219_sig_mem hρ⟩, Or.inl ha, ?_⟩
      rw [s219_col]; rfl
  · constructor
    · rintro ⟨w, hw, rfl⟩
      rw [s219_col]
      rcases w with _ | w
      · exact absurd hw ha
      · rcases hw with hw | hw | ⟨ρ, hρ, hw⟩
        · exact absurd hw ha
        · exact ⟨t1of σx, (s219_Sig_props hc a.property).1, by simp [s219col, hw, t1of]⟩
        · exact ⟨ρ, hρ, by simp [s219col, hw, s219sig]⟩
    · rintro ⟨ρ, hρ, rfl⟩
      have hρ' := (s219_Sig_props hc a.property).2.1 hρ
      refine ⟨some ⟨s219sig σx ρ, s219_sig_mem hρ'⟩, Or.inr (Or.inr ⟨ρ, hρ, rfl⟩), ?_⟩
      rw [s219_col]; rfl

omit hx hc in
/-- `r` has the 1-type `(c, col T)`. -/
lemma s219_tp1_none : tp1 (s219R τ σx) (s219V τ σx) none = t1of τ := by
  refine Prod.ext (s219_col _) ?_
  ext b
  rw [mem_tp1]
  simp only [t1of, s206_mem_colSet]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rcases w with _ | w
    · exact absurd hw id
    · exact ⟨w.val, hw, by rw [s219_col]; rfl⟩
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨some ⟨σ, s219_T_mem hσ⟩, hσ, by rw [s219_col]; rfl⟩

omit hx in
/-- Every point `v_σ` has the 2-type `σ`. -/
lemma s219_tp2_some (a : {σ // σ ∈ s219Sig τ σx}) :
    tp2 (s219R τ σx) (s219V τ σx) (some a) = a.val := by
  refine Prod.ext (s219_col _) ?_
  ext ρ
  rw [mem_tp2]
  by_cases ha : a.val = σx
  · rw [ha]
    constructor
    · rintro ⟨w, -, rfl⟩
      rcases w with _ | w
      · rw [s219_tp1_none]; exact hc.2.2
      · rw [s219_tp1_some hc]; exact (s219_Sig_props hc w.property).2.2
    · intro hρ
      refine ⟨some ⟨s219sig σx ρ, s219_sig_mem hρ⟩, Or.inl ha, ?_⟩
      rw [s219_tp1_some hc]; exact (s219_sig_props hc hρ).1
  · constructor
    · rintro ⟨w, hw, rfl⟩
      rcases w with _ | w
      · exact absurd hw ha
      · rw [s219_tp1_some hc]
        rcases hw with hw | hw | ⟨ρ, hρ, hw⟩
        · exact absurd hw ha
        · rw [hw]; exact (s219_Sig_props hc a.property).1
        · rw [hw, (s219_sig_props hc ((s219_Sig_props hc a.property).2.1 hρ)).1]; exact hρ
    · intro hρ
      have hρ' := (s219_Sig_props hc a.property).2.1 hρ
      refine ⟨some ⟨s219sig σx ρ, s219_sig_mem hρ'⟩, Or.inr (Or.inr ⟨ρ, hρ, rfl⟩), ?_⟩
      rw [s219_tp1_some hc]; exact (s219_sig_props hc hρ').1

omit hx in
/-- `r` has the 3-type `τ`. -/
lemma s219_tp3_none : tp3 (s219R τ σx) (s219V τ σx) none = τ := by
  refine Prod.ext (s219_col _) ?_
  ext σ
  rw [mem_tp3]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rcases w with _ | w
    · exact absurd hw id
    · rw [s219_tp2_some hc]; exact hw
  · intro hσ
    exact ⟨some ⟨σ, s219_T_mem hσ⟩, hσ, s219_tp2_some hc _⟩

omit hx hc in
lemma s219_card : Fintype.card (s219Pt τ σx) ≤ τ.2.card + σx.2.card + 1 := by
  rw [Fintype.card_option, Fintype.card_coe]
  have := (Finset.card_union_le τ.2 (σx.2.image (s219sig σx))).trans
    (Nat.add_le_add_left (Finset.card_image_le) _)
  simp only [s219Sig] at this ⊢
  omega

end construction

/-! ## Transport along a bijection -/

section transport

variable {W W' : Type*} (R : W → W → Prop) (V : ℕ → Set W) (e : W ≃ W')

/-- The frame carried along `e`. -/
def s219tR : W' → W' → Prop := fun a b => R (e.symm a) (e.symm b)

/-- The valuation carried along `e`. -/
def s219tV : ℕ → Set W' := fun a => {u | e.symm u ∈ V a}

variable {R V e}

lemma s219_col_t (u : W) : col (s219tV V e) (e u) = col V u := by
  classical
  simp [col, s219tV]

lemma s219_tpOf_t {α : Type*} [Fintype α] (f : W → α) (f' : W' → α) (hf : ∀ w, f' (e w) = f w)
    (u : W) : tpOf (s219tR R e) (s219tV V e) f' (e u) = tpOf R V f u := by
  refine Prod.ext (s219_col_t u) ?_
  ext a
  rw [mem_tpOf, mem_tpOf]
  constructor
  · rintro ⟨w', hw', rfl⟩
    refine ⟨e.symm w', by simpa [s219tR] using hw', ?_⟩
    rw [← hf, e.apply_symm_apply]
  · rintro ⟨w, hw, rfl⟩
    exact ⟨e w, by simpa [s219tR] using hw, hf w⟩

lemma s219_tp1_t (u : W) : tp1 (s219tR R e) (s219tV V e) (e u) = tp1 R V u :=
  s219_tpOf_t _ _ (fun w => s219_col_t w) u

lemma s219_tp2_t (u : W) : tp2 (s219tR R e) (s219tV V e) (e u) = tp2 R V u :=
  s219_tpOf_t _ _ (fun w => s219_tp1_t w) u

lemma s219_tp3_t (u : W) : tp3 (s219tR R e) (s219tV V e) (e u) = tp3 R V u :=
  s219_tpOf_t _ _ (fun w => s219_tp2_t w) u

lemma s219_central_t {x : W} (hx : IsCentral R x) : IsCentral (s219tR R e) (e x) := by
  refine ⟨by simpa [s219tR] using hx.1, fun u => ?_⟩
  have := hx.2 (e.symm u)
  simpa [s219tR] using this

/-- A realisation on a finite frame gives one on `Fin (card W)`. -/
lemma s219_toFin [Fintype W] {x : W} (hx : IsCentral R x) (r : W) :
    ∃ (G : Fin (Fintype.card W) → Fin (Fintype.card W) → Prop) (V' : ℕ → Set (Fin _))
      (r' : Fin _), (∃ x', IsCentral G x') ∧ tp3 G V' r' = tp3 R V r :=
  ⟨s219tR R (Fintype.equivFin W), s219tV V (Fintype.equivFin W), Fintype.equivFin W r,
    ⟨_, s219_central_t hx⟩, s219_tp3_t r⟩

end transport

/-- Realised by a frame of `𝒞` (on `Fin k`), at some point, under some valuation. -/
def s219Realised (τ : T3) : Prop :=
  ∃ (k : ℕ) (G : Fin k → Fin k → Prop) (V : ℕ → Set (Fin k)) (r : Fin k),
    (∃ x, IsCentral G x) ∧ tp3 G V r = τ

/-- **S219(b), the size bound**: for every `σ_x ∈ T` satisfying (1)–(4) the type is realised on a
frame of `𝒞` with at most `|T| + |Π| + 1` points. -/
theorem S219b_size {τ : T3} {σx : T2} (hx : σx ∈ τ.2) (hc : s219Cond τ σx) :
    ∃ (k : ℕ) (G : Fin k → Fin k → Prop) (V : ℕ → Set (Fin k)) (r : Fin k),
      k ≤ τ.2.card + σx.2.card + 1 ∧ (∃ x, IsCentral G x) ∧ tp3 G V r = τ := by
  classical
  obtain ⟨G, V', r', hcx, ht⟩ := s219_toFin (V := s219V τ σx) (s219_central hx) none
  exact ⟨_, G, V', r', s219_card, hcx, ht.trans (s219_tp3_none hc)⟩

/-- **S219(b)**: `τ` is realised by a frame of `𝒞` iff it satisfies the criterion. -/
theorem S219b (τ : T3) : s219Realised τ ↔ s219Crit τ := by
  constructor
  · rintro ⟨k, G, V, r, ⟨x, hx⟩, rfl⟩
    obtain ⟨h1, h2, -⟩ := S219b_nec (V := V) hx r
    exact ⟨_, h1, h2⟩
  · rintro ⟨σx, hx, hc⟩
    obtain ⟨k, G, V, r, -, hcx, ht⟩ := S219b_size hx hc
    exact ⟨k, G, V, r, hcx, ht⟩

/-! ## (c) Exchange of colours, and the description -/

/-- Realisations are closed under exchanging the colours. -/
lemma s219_realised_exchange {τ : T3} (h : s219Realised τ) : s219Realised (s206ex3 τ) := by
  obtain ⟨k, G, V, r, hcx, rfl⟩ := h
  exact ⟨k, G, s206exV V, r, hcx, s206_tp3_exV r⟩

/-- **S219(c)**: the criterion is closed under exchanging the colours. -/
theorem S219c_exchange (τ : T3) : s219Crit τ ↔ s219Crit (s206ex3 τ) := by
  rw [← S219b, ← S219b]
  refine ⟨s219_realised_exchange, fun h => ?_⟩
  have := s219_realised_exchange h
  rwa [s206_ex3_ex3] at this

/-- The four 1-types `g₀, g₁, d₁, e₀`. -/
def s219four : Finset T1 := {g0, g1, d1, e0}

set_option maxRecDepth 100000 in
/-- With central colour 0, a set satisfying (1), (2) is `{e₀}`, or has `t_x = g₀` and lies inside
`{g₀, g₁, d₁, e₀}` (`decide`). -/
theorem s219_piCond_zero : ∀ P : Finset T1, s206PiCond false P →
    P = {e0} ∨ ((false, colSet P) = g0 ∧ P ⊆ s219four) := by
  decide +kernel

/-- The description for a type with a `σ_x` of colour 0. -/
lemma s219_desc_zero {τ : T3} {σx : T2} (hx : σx ∈ τ.2) (hc : s219Cond τ σx)
    (h0 : σx.1 = false) :
    τ = (false, {(false, {e0})}) ∨
      (t1of σx = g0 ∧ t1of τ ∈ s219four ∧ ∀ σ ∈ τ.2, g0 ∈ σ.2 ∧ σ.2 ⊆ s219four) := by
  obtain ⟨hP, h3, h4⟩ := hc
  have htx : t1of σx = (false, colSet σx.2) := by rw [t1of, h0]
  rw [h0] at hP
  rcases s219_piCond_zero _ hP with hE | ⟨hg, hsub⟩
  · left
    have htxe : t1of σx = e0 := by
      rw [htx, hE]; decide
    have hσ : ∀ σ ∈ τ.2, σ = (false, {e0}) := by
      intro σ hσ
      obtain ⟨a1, a2, a3⟩ := h3 σ hσ
      rw [hE] at a2 a3
      rw [htxe] at a1
      have hS : σ.2 = {e0} := Finset.Subset.antisymm a2 (Finset.singleton_subset_iff.2 a1)
      have hc' : σ.1 = false := by
        have := Finset.mem_singleton.1 a3
        simp only [t1of, e0, Prod.mk.injEq] at this
        exact this.1
      exact Prod.ext hc' hS
    have hT : τ.2 = {(false, {e0})} := by
      refine Finset.eq_singleton_iff_unique_mem.2 ⟨?_, hσ⟩
      rw [← hσ σx hx]; exact hx
    have hc1 : τ.1 = false := by
      have := h4
      rw [hE, t1of, hT] at this
      have := Finset.mem_singleton.1 this
      simp only [e0, Prod.mk.injEq] at this
      exact this.1
    exact Prod.ext hc1 hT
  · right
    rw [htx]
    refine ⟨hg, hsub h4, fun σ hσ => ?_⟩
    obtain ⟨a1, a2, -⟩ := h3 σ hσ
    rw [htx, hg] at a1
    exact ⟨a1, a2.trans hsub⟩

/-- **S219(c), the description**: a type satisfying the criterion is `(0, {(0, {e₀})})`, or its
exchange, or, for itself or for its exchange (the one in which colour 1 can be missed), every
2-type `(c, S)` of `T` has `g₀ ∈ S ⊆ {g₀, g₁, d₁, e₀}`, its own 1-type is among these four, and
some `σ_x` of colour 0 satisfying (1)–(4) has `t_x = g₀` (the central point has the type `g₀`). -/
theorem S219c_desc {τ : T3} (h : s219Crit τ) :
    τ = (false, {(false, {e0})}) ∨ τ = s206ex3 (false, {(false, {e0})}) ∨
      (∃ τ' ∈ ({τ, s206ex3 τ} : Finset T3), (∃ σx ∈ τ'.2, s219Cond τ' σx ∧ σx.1 = false ∧
        t1of σx = g0) ∧ t1of τ' ∈ s219four ∧ ∀ σ ∈ τ'.2, g0 ∈ σ.2 ∧ σ.2 ⊆ s219four) := by
  classical
  obtain ⟨k, G, V, r, ⟨x, hx⟩, hr⟩ := (S219b τ).2 h
  by_cases h0 : col V x = false
  · obtain ⟨m1, m2, -⟩ := S219b_nec (V := V) hx r
    rw [hr] at m1 m2
    have hcol : (tp2 G V x).1 = false := h0
    rcases s219_desc_zero m1 m2 hcol with he | ⟨hg, h4, hall⟩
    · exact Or.inl he
    · exact Or.inr (Or.inr ⟨τ, by simp, ⟨_, m1, m2, hcol, hg⟩, h4, hall⟩)
  · obtain ⟨m1, m2, -⟩ := S219b_nec (V := s206exV V) hx r
    rw [s206_tp3_exV, hr] at m1 m2
    have hcol : (tp2 G (s206exV V) x).1 = false := by
      change col (s206exV V) x = false
      rw [s206_col_exV]; simpa using h0
    rcases s219_desc_zero m1 m2 hcol with he | ⟨hg, h4, hall⟩
    · right; left
      rw [← he, s206_ex3_ex3]
    · exact Or.inr (Or.inr ⟨s206ex3 τ, by simp, ⟨_, m1, m2, hcol, hg⟩, h4, hall⟩)

end Modal.S219
