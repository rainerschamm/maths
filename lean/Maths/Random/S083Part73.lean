import Maths.Random.S083Part
import Maths.Random.S073Asym
import Maths.Random.S071Prob

/-!
# S83, part 2: case (b), the configurations of Theorem 73 with further points

The hypotheses of Theorem 83 (b) (`S083bHyp`): as `S083Hyp`, but `y → c`, `y ↛ s` and `c ↛ y`.
A configuration of Theorem 73 (`ω = (S, D, v)`, `s073Q`, the class `C = D \ {v}`), on the event
that it does not fail (`s073Fail`) and on the event `s083Ev` with `M > |S ∪ D|`, gives an
`ℱ`-partition (`s083b_partition`): the clusters of Theorem 73 for `y, s, c`, and for the further
points the cells inside the blocks, exactly as in part (a) (`s083map`).
-/

namespace Modal.Random

open Finset Filter Topology

/-- The hypotheses of Theorem 83 (b). -/
structure S083bHyp {X : Type*} {r : ℕ} (RF : X → X → Prop) (x y h s c : X) (b : Fin r → X) :
    Prop where
  points : ∀ t, t = x ∨ t = y ∨ t = h ∨ t = s ∨ t = c ∨ ∃ i, t = b i
  central : IsCentral RF x
  distinct : y ≠ h ∧ y ≠ s ∧ y ≠ c ∧ h ≠ s ∧ h ≠ c ∧ s ≠ c ∧ x ≠ y ∧ x ≠ h ∧ x ≠ s ∧ x ≠ c
  b_inj : Function.Injective b
  b_ne : ∀ i, b i ≠ x ∧ b i ≠ y ∧ b i ≠ h ∧ b i ≠ s ∧ b i ≠ c
  /-- `h` is a host for `y`. -/
  host : s017IsHost RF x h y
  /-- Among the points other than `y`, the only absent arrows are `c → s` and the loop at `s`. -/
  compl : ∀ u v, u ≠ y → v ≠ y → (¬ RF u v ↔ (u = c ∧ v = s) ∨ (u = s ∧ v = s))
  /-- (b): `y → c`, `y ↛ s`, `c ↛ y`. -/
  yb : RF y c ∧ ¬ RF y s ∧ ¬ RF c y

section Frame

variable {X : Type*} {r : ℕ} {RF : X → X → Prop} {x y h s c : X} {b : Fin r → X}

/-- The hypotheses of Theorem 71 hold (`N_s = {s, c, y}`, everything sees `c`, `c ↛ y`). -/
theorem s083b_hyp71 (H : S083bHyp RF x y h s c b) : S071Hyp RF s c y := by
  obtain ⟨hyh, hys, hyc, hhs, hhc, hsc, hxy, hxh, hxs, hxc⟩ := H.distinct
  refine ⟨hsc, hys.symm, hyc.symm, fun t => ?_, fun t => ?_, H.yb.2.2⟩
  · by_cases ht : t = y
    · subst ht; exact ⟨fun _ => Or.inr (Or.inr rfl), fun _ => H.yb.2.1⟩
    · rw [H.compl t s ht hys.symm]
      constructor
      · rintro (⟨e, -⟩ | ⟨e, -⟩)
        · exact Or.inr (Or.inl e)
        · exact Or.inl e
      · rintro (e | e | e)
        · exact Or.inr ⟨e, rfl⟩
        · exact Or.inl ⟨e, rfl⟩
        · exact absurd e ht
  · by_cases ht : t = y
    · subst ht; exact H.yb.1
    · by_contra hn
      rcases (H.compl t c ht hyc.symm).1 hn with ⟨-, e⟩ | ⟨-, e⟩
      · exact hsc e.symm
      · exact hsc e.symm

lemma s083b_noArrow (H : S083bHyp RF x y h s c b) {a d : X} (had : ¬ RF a d) :
    (a = c ∧ d = s) ∨ (a = s ∧ d = s) ∨ a = y ∨ d = y := by
  by_cases ha : a = y
  · exact Or.inr (Or.inr (Or.inl ha))
  by_cases hd : d = y
  · exact Or.inr (Or.inr (Or.inr hd))
  rcases (H.compl a d ha hd).1 had with h1 | h1
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)

end Frame

section Partition

variable {X : Type*} {r : ℕ} {RF : X → X → Prop} {x y h s c : X} {b : Fin r → X} {n : ℕ}

-- one long case analysis
set_option maxHeartbeats 1000000 in
/-- **A configuration of Theorem 73 gives a partition** (Theorem 83 (b)). -/
theorem s083b_partition (H : S083bHyp RF x y h s c b) {b₁ ℓ : Bool} (hb₁ : RF s y ↔ b₁ = true)
    (hℓ : RF y y ↔ ℓ = true) {β γ : Fin r → Bool}
    (hβ : ∀ i, RF (b i) y ↔ β i = true) (hγ : ∀ i, RF y (b i) ↔ γ i = true)
    {S D : Finset (Fin n)} {v : Fin n} (hS : S.Nonempty) (hD : Disjoint D S) (hvD : v ∈ D)
    (hD2 : 2 ≤ D.card) {M : ℕ} (hM : (S ∪ D).card < M) {xs : Fin n × Fin n → Bool}
    (hQ : s073Q b₁ ℓ S D v xs) (hF : ¬ s073Fail S D v xs) (hE : s083Ev r M xs) :
    MapsOnto (fun u w : Fin n => xs (u, w) = true) RF := by
  classical
  obtain ⟨hyh, hys, hyc, hhs, hhc, hsc, hxy, hxh, hxs, hxc⟩ := H.distinct
  set C := D.erase v with hC
  have hvS : v ∉ S := s073_v_notMem hD hvD
  have hvC : v ∉ C := Finset.notMem_erase v D
  have d01 : Disjoint S C := Finset.disjoint_left.2 fun u hu hu' =>
    Finset.disjoint_left.1 hD (Finset.mem_of_mem_erase hu') hu
  have hCD : C ⊆ D := Finset.erase_subset v D
  have hSCD : S ∪ C ⊆ S ∪ D := Finset.union_subset_union le_rfl hCD
  have hTc : (S ∪ C).card < M := lt_of_le_of_lt (card_le_card hSCD) hM
  have key := s083_key (x := x) (y := y) (h := h) (s := s) (c := c) (b := b) β γ S C v xs
  set f := s083map x y h s c b β γ S C v xs with hfdef
  -- the characterisations (as in part (a))
  have fy : ∀ u, f u = y ↔ u = v := fun u => by
    rcases key u with ⟨e1, e2⟩ | ⟨e1, -, e2⟩ | ⟨e1, -, -, e2⟩ | ⟨e1, -, i, -, -, -, e2⟩ |
      ⟨e1, -, -, -, e2⟩ | ⟨e1, -, -, -, e2⟩ <;> rw [e2]
    · exact ⟨fun _ => e1, fun _ => rfl⟩
    · exact ⟨fun e => absurd e.symm hys, fun e => absurd e e1⟩
    · exact ⟨fun e => absurd e.symm hyc, fun e => absurd e e1⟩
    · exact ⟨fun e => absurd e (H.b_ne i).2.1, fun e => absurd e e1⟩
    · exact ⟨fun e => absurd e hxy, fun e => absurd e e1⟩
    · exact ⟨fun e => absurd e.symm hyh, fun e => absurd e e1⟩
  have fs : ∀ u, f u = s ↔ u ∈ S := fun u => by
    rcases key u with ⟨e1, e2⟩ | ⟨-, e1, e2⟩ | ⟨-, e1, -, e2⟩ | ⟨-, e1, i, -, -, -, e2⟩ |
      ⟨-, e1, -, -, e2⟩ | ⟨-, e1, -, -, e2⟩ <;> rw [e2]
    · subst e1; exact ⟨fun e => absurd e hys, fun e => absurd e hvS⟩
    · exact ⟨fun _ => e1, fun _ => rfl⟩
    · exact ⟨fun e => absurd e.symm hsc, fun e => absurd e e1⟩
    · exact ⟨fun e => absurd e (H.b_ne i).2.2.2.1,
        fun e => absurd (Finset.mem_union_left _ e) e1⟩
    · exact ⟨fun e => absurd e hxs, fun e => absurd (Finset.mem_union_left _ e) e1⟩
    · exact ⟨fun e => absurd e hhs, fun e => absurd (Finset.mem_union_left _ e) e1⟩
  have fc : ∀ u, f u = c ↔ u ∈ C := fun u => by
    rcases key u with ⟨e1, e2⟩ | ⟨-, e1, e2⟩ | ⟨-, -, e1, e2⟩ | ⟨-, e1, i, -, -, -, e2⟩ |
      ⟨-, e1, -, -, e2⟩ | ⟨-, e1, -, -, e2⟩ <;> rw [e2]
    · subst e1; exact ⟨fun e => absurd e hyc, fun e => absurd e hvC⟩
    · exact ⟨fun e => absurd e hsc, fun e => absurd e1 (fun h' =>
        Finset.disjoint_left.1 d01 h' e)⟩
    · exact ⟨fun _ => e1, fun _ => rfl⟩
    · exact ⟨fun e => absurd e (H.b_ne i).2.2.2.2,
        fun e => absurd (Finset.mem_union_right _ e) e1⟩
    · exact ⟨fun e => absurd e hxc, fun e => absurd (Finset.mem_union_right _ e) e1⟩
    · exact ⟨fun e => absurd e hhc, fun e => absurd (Finset.mem_union_right _ e) e1⟩
  have fb : ∀ u i, f u = b i ↔ u ≠ v ∧ u ∉ S ∪ C ∧ s083g r u = some i ∧ xs (u, v) = β i ∧
      xs (v, u) = γ i := fun u i => by
    rcases key u with ⟨e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, -, e1, e2⟩ | ⟨e0, e1, j, g1, g2, g3, e2⟩ |
      ⟨e0, e1, e3, -, e2⟩ | ⟨e0, e1, e3, -, e2⟩ <;> rw [e2]
    · exact ⟨fun e => absurd e.symm (H.b_ne i).2.1, fun e => absurd e1 e.1⟩
    · exact ⟨fun e => absurd e.symm (H.b_ne i).2.2.2.1,
        fun e => absurd (Finset.mem_union_left _ e1) e.2.1⟩
    · exact ⟨fun e => absurd e.symm (H.b_ne i).2.2.2.2,
        fun e => absurd (Finset.mem_union_right _ e1) e.2.1⟩
    · constructor
      · intro e; have := H.b_inj e; subst this; exact ⟨e0, e1, g1, g2, g3⟩
      · rintro ⟨-, -, g1', -, -⟩; rw [g1] at g1'; cases g1'; rfl
    · exact ⟨fun e => absurd e.symm (H.b_ne i).1, fun e => absurd ⟨i, e.2.2.1, e.2.2.2⟩ e3⟩
    · exact ⟨fun e => absurd e.symm (H.b_ne i).2.2.1, fun e => absurd ⟨i, e.2.2.1, e.2.2.2⟩ e3⟩
  have fx : ∀ u, f u = x ↔ u ≠ v ∧ u ∉ S ∪ C ∧ ¬ s083In β γ v xs u ∧ xs (u, v) = true :=
      fun u => by
    rcases key u with ⟨e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, -, e1, e2⟩ | ⟨e0, e1, j, g1, g2, g3, e2⟩ |
      ⟨e0, e1, e3, e4, e2⟩ | ⟨e0, e1, e3, e4, e2⟩ <;> rw [e2]
    · exact ⟨fun e => absurd e.symm hxy, fun e => absurd e1 e.1⟩
    · exact ⟨fun e => absurd e.symm hxs, fun e => absurd (Finset.mem_union_left _ e1) e.2.1⟩
    · exact ⟨fun e => absurd e.symm hxc, fun e => absurd (Finset.mem_union_right _ e1) e.2.1⟩
    · exact ⟨fun e => absurd e (H.b_ne j).1, fun e => absurd ⟨j, g1, g2, g3⟩ e.2.2.1⟩
    · exact ⟨fun _ => ⟨e0, e1, e3, e4⟩, fun _ => rfl⟩
    · exact ⟨fun e => absurd e.symm hxh, fun e => by rw [e4] at e; exact absurd e.2.2.2 (by simp)⟩
  have fh : ∀ u, f u = h ↔ u ≠ v ∧ u ∉ S ∪ C ∧ ¬ s083In β γ v xs u ∧ xs (u, v) = false :=
      fun u => by
    rcases key u with ⟨e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, -, e1, e2⟩ | ⟨e0, e1, j, g1, g2, g3, e2⟩ |
      ⟨e0, e1, e3, e4, e2⟩ | ⟨e0, e1, e3, e4, e2⟩ <;> rw [e2]
    · exact ⟨fun e => absurd e hyh, fun e => absurd e1 e.1⟩
    · exact ⟨fun e => absurd e.symm hhs, fun e => absurd (Finset.mem_union_left _ e1) e.2.1⟩
    · exact ⟨fun e => absurd e.symm hhc, fun e => absurd (Finset.mem_union_right _ e1) e.2.1⟩
    · exact ⟨fun e => absurd e (H.b_ne j).2.2.1, fun e => absurd ⟨j, g1, g2, g3⟩ e.2.2.1⟩
    · exact ⟨fun e => absurd e hxh, fun e => by rw [e4] at e; exact absurd e.2.2.2 (by simp)⟩
    · exact ⟨fun _ => ⟨e0, e1, e3, e4⟩, fun _ => rfl⟩
  -- the prescribed arrows (Theorem 73's pattern)
  have hvR : v ∈ S ∪ D := Finset.mem_union_right _ hvD
  have hpat : ∀ u ∈ S ∪ D, ∀ a ∈ insert v S, xs (u, a) = s073val b₁ ℓ S v u a :=
    fun u hu => (hQ u).1 hu
  have hpatS : ∀ u ∈ S ∪ D, ∀ w ∈ S, xs (u, w) = false := by
    intro u hu w hw
    rw [hpat u hu w (Finset.mem_insert_of_mem hw)]
    have : w ≠ v := fun e => hvS (e ▸ hw)
    simp [s073val, this]
  have hSv : ∀ u ∈ S, xs (u, v) = b₁ := by
    intro u hu
    rw [hpat u (Finset.mem_union_left _ hu) v (Finset.mem_insert_self _ _)]
    simp [s073val, hu]
  have hCv : ∀ u ∈ C, xs (u, v) = false := by
    intro u hu
    have huD : u ∈ D := hCD hu
    have huS : u ∉ S := fun e => Finset.disjoint_left.1 hD huD e
    have huv : u ≠ v := (Finset.mem_erase.1 hu).1
    rw [hpat u (Finset.mem_union_right _ huD) v (Finset.mem_insert_self _ _)]
    simp [s073val, huS, huv]
  have hloop : xs (v, v) = ℓ := by
    rw [hpat v hvR v (Finset.mem_insert_self _ _)]
    simp [s073val, hvS]
  -- the failure event fails: every point sends an arrow into `C`
  have hintoC : ∀ w, ∃ a ∈ C, xs (w, a) = true := by
    intro w
    simp only [s073Fail, not_or, not_exists, not_forall] at hF
    obtain ⟨a, ha, h1⟩ := hF.1 w
    exact ⟨a, ha, by simpa using h1⟩
  -- points of `W₀` are in no cell
  have hW0 : ∀ z : Fin n, z.val % (r + 1) = 0 → ¬ s083In β γ v xs z := by
    rintro z hz ⟨i, hi, -⟩
    rw [s083_g_some] at hi; omega
  -- a point outside `S ∪ D`
  have hout : ∀ z, z ∉ S ∪ D → z ≠ v ∧ z ∉ S ∪ C := fun z hz =>
    ⟨fun e => hz (e ▸ hvR), fun e => hz (hSCD e)⟩
  -- successors in the clusters
  have hsuccxh : ∀ w (β' : Bool), ∃ z, z ≠ v ∧ z ∉ S ∪ C ∧ ¬ s083In β γ v xs z ∧
      xs (z, v) = β' ∧ xs (w, z) = true := by
    intro w β'
    by_cases hw : w = v
    · subst hw
      obtain ⟨z, hz, hzT⟩ := s064_exists_out ((hE w w 0 (by omega) β' true).2) hM
      simp only [mem_filter, mem_univ, true_and] at hz
      exact ⟨z, hz.1, (hout z hzT).2, hW0 z hz.2.1, hz.2.2.2, hz.2.2.1⟩
    · obtain ⟨z, hz, hzT⟩ := s064_exists_out ((hE v w 0 (by omega) β' true).1 hw) hM
      simp only [mem_filter, mem_univ, true_and] at hz
      exact ⟨z, hz.1, (hout z hzT).2, hW0 z hz.2.2.1, hz.2.2.2.2.1, hz.2.2.2.1⟩
  have hsuccx : ∀ w, ∃ z, f z = x ∧ xs (w, z) = true := fun w => by
    obtain ⟨z, h1', h2', h3, h4, h5⟩ := hsuccxh w true
    exact ⟨z, (fx z).2 ⟨h1', h2', h3, h4⟩, h5⟩
  have hsucch : ∀ w, ∃ z, f z = h ∧ xs (w, z) = true := fun w => by
    obtain ⟨z, h1', h2', h3, h4, h5⟩ := hsuccxh w false
    exact ⟨z, (fh z).2 ⟨h1', h2', h3, h4⟩, h5⟩
  have hsuccb : ∀ (i : Fin r) w, (w = v → γ i = true) → ∃ z, f z = b i ∧ xs (w, z) = true := by
    intro i w hwγ
    have hi : i.val + 1 < r + 1 := by omega
    by_cases hw : w = v
    · subst hw
      have hg := hwγ rfl
      obtain ⟨z, hz, hzT⟩ := s064_exists_out ((hE w w (i.val + 1) hi (β i) true).2) hM
      simp only [mem_filter, mem_univ, true_and] at hz
      refine ⟨z, (fb z i).2 ⟨hz.1, (hout z hzT).2, s083_g_some.2 hz.2.1, hz.2.2.2, ?_⟩,
        hz.2.2.1⟩
      rw [hz.2.2.1, hg]
    · obtain ⟨z, hz, hzT⟩ := s064_exists_out ((hE v w (i.val + 1) hi (β i) (γ i)).1 hw) hM
      simp only [mem_filter, mem_univ, true_and] at hz
      exact ⟨z, (fb z i).2 ⟨hz.1, (hout z hzT).2, s083_g_some.2 hz.2.2.1, hz.2.2.2.2.1,
        hz.2.2.2.2.2⟩, hz.2.2.2.1⟩
  obtain ⟨w₀, hw₀⟩ := hS
  have hw₀v : w₀ ≠ v := fun e => hvS (e ▸ hw₀)
  refine s059_mapsOnto RF xs f (fun t => univ.filter fun u => f u = t)
    (fun u t => by simp) ?_ ?_ ?_
  · -- nonempty clusters
    intro t
    rcases H.points t with ht | ht | ht | ht | ht | ⟨i, ht⟩ <;> rw [ht]
    · obtain ⟨z, hz, -⟩ := hsuccx v
      exact ⟨z, by simp [hz]⟩
    · exact ⟨v, by simp [(fy v).2 rfl]⟩
    · obtain ⟨z, hz, -⟩ := hsucch v
      exact ⟨z, by simp [hz]⟩
    · exact ⟨w₀, by simp [(fs w₀).2 hw₀]⟩
    · obtain ⟨u, hu⟩ := hintoC v
      exact ⟨u, by simp [(fc u).2 hu.1]⟩
    · obtain ⟨z, hz, -⟩ := hsuccb i w₀ (fun e => absurd e hw₀v)
      exact ⟨z, by simp [hz]⟩
  · -- no arrows where the frame has none
    intro a d had u hu w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hw
    subst hu hw
    rcases s083b_noArrow H had with ⟨e1, e2⟩ | ⟨e1, e2⟩ | e1 | e2
    · exact hpatS u (Finset.mem_union_right _ (hCD ((fc u).1 e1))) w ((fs w).1 e2)
    · exact hpatS u (Finset.mem_union_left _ ((fs u).1 e1)) w ((fs w).1 e2)
    · -- `f u = y`: `u = v`
      have hu := (fy u).1 e1
      subst hu
      rcases key w with ⟨g1, g2⟩ | ⟨-, g1, g2⟩ | ⟨-, -, -, g2⟩ | ⟨-, -, i, -, -, g3, g2⟩ |
        ⟨-, -, -, -, g2⟩ | ⟨-, -, -, -, g2⟩
      · subst g1; rw [hloop]
        cases hl : ℓ
        · rfl
        · exact absurd (hℓ.2 hl) (by simp only [e1, g2] at had; exact had)
      · exact hpatS u hvR w g1
      · exact absurd H.yb.1 (by simp only [e1, g2] at had; exact had)
      · rw [g3]
        cases hg : γ i
        · rfl
        · exact absurd ((hγ i).2 hg) (by simp only [e1, g2] at had; exact had)
      · exact absurd ((H.central.2 y).2) (by simp only [e1, g2] at had; exact had)
      · exact absurd (H.host.2.2.2.2.2 y H.distinct.2.2.2.2.2.2.1.symm)
          (by simp only [e1, g2] at had; exact had)
    · -- `f w = y`: `w = v`
      have hw := (fy w).1 e2
      subst hw
      rcases key u with ⟨g1, g2⟩ | ⟨-, g1, g2⟩ | ⟨-, g0, g1, g2⟩ | ⟨-, -, i, -, g3, -, g2⟩ |
        ⟨-, -, -, -, g2⟩ | ⟨-, -, -, g3, g2⟩
      · subst g1; rw [hloop]
        cases hl : ℓ
        · rfl
        · exact absurd (hℓ.2 hl) (by simp only [e2, g2] at had; exact had)
      · rw [hSv u g1]
        cases hb : b₁
        · rfl
        · exact absurd (hb₁.2 hb) (by simp only [e2, g2] at had; exact had)
      · exact hCv u g1
      · rw [g3]
        cases hg : β i
        · rfl
        · exact absurd ((hβ i).2 hg) (by simp only [e2, g2] at had; exact had)
      · exact absurd ((H.central.2 y).1) (by simp only [e2, g2] at had; exact had)
      · exact g3
  · -- arrows where the frame has them
    intro a t hat u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    subst hu
    rcases H.points t with ht | ht | ht | ht | ht | ⟨i, ht⟩ <;> rw [ht] at hat ⊢
    · exact hsuccx u
    · -- `t = y`
      refine ⟨v, (fy v).2 rfl, ?_⟩
      rcases key u with ⟨g1, g2⟩ | ⟨-, g1, g2⟩ | ⟨-, g0, g1, g2⟩ | ⟨-, -, i, -, g3, -, g2⟩ |
        ⟨-, -, -, g3, -⟩ | ⟨-, -, -, -, g2⟩
      · rw [g2] at hat; rw [g1, hloop]; exact hℓ.1 hat
      · rw [g2] at hat; rw [hSv u g1]; exact hb₁.1 hat
      · rw [g2] at hat; exact absurd hat H.yb.2.2
      · rw [g2] at hat; rw [g3]; exact (hβ i).1 hat
      · exact g3
      · rw [g2] at hat; exact absurd hat H.host.2.2.2.1
    · exact hsucch u
    · -- `t = s`: only points outside `S ∪ D` see `s`
      have huR : u ∉ S ∪ D := by
        intro huR
        rcases key u with ⟨g1, g2⟩ | ⟨-, g1, g2⟩ | ⟨-, -, g1, g2⟩ | ⟨g0, g1, -⟩ |
          ⟨g0, g1, -⟩ | ⟨g0, g1, -⟩
        · rw [g2] at hat; exact H.yb.2.1 hat
        · rw [g2] at hat
          exact ((H.compl s s hys.symm hys.symm).2 (Or.inr ⟨rfl, rfl⟩)) hat
        · rw [g2] at hat
          exact ((H.compl c s hyc.symm hys.symm).2 (Or.inl ⟨rfl, rfl⟩)) hat
        all_goals
          rcases mem_union.1 huR with h' | h'
          · exact g1 (Finset.mem_union_left _ h')
          · exact g1 (Finset.mem_union_right _ (Finset.mem_erase.2 ⟨g0, h'⟩))
      have := (hQ u).2 huR
      simp only [s200N, not_forall] at this
      obtain ⟨w, hw, h1⟩ := this
      exact ⟨w, (fs w).2 hw, by simpa using h1⟩
    · obtain ⟨w, hw, hx⟩ := hintoC u
      exact ⟨w, (fc w).2 hw, hx⟩
    · -- `t = bᵢ`
      refine hsuccb i u fun e => ?_
      rw [e, (fy v).2 rfl] at hat
      exact (hγ i).1 hat

end Partition

end Modal.Random
