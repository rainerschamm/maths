import Maths.Random.S147Pool
import Maths.Random.S059Tools

/-!
# S147, part 2: a configuration with a good pool gives a partition

The frame of Theorem 147 (`S147Hyp`): a central point `x` and the non-central points
`y, a, s, c, b`; the absent arrows among them are `a → y`, `c → s`, `c → y`, `s → s`, `s → b`,
`y → s` and possibly `b → y`, `s → y`, the loop at `y`; all other arrows are present.

If `Q_ω` holds (`s073Q`, with `b'` the arrow `s → y` and `ℓ` the loop at `y`) and the failure
event `s147Fail` (with `β` the arrow `b → y`) does not, then the clusters
`P_y = {v}`, `P_s = S`, `P_c = D \ {v}`, `P_b = B_ω` (the pool), and, for the other points
`u ∉ S ∪ D ∪ B_ω`, `P_x` (those with `u → v`) and `P_a` (those without) give an `ℱ`-partition
(Lemma 38, `s059_mapsOnto`).
-/

namespace Modal.Random

open Finset

/-- The hypotheses of Theorem 147. -/
structure S147Hyp {X : Type*} (RF : X → X → Prop) (x y a s c b : X) : Prop where
  points : ∀ t, t = x ∨ t = y ∨ t = a ∨ t = s ∨ t = c ∨ t = b
  central : IsCentral RF x
  distinct : y ≠ a ∧ y ≠ s ∧ y ≠ c ∧ y ≠ b ∧ a ≠ s ∧ a ≠ c ∧ a ≠ b ∧ s ≠ c ∧ s ≠ b ∧ c ≠ b ∧
    x ≠ y ∧ x ≠ a ∧ x ≠ s ∧ x ≠ c ∧ x ≠ b
  ay : ¬ RF a y
  cs : ¬ RF c s
  cy : ¬ RF c y
  ss : ¬ RF s s
  sb : ¬ RF s b
  ys : ¬ RF y s
  /-- No other absent arrows than these and `b → y`, `s → y`, `y → y`. -/
  others : ∀ u w, ¬ RF u w → (u = a ∧ w = y) ∨ (u = c ∧ w = s) ∨ (u = c ∧ w = y) ∨
    (u = s ∧ w = s) ∨ (u = s ∧ w = b) ∨ (u = y ∧ w = s) ∨ (u = b ∧ w = y) ∨ (u = s ∧ w = y) ∨
    (u = y ∧ w = y)

section Partition

variable {X : Type*} {RF : X → X → Prop} {x y a s c b : X} {n : ℕ}

open Classical in
/-- The map of the partition. -/
noncomputable def s147map (x y a s c b : X) (β : Bool) (S D : Finset (Fin n)) (v : Fin n)
    (xs : Fin n × Fin n → Bool) (u : Fin n) : X :=
  if u = v then y else if u ∈ S then s else if u ∈ D then c else
    if u ∈ s147B β S D v xs then b else if xs (u, v) = true then x else a

/-- **A configuration with a good pool gives a partition.** -/
theorem s147_partition (H : S147Hyp RF x y a s c b) {b' ℓ β : Bool}
    (hb' : RF s y ↔ b' = true) (hℓ : RF y y ↔ ℓ = true) (hβ : RF b y ↔ β = true)
    {S D : Finset (Fin n)} {v : Fin n} (hS : S.Nonempty) (hD : Disjoint D S) (hv : v ∈ D)
    (hD2 : 2 ≤ D.card) {xs : Fin n × Fin n → Bool}
    (hQ : s073Q b' ℓ S D v xs) (hF : ¬ s147Fail β S D v xs) :
    MapsOnto (fun u w : Fin n => xs (u, w) = true) RF := by
  classical
  obtain ⟨hya, hys, hyc, hyb, has, hac, hab, hsc, hsb, hcb, hxy, hxa, hxs, hxc, hxb⟩ :=
    H.distinct
  have hvS := s073_v_notMem hD hv
  have hvR : v ∈ S ∪ D := mem_union_right _ hv
  set B := s147B β S D v xs with hBdef
  set f := s147map x y a s c b β S D v xs with hfdef
  have hBR : ∀ u ∈ B, u ∉ S ∪ D := fun u hu => (s147_mem_B.1 hu).1
  have key : ∀ u, (u = v ∧ f u = y) ∨ (u ≠ v ∧ u ∈ S ∧ f u = s) ∨
      (u ≠ v ∧ u ∉ S ∧ u ∈ D ∧ f u = c) ∨ (u ∉ S ∪ D ∧ u ∈ B ∧ f u = b) ∨
      (u ∉ S ∪ D ∧ u ∉ B ∧ xs (u, v) = true ∧ f u = x) ∨
      (u ∉ S ∪ D ∧ u ∉ B ∧ xs (u, v) = false ∧ f u = a) := by
    intro u
    simp only [f, s147map]
    by_cases h1 : u = v
    · simp [h1]
    · by_cases h2 : u ∈ S
      · simp [h1, h2]
      · by_cases h3 : u ∈ D
        · simp [h1, h2, h3]
        · have h4 : u ∉ S ∪ D := by simp [h2, h3]
          by_cases h5 : u ∈ B
          · rw [← hBdef]; simp [h1, h2, h3, h5]
          · rw [← hBdef]
            cases h6 : xs (u, v) <;> simp [h1, h2, h3, h5]
  -- the fibres
  have fy : ∀ u, f u = y ↔ u = v := fun u => by
    rcases key u with ⟨h1, h2⟩ | ⟨h1, -, h2⟩ | ⟨h1, -, -, h2⟩ | ⟨h1, -, h2⟩ |
      ⟨h1, -, -, h2⟩ | ⟨h1, -, -, h2⟩ <;> rw [h2]
    · exact ⟨fun _ => h1, fun _ => rfl⟩
    · exact ⟨fun e => absurd e.symm hys, fun e => absurd e h1⟩
    · exact ⟨fun e => absurd e.symm hyc, fun e => absurd e h1⟩
    · exact ⟨fun e => absurd e.symm hyb, fun e => absurd (e ▸ hvR) h1⟩
    · exact ⟨fun e => absurd e hxy, fun e => absurd (e ▸ hvR) h1⟩
    · exact ⟨fun e => absurd e.symm hya, fun e => absurd (e ▸ hvR) h1⟩
  have fs : ∀ u, f u = s ↔ u ∈ S := fun u => by
    rcases key u with ⟨h1, h2⟩ | ⟨-, h1, h2⟩ | ⟨-, h1, -, h2⟩ | ⟨h1, -, h2⟩ |
      ⟨h1, -, -, h2⟩ | ⟨h1, -, -, h2⟩ <;> rw [h2]
    · subst h1; exact ⟨fun e => absurd e hys, fun e => absurd e hvS⟩
    · exact ⟨fun _ => h1, fun _ => rfl⟩
    · exact ⟨fun e => absurd e.symm hsc, fun e => absurd e h1⟩
    · exact ⟨fun e => absurd e.symm hsb, fun e => absurd (mem_union_left _ e) h1⟩
    · exact ⟨fun e => absurd e hxs, fun e => absurd (mem_union_left _ e) h1⟩
    · exact ⟨fun e => absurd e has, fun e => absurd (mem_union_left _ e) h1⟩
  have fc : ∀ u, f u = c ↔ u ∈ D ∧ u ≠ v := fun u => by
    rcases key u with ⟨h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, -, h1, h2⟩ | ⟨h1, -, h2⟩ |
      ⟨h1, -, -, h2⟩ | ⟨h1, -, -, h2⟩ <;> rw [h2]
    · exact ⟨fun e => absurd e hyc, fun e => absurd h1 e.2⟩
    · exact ⟨fun e => absurd e hsc, fun e => absurd h1 (fun h' => disjoint_left.1 hD e.1 h')⟩
    · exact ⟨fun _ => ⟨h1, h0⟩, fun _ => rfl⟩
    · exact ⟨fun e => absurd e.symm hcb, fun e => absurd (mem_union_right _ e.1) h1⟩
    · exact ⟨fun e => absurd e hxc, fun e => absurd (mem_union_right _ e.1) h1⟩
    · exact ⟨fun e => absurd e hac, fun e => absurd (mem_union_right _ e.1) h1⟩
  have fb : ∀ u, f u = b ↔ u ∈ B := fun u => by
    rcases key u with ⟨h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, -, h1, h2⟩ | ⟨h1, h3, h2⟩ |
      ⟨h1, h3, -, h2⟩ | ⟨h1, h3, -, h2⟩ <;> rw [h2]
    · subst h1; exact ⟨fun e => absurd e hyb, fun e => absurd hvR (hBR _ e)⟩
    · exact ⟨fun e => absurd e hsb, fun e => absurd (mem_union_left _ h1) (hBR _ e)⟩
    · exact ⟨fun e => absurd e hcb, fun e => absurd (mem_union_right _ h1) (hBR _ e)⟩
    · exact ⟨fun _ => h3, fun _ => rfl⟩
    · exact ⟨fun e => absurd e hxb, fun e => absurd e h3⟩
    · exact ⟨fun e => absurd e hab, fun e => absurd e h3⟩
  have fx : ∀ u, f u = x ↔ u ∉ S ∪ D ∧ u ∉ B ∧ xs (u, v) = true := fun u => by
    rcases key u with ⟨h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, -, h1, h2⟩ | ⟨h1, h3, h2⟩ |
      ⟨h1, h3, h4, h2⟩ | ⟨h1, h3, h4, h2⟩ <;> rw [h2]
    · exact ⟨fun e => absurd e.symm hxy, fun e => absurd (h1 ▸ hvR) e.1⟩
    · exact ⟨fun e => absurd e.symm hxs, fun e => absurd (mem_union_left _ h1) e.1⟩
    · exact ⟨fun e => absurd e.symm hxc, fun e => absurd (mem_union_right _ h1) e.1⟩
    · exact ⟨fun e => absurd e.symm hxb, fun e => absurd h3 e.2.1⟩
    · exact ⟨fun _ => ⟨h1, h3, h4⟩, fun _ => rfl⟩
    · exact ⟨fun e => absurd e.symm hxa, fun e => by rw [h4] at e; exact absurd e.2.2 (by simp)⟩
  have fa : ∀ u, f u = a ↔ u ∉ S ∪ D ∧ u ∉ B ∧ xs (u, v) = false := fun u => by
    rcases key u with ⟨h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, -, h1, h2⟩ | ⟨h1, h3, h2⟩ |
      ⟨h1, h3, h4, h2⟩ | ⟨h1, h3, h4, h2⟩ <;> rw [h2]
    · exact ⟨fun e => absurd e hya, fun e => absurd (h1 ▸ hvR) e.1⟩
    · exact ⟨fun e => absurd e.symm has, fun e => absurd (mem_union_left _ h1) e.1⟩
    · exact ⟨fun e => absurd e.symm hac, fun e => absurd (mem_union_right _ h1) e.1⟩
    · exact ⟨fun e => absurd e.symm hab, fun e => absurd h3 e.2.1⟩
    · exact ⟨fun e => absurd e hxa, fun e => by rw [h4] at e; exact absurd e.2.2 (by simp)⟩
    · exact ⟨fun _ => ⟨h1, h3, h4⟩, fun _ => rfl⟩
  -- the failure event fails
  simp only [s147Fail, not_or, not_exists, not_forall, not_not] at hF
  obtain ⟨hF1, hF2, hF3, hF4⟩ := hF
  have hnotB : ∀ w, (∃ t ∈ S, xs (t, w) = true) → w ∉ B := fun w ⟨t, ht, h⟩ hw => by
    rw [(s147_mem_B.1 hw).2.1 t ht] at h; exact Bool.false_ne_true h
  -- (F2), (F3) as clusters
  have hFx : ∀ u, ∃ w, f w = x ∧ xs (u, w) = true := fun u => by
    obtain ⟨w, hw, h1, h2, h3⟩ := hF3 u
    exact ⟨w, (fx w).2 ⟨mem_compl.1 hw, hnotB w h3, h2⟩, h1⟩
  have hFa : ∀ u, ∃ w, f w = a ∧ xs (u, w) = true := fun u => by
    obtain ⟨w, hw, h1, h2, h3⟩ := hF2 u
    exact ⟨w, (fa w).2 ⟨mem_compl.1 hw, hnotB w h3, h2⟩, h1⟩
  have hFb : ∀ u, u ∉ S → ∃ w, f w = b ∧ xs (u, w) = true := fun u hu => by
    by_contra hcon
    refine hF4 u ⟨hu, fun w hw => ?_⟩
    cases h : xs (u, w)
    · rfl
    · exact absurd ⟨w, (fb w).2 hw, h⟩ hcon
  have hFc : ∀ u, ∃ w, f w = c ∧ xs (u, w) = true := fun u => by
    obtain ⟨w, hw, h1⟩ := hF1 u
    have hw' := mem_erase.1 hw
    exact ⟨w, (fc w).2 ⟨hw'.2, hw'.1⟩, by simpa using h1⟩
  -- the pattern
  have hpat : ∀ u ∈ S ∪ D, ∀ w ∈ insert v S, xs (u, w) = s073val b' ℓ S v u w :=
    fun u hu => (hQ u).1 hu
  have hval : ∀ u w, w ∈ S → s073val b' ℓ S v u w = false := fun u w hw => by
    have : w ≠ v := fun e => hvS (e ▸ hw)
    simp [s073val, this]
  refine s059_mapsOnto RF xs f (fun t => univ.filter fun u => f u = t)
    (fun u t => by simp) ?_ ?_ ?_
  · -- non-empty clusters
    intro t
    rcases H.points t with ht | ht | ht | ht | ht | ht <;> rw [ht]
    · obtain ⟨w, hw, -⟩ := hFx v; exact ⟨w, by simp [hw]⟩
    · exact ⟨v, by simp [(fy v).2 rfl]⟩
    · obtain ⟨w, hw, -⟩ := hFa v; exact ⟨w, by simp [hw]⟩
    · obtain ⟨u, hu⟩ := hS
      exact ⟨u, by simp [(fs u).2 hu]⟩
    · have : 1 ≤ (D.erase v).card := by rw [card_erase_of_mem hv]; omega
      obtain ⟨u, hu⟩ := card_pos.1 this
      rw [mem_erase] at hu
      exact ⟨u, by simp [(fc u).2 ⟨hu.2, hu.1⟩]⟩
    · obtain ⟨w, hw, -⟩ := hFb v hvS; exact ⟨w, by simp [hw]⟩
  · -- no arrows where the frame has none
    intro t1 t2 h12 u hu w hw
    simp only [mem_filter, mem_univ, true_and] at hu hw
    subst hu hw
    rcases H.others _ _ h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [(fy w).1 h2]; exact ((fa u).1 h1).2.2
    · have hu := (fc u).1 h1; have hw := (fs w).1 h2
      rw [hpat u (mem_union_right _ hu.1) w (mem_insert_of_mem hw), hval u w hw]
    · have hu := (fc u).1 h1; have hw := (fy w).1 h2
      subst hw
      rw [hpat u (mem_union_right _ hu.1) _ (mem_insert_self _ _)]
      have : u ∉ S := fun e => disjoint_left.1 hD hu.1 e
      simp [s073val, this, hu.2]
    · have hu := (fs u).1 h1; have hw := (fs w).1 h2
      rw [hpat u (mem_union_left _ hu) w (mem_insert_of_mem hw), hval u w hw]
    · have hu := (fs u).1 h1; have hw := (fb w).1 h2
      exact (s147_mem_B.1 hw).2.1 u hu
    · have hu := (fy u).1 h1; have hw := (fs w).1 h2
      subst hu
      rw [hpat _ hvR w (mem_insert_of_mem hw), hval _ w hw]
    · have hu := (fb u).1 h1; have hw := (fy w).1 h2
      subst hw
      have hβf : β = false := by
        cases β
        · rfl
        · exact absurd (hβ.2 rfl) (h1 ▸ h2 ▸ h12)
      rw [(s147_mem_B.1 hu).2.2, hβf]
    · have hu := (fs u).1 h1; have hw := (fy w).1 h2
      subst hw
      rw [hpat u (mem_union_left _ hu) _ (mem_insert_self _ _)]
      have hbf : b' = false := by
        cases b'
        · rfl
        · exact absurd (hb'.2 rfl) (h1 ▸ h2 ▸ h12)
      simp [s073val, hu, hbf]
    · have hu := (fy u).1 h1; have hw := (fy w).1 h2
      subst hu hw
      rw [hpat _ hvR _ (mem_insert_self _ _)]
      have hℓf : ℓ = false := by
        cases ℓ
        · rfl
        · exact absurd (hℓ.2 rfl) (h1 ▸ h2 ▸ h12)
      simp [s073val, hvS, hℓf]
  · -- arrows where the frame has them
    intro t1 t hat u hu
    simp only [mem_filter, mem_univ, true_and] at hu ⊢
    subst hu
    rcases H.points t with ht | ht | ht | ht | ht | ht <;> rw [ht] at hat ⊢
    · exact hFx u
    · -- `t = y`
      by_cases hux : f u = x
      · exact ⟨v, (fy v).2 rfl, ((fx u).1 hux).2.2⟩
      · by_cases hus : f u = s
        · have hRF : RF s y := hus ▸ hat
          have hu := (fs u).1 hus
          refine ⟨v, (fy v).2 rfl, ?_⟩
          rw [hpat u (mem_union_left _ hu) _ (mem_insert_self _ _)]
          simp [s073val, hu, hb'.1 hRF]
        · by_cases huy : f u = y
          · have hRF : RF y y := huy ▸ hat
            have hu := (fy u).1 huy
            subst hu
            refine ⟨u, (fy u).2 rfl, ?_⟩
            rw [hpat _ hvR _ (mem_insert_self _ _)]
            simp [s073val, hvS, hℓ.1 hRF]
          · by_cases hub : f u = b
            · have hRF : RF b y := hub ▸ hat
              refine ⟨v, (fy v).2 rfl, ?_⟩
              rw [(s147_mem_B.1 ((fb u).1 hub)).2.2]
              exact hβ.1 hRF
            · exfalso
              rcases H.points (f u) with e | e | e | e | e | e
              · exact hux e
              · exact huy e
              · exact H.ay (e ▸ hat)
              · exact hus e
              · exact H.cy (e ▸ hat)
              · exact hub e
    · exact hFa u
    · -- `t = s`: only `x`, `a`, `b` see `s`
      have huR : u ∉ S ∪ D := by
        intro huR
        rcases H.points (f u) with e | e | e | e | e | e
        · exact ((fx u).1 e).1 huR
        · exact H.ys (e ▸ hat)
        · exact ((fa u).1 e).1 huR
        · exact H.ss (e ▸ hat)
        · exact H.cs (e ▸ hat)
        · exact hBR u ((fb u).1 e) huR
      have := (hQ u).2 huR
      simp only [s200N, not_forall] at this
      obtain ⟨w, hw, h1⟩ := this
      exact ⟨w, (fs w).2 hw, by simpa using h1⟩
    · exact hFc u
    · -- `t = b`: everyone but `s`
      have huS : u ∉ S := fun h => H.sb (((fs u).2 h) ▸ hat)
      exact hFb u huS

end Partition

end Modal.Random
