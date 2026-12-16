import Maths.Random.S073Rows
import Maths.Statements.S071

/-!
# S73, part 5: a configuration gives a partition

For a frame with the hypotheses (O1)–(O3) of Theorem 73 (`S073Hyp`), with `b` the arrow
`s → y` and `ℓ` the loop at `y`: if `Q_ω` holds and the failure event does not, the clusters
`P_y = {v}`, `P_s = S`, `P_c = D \ {v}`, `P_x` = the points outside `R` with an arrow to `v` and
`P_h` = those without give an `ℱ`-partition (Lemma 38, `s059_mapsOnto`).
-/

namespace Modal.Random

open Finset

section Frame

variable {X : Type*} {RF : X → X → Prop} {x y h s c : X}

/-- The absent arrows of the frame. -/
lemma s073_noArrow (H : S073Hyp RF x y h s c) {a b : X} (hab : ¬ RF a b) :
    (a = h ∧ b = y) ∨ (a = c ∧ b = s) ∨ (a = s ∧ b = s) ∨ (a = y ∧ b = s) ∨
      (a = c ∧ b = y) ∨ (a = s ∧ b = y) ∨ (a = y ∧ b = y) := by
  obtain ⟨hyh, hys, hyc, hhs, hhc, hsc, hxy, hxh, hxs, hxc⟩ := H.distinct
  have cen := H.central
  obtain ⟨-, -, -, hhy, hhi, hih⟩ := H.o1
  have o2 := H.o2
  obtain ⟨hyc', hys', hcy'⟩ := H.o3
  have hx : a ≠ x := fun e => hab (e ▸ (cen.2 b).1)
  rcases H.points b with hb | hb | hb | hb | hb <;> rw [hb] at hab ⊢
  · exact absurd ((cen.2 a).2) hab
  · rcases H.points a with ha | ha | ha | ha | ha <;> rw [ha] at hab hx ⊢
    · exact absurd rfl hx
    · tauto
    · tauto
    · tauto
    · tauto
  · exact absurd (hih a hx) hab
  · rcases H.points a with ha | ha | ha | ha | ha <;> rw [ha] at hab hx ⊢
    · exact absurd rfl hx
    · tauto
    · exfalso
      rcases (o2 h s (Or.inl rfl) (Or.inr (Or.inl rfl))).1 hab with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact hhc h1
      · exact hhs h1
    · tauto
    · tauto
  · exfalso
    rcases H.points a with ha | ha | ha | ha | ha <;> rw [ha] at hab hx
    · exact hx rfl
    · exact hab hyc'
    · rcases (o2 h c (Or.inl rfl) (Or.inr (Or.inr rfl))).1 hab with ⟨-, h1⟩ | ⟨-, h1⟩
      · exact hsc h1.symm
      · exact hsc h1.symm
    · rcases (o2 s c (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))).1 hab with ⟨h1, -⟩ | ⟨-, h1⟩
      · exact hsc h1
      · exact hsc h1.symm
    · rcases (o2 c c (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl))).1 hab with ⟨-, h1⟩ | ⟨h1, -⟩
      · exact hsc h1.symm
      · exact hsc h1.symm

end Frame

section Partition

variable {X : Type*} {RF : X → X → Prop} {x y h s c : X} {n : ℕ}

open Classical in
/-- The map of the partition. -/
noncomputable def s073map (x y h s c : X) (S D : Finset (Fin n)) (v : Fin n)
    (xs : Fin n × Fin n → Bool) (u : Fin n) : X :=
  if u = v then y else if u ∈ S then s else if u ∈ D then c else if xs (u, v) = true then x
    else h

/-- **A configuration gives a partition.** -/
theorem s073_partition (H : S073Hyp RF x y h s c) {b ℓ : Bool} (hb : RF s y ↔ b = true)
    (hℓ : RF y y ↔ ℓ = true) {S D : Finset (Fin n)} {v : Fin n} (hS : S.Nonempty)
    (hD : Disjoint D S) (hv : v ∈ D) (hD2 : 2 ≤ D.card) {xs : Fin n × Fin n → Bool}
    (hQ : s073Q b ℓ S D v xs) (hF : ¬ s073Fail S D v xs) :
    MapsOnto (fun u w : Fin n => xs (u, w) = true) RF := by
  classical
  obtain ⟨hyh, hys, hyc, hhs, hhc, hsc, hxy, hxh, hxs, hxc⟩ := H.distinct
  have hvS := s073_v_notMem hD hv
  set f := s073map x y h s c S D v xs with hfdef
  have hvR : v ∈ S ∪ D := Finset.mem_union_right _ hv
  -- what `f` says
  have key : ∀ u, (u = v ∧ f u = y) ∨ (u ≠ v ∧ u ∈ S ∧ f u = s) ∨
      (u ≠ v ∧ u ∉ S ∧ u ∈ D ∧ f u = c) ∨ (u ∉ S ∪ D ∧ xs (u, v) = true ∧ f u = x) ∨
      (u ∉ S ∪ D ∧ xs (u, v) = false ∧ f u = h) := by
    intro u
    simp only [f, s073map]
    by_cases h1 : u = v
    · simp [h1]
    · by_cases h2 : u ∈ S
      · simp [h1, h2]
      · by_cases h3 : u ∈ D
        · simp [h1, h2, h3]
        · cases h4 : xs (u, v) <;> simp [h1, h2, h3]
  have fy : ∀ u, f u = y ↔ u = v := fun u => by
    rcases key u with ⟨h1, h2⟩ | ⟨h1, -, h2⟩ | ⟨h1, -, -, h2⟩ | ⟨h1, -, h2⟩ | ⟨h1, -, h2⟩ <;>
      rw [h2]
    · exact ⟨fun _ => h1, fun _ => rfl⟩
    · exact ⟨fun e => absurd e.symm hys, fun e => absurd e h1⟩
    · exact ⟨fun e => absurd e.symm hyc, fun e => absurd e h1⟩
    · exact ⟨fun e => absurd e hxy, fun e => absurd (e ▸ hvR) h1⟩
    · exact ⟨fun e => absurd e.symm hyh, fun e => absurd (e ▸ hvR) h1⟩
  have fs : ∀ u, f u = s ↔ u ∈ S := fun u => by
    rcases key u with ⟨h1, h2⟩ | ⟨-, h1, h2⟩ | ⟨-, h1, -, h2⟩ | ⟨h1, -, h2⟩ | ⟨h1, -, h2⟩ <;>
      rw [h2]
    · subst h1; exact ⟨fun e => absurd e hys, fun e => absurd e hvS⟩
    · exact ⟨fun _ => h1, fun _ => rfl⟩
    · exact ⟨fun e => absurd e.symm hsc, fun e => absurd e h1⟩
    · exact ⟨fun e => absurd e hxs, fun e => absurd (Finset.mem_union_left _ e) h1⟩
    · exact ⟨fun e => absurd e hhs, fun e => absurd (Finset.mem_union_left _ e) h1⟩
  have fc : ∀ u, f u = c ↔ u ∈ D ∧ u ≠ v := fun u => by
    rcases key u with ⟨h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, -, h1, h2⟩ | ⟨h1, -, h2⟩ | ⟨h1, -, h2⟩ <;>
      rw [h2]
    · exact ⟨fun e => absurd e hyc, fun e => absurd h1 e.2⟩
    · exact ⟨fun e => absurd e hsc, fun e => absurd h1 (fun h' =>
        Finset.disjoint_left.1 hD e.1 h')⟩
    · exact ⟨fun _ => ⟨h1, h0⟩, fun _ => rfl⟩
    · exact ⟨fun e => absurd e hxc, fun e => absurd (Finset.mem_union_right _ e.1) h1⟩
    · exact ⟨fun e => absurd e hhc, fun e => absurd (Finset.mem_union_right _ e.1) h1⟩
  have fx : ∀ u, f u = x ↔ u ∉ S ∪ D ∧ xs (u, v) = true := fun u => by
    rcases key u with ⟨h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, -, h1, h2⟩ | ⟨h1, h3, h2⟩ | ⟨h1, h3, h2⟩ <;>
      rw [h2]
    · exact ⟨fun e => absurd e.symm hxy, fun e => absurd (h1 ▸ hvR) e.1⟩
    · exact ⟨fun e => absurd e.symm hxs, fun e => absurd (Finset.mem_union_left _ h1) e.1⟩
    · exact ⟨fun e => absurd e.symm hxc, fun e => absurd (Finset.mem_union_right _ h1) e.1⟩
    · exact ⟨fun _ => ⟨h1, h3⟩, fun _ => rfl⟩
    · exact ⟨fun e => absurd e.symm hxh, fun e => by rw [h3] at e; exact absurd e.2 (by simp)⟩
  have fh : ∀ u, f u = h ↔ u ∉ S ∪ D ∧ xs (u, v) = false := fun u => by
    rcases key u with ⟨h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, -, h1, h2⟩ | ⟨h1, h3, h2⟩ | ⟨h1, h3, h2⟩ <;>
      rw [h2]
    · exact ⟨fun e => absurd e hyh, fun e => absurd (h1 ▸ hvR) e.1⟩
    · exact ⟨fun e => absurd e.symm hhs, fun e => absurd (Finset.mem_union_left _ h1) e.1⟩
    · exact ⟨fun e => absurd e.symm hhc, fun e => absurd (Finset.mem_union_right _ h1) e.1⟩
    · exact ⟨fun e => absurd e hxh, fun e => by rw [h3] at e; exact absurd e.2 (by simp)⟩
    · exact ⟨fun _ => ⟨h1, h3⟩, fun _ => rfl⟩
  -- the failure event fails
  simp only [s073Fail, not_or, not_exists, not_forall, not_not] at hF
  obtain ⟨hF1, hF2, hF3⟩ := hF
  -- the pattern
  have hpat : ∀ u ∈ S ∪ D, ∀ a ∈ insert v S, xs (u, a) = s073val b ℓ S v u a :=
    fun u hu => (hQ u).1 hu
  have hval : ∀ u a, a ∈ S → s073val b ℓ S v u a = false := fun u a ha => by
    have : a ≠ v := fun e => hvS (e ▸ ha)
    simp [s073val, this]
  refine s059_mapsOnto RF xs f (fun t => univ.filter fun u => f u = t)
    (fun u t => by simp) ?_ ?_ ?_
  · -- nonempty clusters
    intro t
    rcases H.points t with ht | ht | ht | ht | ht <;> rw [ht]
    · obtain ⟨a, ha, h1, h2⟩ := hF3 v
      exact ⟨a, by simp [(fx a).2 ⟨Finset.mem_compl.1 ha, h2⟩]⟩
    · exact ⟨v, by simp [(fy v).2 rfl]⟩
    · obtain ⟨a, ha, h1, h2⟩ := hF2 v
      exact ⟨a, by simp [(fh a).2 ⟨Finset.mem_compl.1 ha, by simpa using h2⟩]⟩
    · obtain ⟨u, hu⟩ := hS
      exact ⟨u, by simp [(fs u).2 hu]⟩
    · have : 1 ≤ (D.erase v).card := by rw [Finset.card_erase_of_mem hv]; omega
      obtain ⟨u, hu⟩ := Finset.card_pos.1 this
      rw [Finset.mem_erase] at hu
      exact ⟨u, by simp [(fc u).2 ⟨hu.2, hu.1⟩]⟩
  · -- no arrows where the frame has none
    intro a b' hab u hu w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hw
    subst hu hw
    rcases s073_noArrow H hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [(fy w).1 h2]; exact ((fh u).1 h1).2
    · have hu := (fc u).1 h1; have hw := (fs w).1 h2
      rw [hpat u (Finset.mem_union_right _ hu.1) w (Finset.mem_insert_of_mem hw), hval u w hw]
    · have hu := (fs u).1 h1; have hw := (fs w).1 h2
      rw [hpat u (Finset.mem_union_left _ hu) w (Finset.mem_insert_of_mem hw), hval u w hw]
    · have hu := (fy u).1 h1; have hw := (fs w).1 h2
      subst hu
      rw [hpat _ hvR w (Finset.mem_insert_of_mem hw), hval _ w hw]
    · have hu := (fc u).1 h1; have hw := (fy w).1 h2
      subst hw
      rw [hpat u (Finset.mem_union_right _ hu.1) _ (Finset.mem_insert_self _ _)]
      have : u ∉ S := fun e => Finset.disjoint_left.1 hD hu.1 e
      simp [s073val, this, hu.2]
    · have hu := (fs u).1 h1; have hw := (fy w).1 h2
      subst hw
      rw [hpat u (Finset.mem_union_left _ hu) _ (Finset.mem_insert_self _ _)]
      have hbf : b = false := by
        cases b
        · rfl
        · exact absurd (hb.2 rfl) (h1 ▸ h2 ▸ hab)
      simp [s073val, hu, hbf]
    · have hu := (fy u).1 h1; have hw := (fy w).1 h2
      subst hu hw
      rw [hpat _ hvR _ (Finset.mem_insert_self _ _)]
      have hℓf : ℓ = false := by
        cases ℓ
        · rfl
        · exact absurd (hℓ.2 rfl) (h1 ▸ h2 ▸ hab)
      simp [s073val, hvS, hℓf]
  · -- arrows where the frame has them
    intro a t hat u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    subst hu
    rcases H.points t with ht | ht | ht | ht | ht <;> rw [ht] at hat ⊢
    · obtain ⟨w, hw, h1, h2⟩ := hF3 u
      exact ⟨w, (fx w).2 ⟨Finset.mem_compl.1 hw, h2⟩, h1⟩
    · -- `t = y`
      by_cases hux : f u = x
      · exact ⟨v, (fy v).2 rfl, ((fx u).1 hux).2⟩
      · by_cases hus : f u = s
        · have hRF : RF s y := hus ▸ hat
          have hu := (fs u).1 hus
          refine ⟨v, (fy v).2 rfl, ?_⟩
          rw [hpat u (Finset.mem_union_left _ hu) _ (Finset.mem_insert_self _ _)]
          simp [s073val, hu, hb.1 hRF]
        · by_cases huy : f u = y
          · have hRF : RF y y := huy ▸ hat
            have hu := (fy u).1 huy
            subst hu
            refine ⟨u, (fy u).2 rfl, ?_⟩
            rw [hpat _ hvR _ (Finset.mem_insert_self _ _)]
            simp [s073val, hvS, hℓ.1 hRF]
          · exfalso
            rcases H.points (f u) with e | e | e | e | e
            · exact hux e
            · exact huy e
            · exact H.o1.2.2.2.1 (e ▸ hat)
            · exact hus e
            · exact H.o3.2.2 (e ▸ hat)
    · obtain ⟨w, hw, h1, h2⟩ := hF2 u
      exact ⟨w, (fh w).2 ⟨Finset.mem_compl.1 hw, by simpa using h2⟩, h1⟩
    · -- `t = s`: only `h` and `x` see `s`
      have huR : u ∉ S ∪ D := by
        intro huR
        rcases H.points (f u) with e | e | e | e | e
        · exact ((fx u).1 e).1 huR
        · exact H.o3.2.1 (e ▸ hat)
        · exact ((fh u).1 e).1 huR
        · have := (H.o2 s s (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))).2 (Or.inr ⟨rfl, rfl⟩)
          exact this (e ▸ hat)
        · have := (H.o2 c s (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl))).2 (Or.inl ⟨rfl, rfl⟩)
          exact this (e ▸ hat)
      have := (hQ u).2 huR
      simp only [s200N, not_forall] at this
      obtain ⟨w, hw, h1⟩ := this
      exact ⟨w, (fs w).2 hw, by simpa using h1⟩
    · obtain ⟨w, hw, h1⟩ := hF1 u
      have hw' := Finset.mem_erase.1 hw
      exact ⟨w, (fc w).2 ⟨hw'.2, hw'.1⟩, by simpa using h1⟩

end Partition

end Modal.Random
