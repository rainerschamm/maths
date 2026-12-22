import Maths.Random.S147Det
import Maths.Statements.S081

/-!
# S166, part 1: the configurations of Theorem 147 with further complete points

For Corollary 166 (a). The frame `ℱ^{+r}` is `s081Plus RF r`.

* `s166_pm`: Lemma 38 in the form of `s059_mapsOnto`, but returning the map (a surjective
  p-morphism), so that its central cluster can be used.
* `s166_partition147`: the partition of Theorem 147 (`s147_partition`; the proof is copied) for
  the explicit map `s147map`.
* `s166F147`, the **block failure event**: some point `w` and some block `W_i` (a residue class
  mod `r + 1`) such that `w` sends no arrow to a point `a ∈ W_i` outside `S ∪ D` that sees `v`
  and receives an arrow from `S`. Such points `a` lie in the central cluster of the partition.
  The event reads only arrows that `Q_ω` does not read (`s166_dep_F147`) and has probability at
  most `(r + 1) n (7/8)^m` when every block has at least `m` points outside `S ∪ D`
  (`s166_pr_F147`).
* `s166_plus147`: `Q_ω`, no failure (`s147Fail`) and no block failure give an
  `ℱ^{+r}`-partition (`s081_mapsOnto_plus`: the central cluster is divided by the blocks).

The book uses Lemma 163 with `V = {v}` and `X = T ∪ B_ω`, `|X| < 7L`. The Lean proof of
Theorem 147 has no upper bound for the pool `B_ω`, so the block step is done directly, with an
event that is independent of `Q_ω` (as the failure event of Theorem 147 itself).
-/

namespace Modal.Random

open Modal Modal.Paths Finset

section Generic

variable {n : ℕ} {F : Type*}

/-- **Lemma 38** (set equations) in the form of clusters, with the map. -/
theorem s166_pm (RF : F → F → Prop) (x : Fin n × Fin n → Bool) (f : Fin n → F)
    (P : F → Finset (Fin n)) (hf : ∀ v t, f v = t ↔ v ∈ P t) (hne : ∀ t, (P t).Nonempty)
    (hforth : ∀ a b, ¬ RF a b → ∀ u ∈ P a, ∀ v ∈ P b, x (u, v) = false)
    (hback : ∀ a b, RF a b → ∀ u ∈ P a, ∃ v ∈ P b, x (u, v) = true) :
    Function.Surjective f ∧ IsPMorphism (fun u v : Fin n => x (u, v) = true) RF f := by
  refine ⟨fun t => ?_, ⟨fun u v huv => ?_, fun u t ht => ?_⟩⟩
  · obtain ⟨v, hv⟩ := hne t; exact ⟨v, (hf v t).2 hv⟩
  · by_contra h
    have := hforth (f u) (f v) h u ((hf u _).1 rfl) v ((hf v _).1 rfl)
    rw [this] at huv; exact Bool.false_ne_true huv
  · obtain ⟨v, hv, hx⟩ := hback (f u) t ht u ((hf u _).1 rfl)
    exact ⟨v, hx, (hf v t).2 hv⟩

/-- A block less a set `T` has at least `⌊n/(r+1)⌋ - |T|` points. -/
lemma s166_card_blk {r i : ℕ} (hi : i ≤ r) (T : Finset (Fin n)) :
    n / (r + 1) ≤ (part r n i \ T).card + T.card :=
  (card_part_ge (n := n) hi).trans card_le_card_sdiff_add_card

end Generic

section Partition

variable {X : Type*} {RF : X → X → Prop} {x y a s c b : X} {n : ℕ}

set_option maxHeartbeats 1000000 in
-- one long case analysis (copied from `s147_partition`)
/-- **A configuration with a good pool gives a partition**, with the map `s147map`
(`s147_partition`, whose proof this is). -/
theorem s166_partition147 (H : S147Hyp RF x y a s c b) {b' ℓ β : Bool}
    (hb' : RF s y ↔ b' = true) (hℓ : RF y y ↔ ℓ = true) (hβ : RF b y ↔ β = true)
    {S D : Finset (Fin n)} {v : Fin n} (hS : S.Nonempty) (hD : Disjoint D S) (hv : v ∈ D)
    (hD2 : 2 ≤ D.card) {xs : Fin n × Fin n → Bool}
    (hQ : s073Q b' ℓ S D v xs) (hF : ¬ s147Fail β S D v xs) :
    Function.Surjective (s147map x y a s c b β S D v xs) ∧
      IsPMorphism (fun u w : Fin n => xs (u, w) = true) RF
        (s147map x y a s c b β S D v xs) := by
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
  refine s166_pm RF xs f (fun t => univ.filter fun u => f u = t)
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

/-! ## The block failure event -/

section Block

variable {n : ℕ} {S D : Finset (Fin n)} {v : Fin n}

/-- The block failure event: some point sends no arrow to a point of some block outside
`S ∪ D` that sees `v` and receives an arrow from `S`. -/
def s166F147 (r : ℕ) (S D : Finset (Fin n)) (v : Fin n) (x : Fin n × Fin n → Bool) : Prop :=
  ∃ w, ∃ i ∈ range (r + 1), ∀ a ∈ part r n i \ (S ∪ D),
    ¬ (x (w, a) = true ∧ x (a, v) = true ∧ ∃ s ∈ S, x (s, a) = true)

/-- The block failure event reads only arrows outside those of `Q_ω`. -/
lemma s166_dep_F147 (r : ℕ) (hD : Disjoint D S) (hv : v ∈ D) :
    DependsOn (s166F147 r S D v) (s073K S D v)ᶜ := fun x y h => by
  have hvS := s073_v_notMem hD hv
  have hK1 : ∀ w a, a ∉ S → a ≠ v → (w, a) ∈ (s073K S D v)ᶜ := fun w a h1 h2 => by
    simp only [s073K, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, not_and]
    exact ⟨h1, fun h => absurd h h2⟩
  have hK2 : ∀ a, a ∉ S ∪ D → (a, v) ∈ (s073K S D v)ᶜ := fun a ha => by
    simp only [s073K, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, not_and]
    exact ⟨hvS, fun _ => ha⟩
  have hR : ∀ a, a ∉ S ∪ D → a ∉ S ∧ a ≠ v := fun a ha => by
    rw [mem_union, not_or] at ha
    exact ⟨ha.1, fun h => ha.2 (h ▸ hv)⟩
  unfold s166F147
  refine exists_congr fun w => exists_congr fun i => and_congr_right fun _ =>
    forall₂_congr fun a ha => ?_
  have ha' := (mem_sdiff.1 ha).2
  rw [h _ (hK1 w a (hR a ha').1 (hR a ha').2), h _ (hK2 a ha')]
  exact not_congr (and_congr_right fun _ => and_congr_right fun _ => exists_congr fun s =>
    and_congr_right fun hs => by rw [h _ (hK1 s a (hR a ha').1 (hR a ha').2)])

/-- One point and one set `O` of points outside `S`, other than `v`: `(7/8)^{|O|}`
(`s147_pr_F2` for a subset). -/
lemma s166_pr_one {s0 : Fin n} (hs0 : s0 ∈ S) (w : Fin n) (O : Finset (Fin n))
    (hR : ∀ a ∈ O, a ∉ S ∧ a ≠ v) (γ : Bool) :
    pr (1 / 2 : ℝ) (fun x => ∀ a ∈ O,
      ¬ (x (w, a) = true ∧ x (a, v) = γ ∧ ∃ s ∈ S, x (s, a) = true)) ≤
      (7 / 8 : ℝ) ^ O.card := by
  classical
  set K' : Fin n → Set (Fin n × Fin n) := fun a => {i | (i.2 = a ∧ (i.1 = w ∨ i.1 ∈ S)) ∨
    i = (a, v)} with hK'
  have hdep : ∀ a ∈ O, DependsOn (fun x : Fin n × Fin n → Bool =>
      ¬ (x (w, a) = true ∧ x (a, v) = γ ∧ ∃ s ∈ S, x (s, a) = true)) (K' a) :=
    fun a _ x y h => by
      beta_reduce
      rw [h (w, a) (Or.inl ⟨rfl, Or.inl rfl⟩), h (a, v) (Or.inr rfl)]
      exact not_congr (and_congr_right fun _ => and_congr_right fun _ => exists_congr fun s =>
        and_congr_right fun hs => by rw [h (s, a) (Or.inl ⟨rfl, Or.inr hs⟩)])
  have hdisj : ∀ a ∈ O, ∀ a' ∈ O, a ≠ a' → Disjoint (K' a) (K' a') := by
    intro a ha a' ha' hne
    have h1 := hR a ha
    have h2 := hR a' ha'
    refine Set.disjoint_left.2 fun i hi hi' => ?_
    simp only [hK', Set.mem_ofPred_eq] at hi hi'
    rcases hi with ⟨hi2, -⟩ | rfl <;> rcases hi' with ⟨hi2', -⟩ | he
    · exact hne (hi2.symm.trans hi2')
    · rw [he] at hi2; exact h1.2 hi2.symm
    · exact h2.2 hi2'.symm
    · exact hne (congrArg Prod.fst he)
  rw [pr_forall_finset _ _ K' hdep hdisj, ← prod_const]
  refine Finset.prod_le_prod₀ (fun a _ => pr_nonneg (by norm_num) (by norm_num) _) (fun a ha => ?_)
  have hav := (hR a ha).2
  have haS := (hR a ha).1
  set K3 : Finset (Fin n × Fin n) := {(w, a), (s0, a), (a, v)} with hK3
  set c3 : Fin n × Fin n → Bool := fun i => if i = (a, v) then γ else true with hc3
  have hsub : ∀ x : Fin n × Fin n → Bool, (∀ i ∈ K3, x i = c3 i) →
      (x (w, a) = true ∧ x (a, v) = γ ∧ ∃ s ∈ S, x (s, a) = true) := by
    intro x hx
    have e1 : (w, a) ≠ (a, v) := fun e => hav (congrArg Prod.snd e)
    have e2 : (s0, a) ≠ (a, v) := fun e => hav (congrArg Prod.snd e)
    refine ⟨?_, ?_, s0, hs0, ?_⟩
    · have := hx (w, a) (by simp [hK3]); simpa [hc3, e1] using this
    · have := hx (a, v) (by simp [hK3]); simpa [hc3] using this
    · have := hx (s0, a) (by simp [hK3]); simpa [hc3, e2] using this
  have hG : (1 / 8 : ℝ) ≤ pr (1 / 2 : ℝ) (fun x =>
      x (w, a) = true ∧ x (a, v) = γ ∧ ∃ s ∈ S, x (s, a) = true) := by
    refine le_trans ?_ (pr_mono (by norm_num) (by norm_num) hsub)
    rw [pr_allEq, prod_congr rfl fun i _ => s073_af_half (c3 i), prod_const]
    have hc : K3.card ≤ 3 := by
      rw [hK3]
      refine (card_insert_le _ _).trans ?_
      have := card_insert_le (s0, a) ({(a, v)} : Finset (Fin n × Fin n))
      simp only [card_singleton] at this
      omega
    calc (1 / 8 : ℝ) = (1 / 2) ^ 3 := by norm_num
      _ ≤ (1 / 2) ^ K3.card := pow_le_pow_of_le_one (by norm_num) (by norm_num) hc
  have := pr_add_not (p := (1 / 2 : ℝ)) (fun x : Fin n × Fin n → Bool =>
      x (w, a) = true ∧ x (a, v) = γ ∧ ∃ s ∈ S, x (s, a) = true)
  linarith

/-- **The probability of the block failure event**: at most `(r + 1) n (7/8)^m` when every
block has at least `m` points outside `S ∪ D`. -/
theorem s166_pr_F147 (r : ℕ) (hv : v ∈ D) (hSne : S.Nonempty) {m : ℕ}
    (hm : ∀ i ≤ r, m ≤ (part r n i \ (S ∪ D)).card) :
    pr (1 / 2 : ℝ) (s166F147 r S D v) ≤ (r + 1) * (n * (7 / 8 : ℝ) ^ m) := by
  classical
  obtain ⟨s0, hs0⟩ := hSne
  unfold s166F147
  have h1 := pr_exists_le (ι := Fin n × Fin n) (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    (univ : Finset (Fin n)) (fun w x => ∃ i ∈ range (r + 1), ∀ a ∈ part r n i \ (S ∪ D),
      ¬ (x (w, a) = true ∧ x (a, v) = true ∧ ∃ s ∈ S, x (s, a) = true))
  simp only [mem_univ, true_and] at h1
  refine h1.trans ?_
  have h2 : ∀ w ∈ (univ : Finset (Fin n)), pr (1 / 2 : ℝ) (fun x : Fin n × Fin n → Bool =>
      ∃ i ∈ range (r + 1), ∀ a ∈ part r n i \ (S ∪ D),
        ¬ (x (w, a) = true ∧ x (a, v) = true ∧ ∃ s ∈ S, x (s, a) = true)) ≤
      (r + 1) * (7 / 8 : ℝ) ^ m := by
    intro w _
    refine (pr_exists_le (by norm_num) (by norm_num) _ _).trans ?_
    have h3 : ∀ i ∈ range (r + 1), pr (1 / 2 : ℝ) (fun x : Fin n × Fin n → Bool =>
        ∀ a ∈ part r n i \ (S ∪ D),
          ¬ (x (w, a) = true ∧ x (a, v) = true ∧ ∃ s ∈ S, x (s, a) = true)) ≤
        (7 / 8 : ℝ) ^ m := by
      intro i hi
      refine (s166_pr_one hs0 w _ (fun a ha => ?_) true).trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num)
          (hm i (Nat.lt_succ_iff.1 (mem_range.1 hi))))
      have ha' := (mem_sdiff.1 ha).2
      rw [mem_union, not_or] at ha'
      exact ⟨ha'.1, fun h => ha'.2 (h ▸ hv)⟩
    refine (sum_le_sum h3).trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  refine (sum_le_sum h2).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end Block

/-! ## The partition with further complete points -/

section Plus

variable {X : Type*} {RF : X → X → Prop} {x y a s c b : X} {n : ℕ}

/-- **A configuration of Theorem 147 gives an `ℱ^{+r}`-partition**, when neither the failure
event nor the block failure event holds. -/
theorem s166_plus147 (H : S147Hyp RF x y a s c b) (r : ℕ) {b' ℓ β : Bool}
    (hb' : RF s y ↔ b' = true) (hℓ : RF y y ↔ ℓ = true) (hβ : RF b y ↔ β = true)
    {S D : Finset (Fin n)} {v : Fin n} (hS : S.Nonempty) (hD : Disjoint D S) (hv : v ∈ D)
    (hD2 : 2 ≤ D.card) {xs : Fin n × Fin n → Bool}
    (hQ : s073Q b' ℓ S D v xs) (hF : ¬ s147Fail β S D v xs) (hB : ¬ s166F147 r S D v xs) :
    MapsOnto (fun u w : Fin n => xs (u, w) = true) (s081Plus RF r) := by
  classical
  obtain ⟨hsurj, hpm⟩ := s166_partition147 H hb' hℓ hβ hS hD hv hD2 hQ hF
  refine s081_mapsOnto_plus H.central r _ hsurj hpm (s081blk r) fun u i => ?_
  simp only [s166F147, not_exists, not_and, not_forall, not_not] at hB
  obtain ⟨w, hw, h1, h2, t, ht, h3⟩ := hB u (s081res i)
    (mem_range.2 (Nat.lt_succ_iff.2 (s081res_le i)))
  rw [mem_sdiff, mem_union, not_or] at hw
  refine ⟨w, h1, ?_, s081blk_eq hw.1⟩
  have hwv : w ≠ v := fun e => hw.2.2 (e ▸ hv)
  have hwB : w ∉ s147B β S D v xs := fun hwB => by
    rw [(s147_mem_B.1 hwB).2.1 t ht] at h3; exact Bool.false_ne_true h3
  simp [s147map, hwv, hw.2.1, hw.2.2, hwB, h2]

end Plus

end Modal.Random
