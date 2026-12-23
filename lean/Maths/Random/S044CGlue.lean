import Maths.Random.S044CInd
import Maths.Random.S044BRest

/-!
# S44 (monograph Theorem 7.10) in general: the partition

The frame `ℱ` (with the root `r`, its only child `t`, and the only child `c` of `t`) and the
frame `ℱ⁻` without `r` and `t` (`s044c_Fm r t`, with the arrows of `ℱ`), in which `c` is a seed
point with a loop. After a successful candidate `S` (the cluster of `r`), `T = Z(S)` (that of
`t`) and `C = Z(T)` (that of `c`), the construction of Lemma 43 on the region `Y = W \ T` gives
a p-morphism `g` of the induced frame onto `ℱ⁻` whose cluster of `c` is `C`
(`S044CInd.lean`). `s044c_mapsOnto`: the map `S ↦ r`, `T ↦ t`, `Y ∋ v ↦ g v`, and a point `v`
of the other candidates `V \ S` to the designated leaf child of `c` if `v` sends no arrow into
`C`, and to the central point otherwise, is a p-morphism onto `ℱ` (the book's "It is a
partition", with the points of `V*` added to a leaf child of `c` or to the central cluster).
-/

namespace Modal.S044C

open Modal Modal.Random Modal.Paths Modal.S041 Modal.S044B Finset

set_option linter.unusedSectionVars false

open scoped Classical

variable {F : Type*} [Fintype F] [DecidableEq F]

/-- The points of `ℱ` other than `r` and `t`. -/
abbrev s044c_Fm (r t : F) : Type _ := {y : F // y ≠ r ∧ y ≠ t}

/-- The arrows of `ℱ⁻`. -/
def s044c_RFm (RF : F → F → Prop) (r t : F) : s044c_Fm r t → s044c_Fm r t → Prop :=
  fun a b => RF a.1 b.1

variable {n : ℕ}

/-- The map onto `ℱ`. -/
noncomputable def s044c_f {r t : F} (lcF x0 : F) (S T Y C : Finset (Fin n))
    (g : Fin Y.card → s044c_Fm r t) (x : Fin n × Fin n → Bool) (v : Fin n) : F :=
  if v ∈ S then r else if v ∈ T then t else
    if hv : v ∈ Y then (g (Y.equivFin ⟨v, hv⟩)).1 else
      if ∀ w ∈ C, x (v, w) = false then lcF else x0

lemma s044c_e_equivFin (Y : Finset (Fin n)) {v : Fin n} (hv : v ∈ Y) :
    s044c_e Y (Y.equivFin ⟨v, hv⟩) = v := by simp [s044c_e]

lemma s044c_equivFin_e (Y : Finset (Fin n)) (i : Fin Y.card) :
    Y.equivFin ⟨s044c_e Y i, s044c_e_mem Y i⟩ = i := by simp [s044c_e]

variable {RF : F → F → Prop} {r t c x0 : F} [Nonempty (s044c_Fm r t)]

/-- **The partition.** -/
theorem s044c_mapsOnto (hx0 : IsCentral RF x0) (hx0r : x0 ≠ r) (hx0t : x0 ≠ t)
    (D : ForestData (s044c_RFm RF r t)) (cm : s044c_Fm r t) (hcm : cm.1 = c)
    (hcs : D.IsSeed cm)
    (F1 : ∀ b, RF r b) (F2 : ∀ b, b ≠ r → RF t b) (F3 : ∀ a, a ≠ t → RF a r)
    (F4 : ∀ a, a ≠ c → RF a t) (F5 : ∀ b, b ≠ c → RF (D.lc cm).1 b) (htr : t ≠ r)
    (G2 : ¬ RF t r) (G4 : ¬ RF c t) (G5 : ¬ RF (D.lc cm).1 c)
    {x : Fin n × Fin n → Bool} {V W S T C : Finset (Fin n)}
    (hVW : ∀ v, v ∈ V ∨ v ∈ W) (hdisj : Disjoint V W) (hSV : S ⊆ V) (hSne : S.Nonempty)
    (hT : T = s044b_Z S W x) (hTne : T.Nonempty) (hHit : s044b_Hit V S x)
    (hH1 : s044b_Hit (V ∪ T) T x) {Y : Finset (Fin n)} (hY : Y = W \ T)
    (hC : C = s044b_Z T Y x)
    {h m M B : ℕ} {S' : s044c_Fm r t → Finset (Fin Y.card)}
    (hS'c : S' cm = s044c_pull Y C) (hn : 0 < Y.card)
    (hG : Good D Y.card h S' (s044c_res Y x))
    (hBk : s044c_Back D Y (V ∪ T) (S ∪ T) cm S' h m M B x) :
    MapsOnto (fun u v : Fin n => x (u, v) = true) RF := by
  have hpm := s044c_pmorph hG
  have hsurj := s044c_surj hG hn
  set g := fmapF D Y.card h S' (s044c_res Y x) with hg
  set lcF := (D.lc cm).1 with hlcF
  have hTW : T ⊆ W := hT ▸ s044b_Z_subset _ _ _
  have hCY : C ⊆ Y := hC ▸ s044b_Z_subset _ _ _
  have hWS : ∀ v ∈ W, v ∉ S := fun v hv hs => Finset.disjoint_left.1 hdisj (hSV hs) hv
  have hTS : ∀ v ∈ T, v ∉ S := fun v hv => hWS v (hTW hv)
  have hYS : ∀ v ∈ Y, v ∉ S ∧ v ∉ T := fun v hv =>
    ⟨hWS v (mem_sdiff.1 (hY ▸ hv)).1, (mem_sdiff.1 (hY ▸ hv)).2⟩
  have hlcr : lcF ≠ r := (D.lc cm).2.1
  have hlct : lcF ≠ t := (D.lc cm).2.2
  have hlcc : lcF ≠ c := by
    intro e
    have h1 := (D.lc_spec hcs.2).1
    have h2 : D.lc cm = cm := Subtype.ext (e.trans hcm.symm)
    rw [h2] at h1
    exact D.par_ne h1 rfl
  have hx0c : x0 ≠ c := by
    intro e
    obtain ⟨d, hd⟩ := hcs.2
    have h1 := D.not_rel_par hd
    exact h1 (by simp only [s044c_RFm]; rw [hcm, ← e]; exact (hx0.2 _).2)
  -- every point has an arrow to the leaf child `lcF`
  have hTolc : ∀ a, RF a lcF := by
    intro a
    by_cases har : a = r
    · rw [har]; exact F1 _
    by_cases hat : a = t
    · rw [hat]; exact F2 _ hlcr
    by_contra hno
    have hno' : ¬ s044c_RFm RF r t ⟨a, har, hat⟩ (D.lc cm) := hno
    by_cases hal : (⟨a, har, hat⟩ : s044c_Fm r t) = D.lc cm
    · rw [hal] at hno'
      have := (D.noLoop _ hno').1
      rw [(D.lc_spec hcs.2).1] at this
      exact absurd this (by simp)
    · have hp := (D.par_iff _ _).2 ⟨hal, hno'⟩
      exact (D.lc_spec hcs.2).2 ⟨_, hp⟩
  -- the clusters
  set f := s044c_f (r := r) (t := t) lcF x0 S T Y C g x with hf
  have fS : ∀ v ∈ S, f v = r := fun v hv => by simp only [hf, s044c_f, hv, ↓reduceIte]
  have fT : ∀ v ∈ T, f v = t := fun v hv => by
    simp only [hf, s044c_f, hTS v hv, hv, ↓reduceIte]
  have fY : ∀ (v : Fin n) (hv : v ∈ Y), f v = (g (Y.equivFin ⟨v, hv⟩)).1 := fun v hv => by
    simp only [hf, s044c_f, (hYS v hv).1, (hYS v hv).2, hv, ↓reduceIte, ↓reduceDIte]
  have fe : ∀ i, f (s044c_e Y i) = (g i).1 := fun i => by
    rw [fY _ (s044c_e_mem Y i), s044c_equivFin_e]
  have fV : ∀ v, v ∉ S → v ∉ T → v ∉ Y →
      f v = if ∀ w ∈ C, x (v, w) = false then lcF else x0 := fun v h1 h2 h3 => by
    simp only [hf, s044c_f, h1, h2, h3, ↓reduceIte, ↓reduceDIte]
  have hcases : ∀ v, v ∈ S ∨ v ∈ T ∨ v ∈ Y ∨ (v ∈ V ∧ v ∉ S ∧ v ∉ T ∧ v ∉ Y) := by
    intro v
    by_cases h1 : v ∈ S
    · exact Or.inl h1
    by_cases h2 : v ∈ T
    · exact Or.inr (Or.inl h2)
    by_cases h3 : v ∈ Y
    · exact Or.inr (Or.inr (Or.inl h3))
    refine Or.inr (Or.inr (Or.inr ⟨?_, h1, h2, h3⟩))
    rcases hVW v with hv | hv
    · exact hv
    · exact absurd (hY ▸ mem_sdiff.2 ⟨hv, h2⟩) h3
  have hVY : ∀ v ∈ V, v ∉ Y := fun v hv hy =>
    Finset.disjoint_left.1 hdisj hv (mem_sdiff.1 (hY ▸ hy)).1
  -- `f v = c` exactly on `C`
  have fC : ∀ v ∈ Y, (f v = c ↔ v ∈ C) := by
    intro v hv
    rw [fY v hv]
    have := fmap_seed_iff (v := Y.equivFin ⟨v, hv⟩) hG hcs
    rw [hS'c, s044c_mem_pull, s044c_e_equivFin] at this
    rw [← this, ← hcm]
    exact ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩
  have fne_c : ∀ v, f v = c → v ∈ C := by
    intro v hv
    rcases hcases v with h1 | h1 | h1 | ⟨-, h1, h2, h3⟩
    · rw [fS v h1] at hv; exact absurd (hcm.trans hv.symm) cm.2.1
    · rw [fT v h1] at hv; exact absurd (hcm.trans hv.symm) cm.2.2
    · exact (fC v h1).1 hv
    · rw [fV v h1 h2 h3] at hv
      split_ifs at hv
      · exact absurd hv hlcc
      · exact absurd hv hx0c
  have fr : ∀ v, f v = r → v ∈ S := by
    intro v hv
    rcases hcases v with h1 | h1 | h1 | ⟨-, h1, h2, h3⟩
    · exact h1
    · rw [fT v h1] at hv; exact absurd hv htr
    · rw [fY v h1] at hv; exact absurd hv (g _).2.1
    · rw [fV v h1 h2 h3] at hv
      split_ifs at hv
      · exact absurd hv hlcr
      · exact absurd hv hx0r
  obtain ⟨-, -, hHitX⟩ := hBk
  refine ⟨f, fun b => ?_, ⟨fun u v huv => ?_, fun u b hb => ?_⟩⟩
  · -- onto
    by_cases hbr : b = r
    · obtain ⟨v, hv⟩ := hSne; exact ⟨v, hbr ▸ fS v hv⟩
    by_cases hbt : b = t
    · obtain ⟨v, hv⟩ := hTne; exact ⟨v, hbt ▸ fT v hv⟩
    obtain ⟨i, hi⟩ := hsurj ⟨b, hbr, hbt⟩
    exact ⟨s044c_e Y i, by rw [fe, hi]⟩
  · -- forth
    change x (u, v) = true at huv
    rcases hcases u with hu | hu | hu | ⟨-, hu1, hu2, hu3⟩
    · rw [fS u hu]; exact F1 _
    · rw [fT u hu]
      refine F2 _ fun hvr => ?_
      have := (s044b_mem_Z.1 (hT ▸ hu : u ∈ s044b_Z S W x)).2 v (fr v hvr)
      rw [this] at huv; exact Bool.noConfusion huv
    · obtain ⟨i, rfl⟩ := s044c_e_surj Y hu
      rw [fe]
      rcases hcases v with hv | hv | hv | ⟨-, hv1, hv2, hv3⟩
      · rw [fS v hv]; exact F3 _ (g i).2.2
      · rw [fT v hv]
        refine F4 _ fun hgc => ?_
        have hiC : s044c_e Y i ∈ C := (fC _ hu).1 (by rw [fe]; exact hgc)
        have := (s044b_mem_Z.1 (hC ▸ hiC : s044c_e Y i ∈ s044b_Z T Y x)).2 v hv
        rw [this] at huv; exact Bool.noConfusion huv
      · obtain ⟨j, rfl⟩ := s044c_e_surj Y hv
        rw [fe]
        exact hpm.forth i j huv
      · rw [fV v hv1 hv2 hv3]
        split_ifs
        · exact hTolc _
        · exact (hx0.2 _).2
    · rw [fV u hu1 hu2 hu3]
      split_ifs with hmiss
      · refine F5 _ fun hvc => ?_
        have := hmiss v (fne_c v hvc)
        rw [this] at huv; exact Bool.noConfusion huv
      · exact (hx0.2 _).1
  · -- back
    have huVT : u ∉ Y → u ∈ V ∪ T := fun h' => by
      rcases hcases u with h1 | h1 | h1 | ⟨h1, -⟩
      · exact mem_union_left _ (hSV h1)
      · exact mem_union_right _ h1
      · exact absurd h1 h'
      · exact mem_union_left _ h1
    by_cases hbr : b = r
    · subst hbr
      have huT : u ∉ T := fun hu => G2 (by rw [← fT u hu]; exact hb)
      have : ∃ v ∈ S, x (u, v) = true := by
        rcases hVW u with huV | huW
        · exact hHit u huV
        · exact s044b_hit_of_not_mem_Z huW fun hz => huT (hT ▸ hz)
      obtain ⟨v, hv, hx⟩ := this
      exact ⟨v, hx, fS v hv⟩
    by_cases hbt : b = t
    · subst hbt
      have huC : u ∉ C := fun hu => G4 (by rw [← (fC u (hCY hu)).2 hu]; exact hb)
      have : ∃ v ∈ T, x (u, v) = true := by
        by_cases hu : u ∈ V ∪ T
        · exact hH1 u hu
        · have huY : u ∈ Y := by
            by_contra hn'
            exact hu (huVT hn')
          exact s044b_hit_of_not_mem_Z huY fun hz => huC (hC ▸ hz)
      obtain ⟨v, hv, hx⟩ := this
      exact ⟨v, hx, fT v hv⟩
    set bm : s044c_Fm r t := ⟨b, hbr, hbt⟩ with hbm
    by_cases huY : u ∈ Y
    · obtain ⟨i, rfl⟩ := s044c_e_surj Y huY
      rw [fe] at hb
      obtain ⟨j, hj, hgj⟩ := hpm.back i bm hb
      exact ⟨s044c_e Y j, hj, by rw [fe, hgj]⟩
    have hu := huVT huY
    by_cases hcond : bm ≠ cm ∨ u ∈ S ∪ T
    · obtain ⟨w, hw, hx⟩ := hHitX u hu bm hcond
      refine ⟨s044c_e Y w, hx, ?_⟩
      have := s044c_core_fmap hG hw
      rw [fe, ← hg] at *
      rw [this]
    push Not at hcond
    obtain ⟨hbc, huST⟩ := hcond
    have hbc' : b = c := by rw [← hcm, ← hbc]
    have hu1 : u ∉ S := fun h' => huST (mem_union_left _ h')
    have hu2 : u ∉ T := fun h' => huST (mem_union_right _ h')
    rw [fV u hu1 hu2 huY] at hb
    split_ifs at hb with hmiss
    · exact absurd (hbc' ▸ hb) G5
    · push Not at hmiss
      obtain ⟨w, hw, hx⟩ := hmiss
      refine ⟨w, by simpa using hx, ?_⟩
      rw [hbc']
      exact (fC w (hCY hw)).2 hw

end Modal.S044C
