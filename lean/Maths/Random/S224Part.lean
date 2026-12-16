import Maths.Random.S224Frame

/-!
# S224: the clusters and the partition lemma (the book's Lemma A)

For a configuration `(S, ρ)` (Theorem 223) and a frame `x`:

* `Spart x a` (`a ∈ S`): the arrows from `a` to the roles without prescribed arrows from `S`
  (the part `S_I` of `a` is `I = Spart x a`);
* `Nset π x`: the outside points without an arrow into `S` and with the profile `π` (the
  book's `N_π`);
* `Kset v x`, `Mset v x`: the parts that `v` has arrows into, and the classes `N_π` (`π` of
  positive weight) that `v` misses;
* `fmap x`: the map onto the labels: `S_I ↦ j_I`, `ρ j ↦ role j`, `N_π ↦ e_π`, a bulk point
  `v ↦ v_{Kset v, ob v, Mset v}`.

`Hev`: the book's `H_Z` in the form used (the conditions (P1) to (P6) as they enter Lemma A; the
sizes are not part of it). **Lemma A** (`partition`): on `D_Z ∧ Good ∧ H_Z` the map `fmap` is a
surjective p-morphism onto `𝓕_{Σ,θ}` (with `Good` only through its condition (g5): every
pattern that is not forbidden occurs on an outside point without an arrow into `S`).
-/

set_option linter.unusedSectionVars false

namespace Modal.S224

open Modal.S223 Modal.Random Modal.S236 Finset
open Modal.S207 (Rx)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (d : Dat ι) {n : ℕ}
variable (S : Finset (Fin n)) (ρ : ι → Fin n)

/-- The arrows from `a` to the roles of `P₀`. -/
def Spart (x : St n) (a : Fin n) : ι → Bool := fun j => if d.cin j then false else x (a, ρ j)

/-- The class `N_π`. -/
noncomputable def Nset (π : ι → Bool) (x : St n) : Finset (Fin n) := by
  classical exact (Zs S ρ)ᶜ.filter fun e => ¬ bulk S e x ∧ ob ρ e x = π

/-- The parts that `v` has arrows into. -/
noncomputable def Kset (v : Fin n) (x : St n) : Finset (ι → Bool) := by
  classical exact (S.filter fun a => x (v, a) = true).image (Spart d ρ x)

/-- The classes that `v` misses. -/
noncomputable def Mset (v : Fin n) (x : St n) : Finset (ι → Bool) := by
  classical exact (Pi d).filter fun π => ∀ e ∈ Nset S ρ π x, x (v, e) = false

/-- The map onto the labels. -/
noncomputable def fmap (x : St n) (u : Fin n) : Pt ι := by
  classical exact
    if u ∈ S then .part (Spart d ρ x u)
    else if h : ∃ j, ρ j = u then .role h.choose
    else if bulk S u x then .blk (Kset d S ρ u x) (ob ρ u x) (Mset d S ρ u x)
    else .ecl (ob ρ u x)

/-- The event `H_Z` (as used in Lemma A). -/
structure Hev (θ : ℝ) (x : St n) : Prop where
  h1 : ∀ I ∈ parts d, ∃ a ∈ S, Spart d ρ x a = I
  h3S : ∀ a ∈ S, ∀ π ∈ Pi d, ∃ e ∈ Nset S ρ π x, x (a, e) = true
  h3O : ∀ u ∉ Zs S ρ, ¬ bulk S u x → ∀ π ∈ Pi d, ∃ e ∈ Nset S ρ π x, x (u, e) = true
  h4 : ∀ j, d.cout j = false → ∀ I ∈ parts d, ∃ a ∈ S, Spart d ρ x a = I ∧ x (ρ j, a) = true
  h5 : ∀ K o M, vBlk d θ K M → ∃ v ∉ Zs S ρ, bulk S v x ∧ Kset d S ρ v x = K ∧ ob ρ v x = o ∧
    Mset d S ρ v x = M ∧ ∀ j, x (ρ j, v) = true
  h6 : ∀ w, w ∉ univ.image ρ → ∀ K o M, vBlk d θ K M → ∃ v ∉ Zs S ρ, bulk S v x ∧
    Kset d S ρ v x = K ∧ ob ρ v x = o ∧ Mset d S ρ v x = M ∧ x (w, v) = true
  h7 : ∀ v ∉ Zs S ρ, bulk S v x → del d θ (Kset d S ρ v x) (Mset d S ρ v x) < 1

variable {d S ρ} {k : ℕ} {x : St n}

lemma mem_Nset {π : ι → Bool} {e : Fin n} :
    e ∈ Nset S ρ π x ↔ e ∉ Zs S ρ ∧ ¬ bulk S e x ∧ ob ρ e x = π := by
  classical unfold Nset; simp

lemma mem_Kset {v : Fin n} {I : ι → Bool} :
    I ∈ Kset d S ρ v x ↔ ∃ a ∈ S, x (v, a) = true ∧ Spart d ρ x a = I := by
  classical unfold Kset; simp [and_assoc]

lemma mem_Mset {v : Fin n} {π : ι → Bool} :
    π ∈ Mset d S ρ v x ↔ π ∈ Pi d ∧ ∀ e ∈ Nset S ρ π x, x (v, e) = false := by
  classical unfold Mset; simp

lemma vPart_Spart (a : Fin n) : vPart d (Spart d ρ x a) := fun j h => by
  unfold Spart at h; by_contra hc; simp [hc] at h

lemma mem_parts {I : ι → Bool} : I ∈ parts d ↔ vPart d I := by simp [parts]

lemma mem_Pi {o : ι → Bool} : o ∈ Pi d ↔ ∃ i, d.forb o i = false := by simp [Pi]

section cases

variable (hv : Valid S ρ k)
include hv

lemma fmap_S {a : Fin n} (ha : a ∈ S) : fmap d S ρ x a = .part (Spart d ρ x a) := by
  simp [fmap, ha]

lemma fmap_rho (j : ι) : fmap d S ρ x (ρ j) = .role j := by
  have h1 : ρ j ∉ S := hv.2.2 j
  have h2 : ∃ j', ρ j' = ρ j := ⟨j, rfl⟩
  simp only [fmap, h1, ite_false, dif_pos h2]
  congr 1
  exact hv.2.1 h2.choose_spec

lemma fmap_bulk {v : Fin n} (hvZ : v ∉ Zs S ρ) (hb : bulk S v x) :
    fmap d S ρ x v = .blk (Kset d S ρ v x) (ob ρ v x) (Mset d S ρ v x) := by
  have h := notMem_Zs.1 hvZ
  have h2 : ¬ ∃ j, ρ j = v := fun ⟨j, hj⟩ => h.2 j hj
  simp [fmap, h.1, h2, hb]

lemma fmap_nb {v : Fin n} (hvZ : v ∉ Zs S ρ) (hb : ¬ bulk S v x) :
    fmap d S ρ x v = .ecl (ob ρ v x) := by
  have h := notMem_Zs.1 hvZ
  have h2 : ¬ ∃ j, ρ j = v := fun ⟨j, hj⟩ => h.2 j hj
  simp [fmap, h.1, h2, hb]

end cases

lemma forb_of_ok {v : Fin n} (hD : D d S ρ x) (hvZ : v ∉ Zs S ρ) (hb : ¬ bulk S v x) :
    d.forb (ob ρ v x) (ib ρ v x) = false := by
  rcases hD.2 v (mem_compl.2 hvZ) with h | h
  · exact absurd h hb
  · exact h

lemma notMem_image_of_S (hv : Valid S ρ k) {a : Fin n} (ha : a ∈ S) : a ∉ univ.image ρ := by
  intro h; obtain ⟨j, -, rfl⟩ := mem_image.1 h; exact hv.2.2 j ha

lemma notMem_image_of_O {u : Fin n} (hu : u ∉ Zs S ρ) : u ∉ univ.image ρ := fun h =>
  hu (image_sub_Zs h)

/-- `fmap` lands in the admissible labels. -/
lemma fmap_valid (hv : Valid S ρ k) {θ : ℝ} (hD : D d S ρ x) (hH : Hev d S ρ θ x)
    (u : Fin n) : valid d θ (fmap d S ρ x u) := by
  rcases point_cases hv u with hu | ⟨j, rfl⟩ | hu
  · rw [fmap_S hv hu]; exact vPart_Spart u
  · rw [fmap_rho hv]; trivial
  · by_cases hb : bulk S u x
    · rw [fmap_bulk hv hu hb]
      refine ⟨?_, fun I hI => ?_, fun π hπ => (mem_Mset.1 hπ).1, hH.h7 u hu hb⟩
      · obtain ⟨a, ha, hx⟩ := hb
        exact ⟨Spart d ρ x a, mem_Kset.2 ⟨a, ha, hx, rfl⟩⟩
      · obtain ⟨a, -, -, rfl⟩ := mem_Kset.1 hI
        exact mem_parts.2 (vPart_Spart a)
    · rw [fmap_nb hv hu hb]
      exact mem_Pi.2 ⟨_, forb_of_ok hD hu hb⟩

/-- The map into `𝓕_{Σ,θ}`. -/
noncomputable def fpt (hv : Valid S ρ k) {θ : ℝ} (hD : D d S ρ x) (hH : Hev d S ρ θ x)
    (u : Fin n) : FPt d θ := ⟨fmap d S ρ x u, fmap_valid hv hD hH u⟩

/-- **Lemma A**: on `D_Z ∧ Good ∧ H_Z` the clusters are an `𝓕_{Σ,θ}`-partition. -/
theorem partition (hv : Valid S ρ k) {θ : ℝ} {small : Bool} (hD : D d S ρ x)
    (hG : Good d S ρ small x) (hH : Hev d S ρ θ x) :
    Function.Surjective (fpt hv hD hH) ∧ IsPMorphism (Rx x) (RF d θ) (fpt hv hD hH) := by
  obtain ⟨hSS, hcin, hcout, hA⟩ := (Pre_iff hv x).1 hD.1
  have nbS : ∀ {u a : Fin n}, ¬ bulk S u x → a ∈ S → x (u, a) = false := fun hb ha => by
    by_contra h; exact hb ⟨_, ha, by simpa using h⟩
  refine ⟨?_, ⟨?_, ?_⟩⟩
  · -- surjective
    rintro ⟨p, hp⟩
    cases p with
    | role j => exact ⟨ρ j, Subtype.ext (fmap_rho hv j)⟩
    | part I =>
      obtain ⟨a, ha, rfl⟩ := hH.h1 I (mem_parts.2 hp)
      exact ⟨a, Subtype.ext (fmap_S hv ha)⟩
    | ecl o =>
      obtain ⟨i, hi⟩ := mem_Pi.1 hp
      obtain ⟨v, hvZ, hb, ho, -⟩ := hG.g5 o i hi
      exact ⟨v, Subtype.ext (by show fmap d S ρ x v = _; rw [fmap_nb hv hvZ hb, ho])⟩
    | blk K o M =>
      obtain ⟨v, hvZ, hb, hK, ho, hM, -⟩ := hH.h5 K o M hp
      exact ⟨v, Subtype.ext (by show fmap d S ρ x v = _; rw [fmap_bulk hv hvZ hb, hK, ho, hM])⟩
  · -- forth
    intro u u' huu
    simp only [Rx] at huu
    show arr d (fmap d S ρ x u) (fmap d S ρ x u') = true
    rcases point_cases hv u with hu | ⟨j, rfl⟩ | hu
    · rw [fmap_S hv hu]
      rcases point_cases hv u' with hu' | ⟨j', rfl⟩ | hu'
      · rw [hSS u hu u' hu'] at huu; exact absurd huu (by simp)
      · rw [fmap_rho hv]
        simp only [arr, Spart]
        have : d.cin j' = false := by
          by_contra h; rw [hcin j' (by simpa using h) u hu] at huu; exact absurd huu (by simp)
        simp [this, huu]
      · by_cases hb : bulk S u' x
        · rw [fmap_bulk hv hu' hb]; rfl
        · rw [fmap_nb hv hu' hb]; rfl
    · rw [fmap_rho hv]
      rcases point_cases hv u' with hu' | ⟨j', rfl⟩ | hu'
      · rw [fmap_S hv hu']
        simp only [arr]
        have : d.cout j = false := by
          by_contra h; rw [hcout j (by simpa using h) u' hu'] at huu; exact absurd huu (by simp)
        simp [this]
      · rw [fmap_rho hv]; simp only [arr]; rw [← hA]; exact huu
      · by_cases hb : bulk S u' x
        · rw [fmap_bulk hv hu' hb]; rfl
        · rw [fmap_nb hv hu' hb]
          simp only [arr, decide_eq_true_eq]
          exact ⟨ib ρ u' x, forb_of_ok hD hu' hb, huu⟩
    · by_cases hb : bulk S u x
      · rw [fmap_bulk hv hu hb]
        rcases point_cases hv u' with hu' | ⟨j', rfl⟩ | hu'
        · rw [fmap_S hv hu']
          simp only [arr, decide_eq_true_eq]
          exact mem_Kset.2 ⟨u', hu', huu, rfl⟩
        · rw [fmap_rho hv]; exact huu
        · by_cases hb' : bulk S u' x
          · rw [fmap_bulk hv hu' hb']; rfl
          · rw [fmap_nb hv hu' hb']
            simp only [arr, decide_eq_true_eq]
            intro hM
            have := (mem_Mset.1 hM).2 u' (mem_Nset.2 ⟨hu', hb', rfl⟩)
            rw [this] at huu; exact absurd huu (by simp)
      · rw [fmap_nb hv hu hb]
        rcases point_cases hv u' with hu' | ⟨j', rfl⟩ | hu'
        · rw [nbS hb hu'] at huu; exact absurd huu (by simp)
        · rw [fmap_rho hv]; exact huu
        · by_cases hb' : bulk S u' x
          · rw [fmap_bulk hv hu' hb']; rfl
          · rw [fmap_nb hv hu' hb']; rfl
  · -- back
    rintro u ⟨p, hp⟩ hup
    change arr d (fmap d S ρ x u) p = true at hup
    -- the bulk targets, from any point that is not a role
    have toBlk : ∀ w, w ∉ univ.image ρ → ∀ K o M (hp' : valid d θ (.blk K o M)),
        ∃ v, Rx x w v ∧ fpt hv hD hH v = ⟨.blk K o M, hp'⟩ := by
      intro w hw K o M hp'
      obtain ⟨v, hvZ, hb, hK, ho, hM, hx⟩ := hH.h6 w hw K o M hp'
      exact ⟨v, hx, Subtype.ext (by
        show fmap d S ρ x v = _; rw [fmap_bulk hv hvZ hb, hK, ho, hM])⟩
    have toEcl : ∀ w, (∀ π ∈ Pi d, ∃ e ∈ Nset S ρ π x, x (w, e) = true) →
        ∀ π (hp' : valid d θ (.ecl π)), ∃ v, Rx x w v ∧ fpt hv hD hH v = ⟨.ecl π, hp'⟩ := by
      intro w hw π hp'
      obtain ⟨e, he, hx⟩ := hw π hp'
      obtain ⟨heZ, hb, ho⟩ := mem_Nset.1 he
      exact ⟨e, hx, Subtype.ext (by show fmap d S ρ x e = _; rw [fmap_nb hv heZ hb, ho])⟩
    rcases point_cases hv u with hu | ⟨j, rfl⟩ | hu
    · rw [fmap_S hv hu] at hup
      cases p with
      | role j =>
        refine ⟨ρ j, ?_, Subtype.ext (fmap_rho hv j)⟩
        simp only [arr, Spart] at hup
        by_cases hc : d.cin j <;> simp_all [Rx]
      | part I => exact absurd hup (by simp [arr])
      | ecl π => exact toEcl u (hH.h3S u hu) π hp
      | blk K o M => exact toBlk u (notMem_image_of_S hv hu) K o M hp
    · rw [fmap_rho hv] at hup
      cases p with
      | role j' =>
        exact ⟨ρ j', by simp only [Rx]; rw [hA]; exact hup, Subtype.ext (fmap_rho hv j')⟩
      | part I =>
        simp only [arr, Bool.not_eq_eq_eq_not, Bool.not_true] at hup
        obtain ⟨a, ha, hI, hx⟩ := hH.h4 j hup I (mem_parts.2 hp)
        exact ⟨a, hx, Subtype.ext (by show fmap d S ρ x a = _; rw [fmap_S hv ha, hI])⟩
      | ecl π =>
        simp only [arr, decide_eq_true_eq] at hup
        obtain ⟨i, hi, hij⟩ := hup
        obtain ⟨v, hvZ, hb, ho, hib⟩ := hG.g5 π i hi
        refine ⟨v, ?_, Subtype.ext (by show fmap d S ρ x v = _; rw [fmap_nb hv hvZ hb, ho])⟩
        have := congrFun hib j
        simp only [ib] at this
        simp only [Rx]; rw [this]; exact hij
      | blk K o M =>
        obtain ⟨v, hvZ, hb, hK, ho, hM, hx⟩ := hH.h5 K o M hp
        exact ⟨v, hx j, Subtype.ext (by
          show fmap d S ρ x v = _; rw [fmap_bulk hv hvZ hb, hK, ho, hM])⟩
    · by_cases hb : bulk S u x
      · rw [fmap_bulk hv hu hb] at hup
        cases p with
        | role j =>
          exact ⟨ρ j, hup, Subtype.ext (fmap_rho hv j)⟩
        | part I =>
          simp only [arr, decide_eq_true_eq] at hup
          obtain ⟨a, ha, hx, hI⟩ := mem_Kset.1 hup
          exact ⟨a, hx, Subtype.ext (by show fmap d S ρ x a = _; rw [fmap_S hv ha, hI])⟩
        | ecl π =>
          simp only [arr, decide_eq_true_eq] at hup
          have : ¬ ∀ e ∈ Nset S ρ π x, x (u, e) = false := fun h =>
            hup (mem_Mset.2 ⟨hp, h⟩)
          push Not at this
          obtain ⟨e, he, hx⟩ := this
          obtain ⟨heZ, hb', ho⟩ := mem_Nset.1 he
          exact ⟨e, by simpa [Rx] using hx,
            Subtype.ext (by show fmap d S ρ x e = _; rw [fmap_nb hv heZ hb', ho])⟩
        | blk K o M => exact toBlk u (notMem_image_of_O hu) K o M hp
      · rw [fmap_nb hv hu hb] at hup
        cases p with
        | role j => exact ⟨ρ j, hup, Subtype.ext (fmap_rho hv j)⟩
        | part I => exact absurd hup (by simp [arr])
        | ecl π => exact toEcl u (hH.h3O u hu hb) π hp
        | blk K o M => exact toBlk u (notMem_image_of_O hu) K o M hp

end Modal.S224
