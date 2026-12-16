import Maths.Random.S226Swap
import Maths.Statements.S224

/-!
# S226 (b): the frame `𝓕'_{Σ,θ}`, Lemma B by transfer, and the partition lemma

The frame of Theorem 226(b) is Theorem 224's frame for the abstract data `e.d` (points `FPt`,
`Maths/Random/S224Frame.lean`; since every role has a prescribed block `G → j`, there is one part,
the block `G` itself, the book's point `g`) with two rows changed (`arr6`, `RF6`): the part sees
itself (`g → g`: the book's (S6)) and sees the role `j` iff `cv j` (`g → δ` for `D`, `g ↛ p`).
As in Theorem 224 every role is its own point (the book merges `D` into one point `δ`).

* `dep_hev`, `pr_D6_notHev`: Theorem 224's event `H_Z` (`Hev`) does not look at the arrows from
  the block into `Z`, so Theorem 224's Lemma B (`lemmaB`) transfers to `D6` as Lemma 2 did.
* `partition6` (the book's partition, Theorem 224's Lemma A adapted): on `D6 ∧ Good6 ∧ H_Z` the
  clusters (`fmap` of Theorem 224) are an `𝓕'_{Σ,θ}`-partition: an onto p-morphism.
* `of_config6`: the partition and the type of `r` in `𝓕'_{Σ,θ}` under `VF` (true at the block
  and at the roles of colour 1), by the p-morphism from the type computed in `tp3_r6`.
-/

set_option linter.unusedSectionVars false

namespace Modal.S226

open Modal.S224 Modal.S223 Modal.Random Modal.S236 Finset
open Modal.S207 (Rx)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {e : Dat6 ι} {n k : ℕ}
  {S : Finset (Fin n)} {ρ : ι → Fin n} {θ : ℝ} {x : Modal.S223.St n}

/-! ## `H_Z` does not look at the arrows from the block into `Z` -/

section congr

variable (hv : Valid S ρ k) (hcin : ∀ j, e.d.cin j = true) {y : Modal.S223.St n}
  (h : ∀ c : Fin n × Fin n, (c.1 ∉ S ∨ c.2 ∉ Zs S ρ) → x c = y c)
include hv hcin h

lemma Spart_congr (a : Fin n) : Spart e.d ρ x a = Spart e.d ρ y a := by
  funext j; simp [Spart, hcin j]

lemma Nset_congr (π : ι → Bool) : Nset S ρ π x = Nset S ρ π y := by
  ext v
  rw [mem_Nset, mem_Nset]
  refine and_congr_right fun hvZ => ?_
  rw [bulk_congr hv h hvZ, ob_congr hv h hvZ]

lemma Kset_congr {v : Fin n} (hvZ : v ∉ Zs S ρ) : Kset e.d S ρ v x = Kset e.d S ρ v y := by
  classical
  unfold Kset
  have e1 : S.filter (fun a => x (v, a) = true) = S.filter (fun a => y (v, a) = true) :=
    filter_congr fun a _ => by rw [h (v, a) (Or.inl fun h' => hvZ (S_sub_Zs h'))]
  rw [e1]
  exact image_congr fun a _ => Spart_congr hv hcin h a

lemma Mset_congr (v : Fin n) : Mset e.d S ρ v x = Mset e.d S ρ v y := by
  classical
  unfold Mset
  refine filter_congr fun π _ => ?_
  rw [Nset_congr hv hcin h π]
  refine forall₂_congr fun e' he => ?_
  rw [h (v, e') (Or.inr (mem_Nset.1 he).1)]

lemma hev_imp (hH : Hev e.d S ρ θ x) : Hev e.d S ρ θ y := by
  have hout : ∀ w v, v ∉ Zs S ρ → x (w, v) = y (w, v) := fun w v hv' => h (w, v) (Or.inr hv')
  have hN := Nset_congr hv hcin h
  have hS := Spart_congr hv hcin h
  refine ⟨fun I hI => ?_, fun a ha π hπ => ?_, fun u hu hb π hπ => ?_, fun j hj I hI => ?_,
    fun K o M hK => ?_, fun w hw K o M hK => ?_, fun v hvZ hb => ?_⟩
  · obtain ⟨a, ha, hI'⟩ := hH.h1 I hI
    exact ⟨a, ha, by rw [← hS]; exact hI'⟩
  · obtain ⟨e', he, hx⟩ := hH.h3S a ha π hπ
    exact ⟨e', by rw [← hN]; exact he, by rw [← hout a e' (mem_Nset.1 he).1]; exact hx⟩
  · obtain ⟨e', he, hx⟩ := hH.h3O u hu (fun hb' => hb ((bulk_congr hv h hu).1 hb')) π hπ
    exact ⟨e', by rw [← hN]; exact he, by rw [← hout u e' (mem_Nset.1 he).1]; exact hx⟩
  · obtain ⟨a, ha, hI', hx⟩ := hH.h4 j hj I hI
    exact ⟨a, ha, by rw [← hS]; exact hI', by rw [← h (ρ j, a) (Or.inl (hv.2.2 j))]; exact hx⟩
  · obtain ⟨v, hvZ, hb, hK', ho, hM, hx⟩ := hH.h5 K o M hK
    exact ⟨v, hvZ, (bulk_congr hv h hvZ).1 hb, by rw [← Kset_congr hv hcin h hvZ]; exact hK',
      by rw [← ob_congr hv h hvZ]; exact ho, by rw [← Mset_congr hv hcin h]; exact hM,
      fun j => by rw [← hout _ v hvZ]; exact hx j⟩
  · obtain ⟨v, hvZ, hb, hK', ho, hM, hx⟩ := hH.h6 w hw K o M hK
    exact ⟨v, hvZ, (bulk_congr hv h hvZ).1 hb, by rw [← Kset_congr hv hcin h hvZ]; exact hK',
      by rw [← ob_congr hv h hvZ]; exact ho, by rw [← Mset_congr hv hcin h]; exact hM,
      by rw [← hout w v hvZ]; exact hx⟩
  · have := hH.h7 v hvZ ((bulk_congr hv h hvZ).2 hb)
    rwa [Kset_congr hv hcin h hvZ, Mset_congr hv hcin h] at this

end congr

lemma dep_hev (hv : Valid S ρ k) (hcin : ∀ j, e.d.cin j = true) :
    Modal.Random.DependsOn (Hev e.d S ρ θ) (↑(SZ S ρ) : Set (Fin n × Fin n))ᶜ := by
  intro x y hxy
  have h : ∀ c : Fin n × Fin n, (c.1 ∉ S ∨ c.2 ∉ Zs S ρ) → x c = y c := fun c hc =>
    hxy c (notMem_SZ hc)
  exact ⟨hev_imp hv hcin h, hev_imp hv hcin fun c hc => (h c hc).symm⟩

/-- **Lemma B for `D6`**, by transfer. -/
theorem pr_D6_notHev (hv : Valid S ρ k) (hcin : ∀ j, e.d.cin j = true) {b : ℝ}
    (hB : pr (1 / 2) (fun x => D e.d S ρ x ∧ ¬ Hev e.d S ρ θ x) ≤ PD e.d n k * b) :
    pr (1 / 2) (fun x => D6 e S ρ x ∧ ¬ Hev e.d S ρ θ x) ≤ PD6 e.d n k * b := by
  rw [pr_D6_and (e := e) hv hcin (dep_hev (θ := θ) hv hcin).not, PD6_eq hcin]
  have : (0 : ℝ) ≤ 2 ^ (k ^ 2) := by positivity
  calc (2 : ℝ) ^ (k ^ 2) * pr (1 / 2) (fun x => D e.d S ρ x ∧ ¬ Hev e.d S ρ θ x)
      ≤ 2 ^ (k ^ 2) * (PD e.d n k * b) := mul_le_mul_of_nonneg_left hB this
    _ = _ := by ring

/-! ## The frame -/

/-- The arrows of `𝓕'_{Σ,θ}`: Theorem 224's, with the part (the block `G`) seeing itself and the
roles `j` with `cv j`. -/
def arr6 (e : Dat6 ι) : Pt ι → Pt ι → Bool
  | .role j, .role j' => e.d.A j j'
  | .role j, .part _ => !e.d.cout j
  | .role j, .ecl o => decide (∃ i, e.d.forb o i = false ∧ i j = true)
  | .role _, .blk _ _ _ => true
  | .part _, .role j => e.cv j
  | .part _, .part _ => true
  | .part _, .ecl _ => true
  | .part _, .blk _ _ _ => true
  | .ecl o, .role j => o j
  | .ecl _, .part _ => false
  | .ecl _, .ecl _ => true
  | .ecl _, .blk _ _ _ => true
  | .blk _ o _, .role j => o j
  | .blk K _ _, .part I => decide (I ∈ K)
  | .blk _ _ M, .ecl π => decide (π ∉ M)
  | .blk _ _ _, .blk _ _ _ => true

variable (e) in
/-- **The frame `𝓕'_{Σ,θ}`.** -/
def RF6 (θ : ℝ) (p p' : FPt e.d θ) : Prop := arr6 e p.1 p'.1 = true

variable (e) in
/-- **The central point** `v_{G, 1, ∅}`. -/
theorem central6 (θ : ℝ) : IsCentral (RF6 e θ) ⟨ctr e.d, ctr_valid e.d θ⟩ := by
  refine ⟨rfl, fun ⟨p, hp⟩ => ⟨?_, ?_⟩⟩
  · cases p with
    | role j => rfl
    | part I => simp [RF6, arr6, ctr, parts]; exact hp
    | ecl o => simp [RF6, arr6, ctr]
    | blk K o M => rfl
  · cases p <;> rfl

/-! ## The partition -/

lemma forb_of_ok6 {v : Fin n} (hD : D6 e S ρ x) (hvZ : v ∉ Zs S ρ) (hb : ¬ bulk S v x) :
    e.d.forb (ob ρ v x) (ib ρ v x) = false := by
  rcases hD.2.2.2 v (mem_compl.2 hvZ) with h | h
  · exact absurd h hb
  · exact h

lemma fmap_valid6 (hv : Valid S ρ k) (hD : D6 e S ρ x) (hH : Hev e.d S ρ θ x)
    (u : Fin n) : valid e.d θ (fmap e.d S ρ x u) := by
  rcases point_cases hv u with hu | ⟨j, rfl⟩ | hu
  · rw [fmap_S hv hu]; exact vPart_Spart u
  · rw [fmap_rho hv]; trivial
  · by_cases hb : bulk S u x
    · rw [fmap_bulk hv hu hb]
      refine ⟨?_, fun I hI => ?_, fun π hπ => (mem_Mset.1 hπ).1, hH.h7 u hu hb⟩
      · obtain ⟨a, ha, hx⟩ := hb
        exact ⟨Spart e.d ρ x a, mem_Kset.2 ⟨a, ha, hx, rfl⟩⟩
      · obtain ⟨a, -, -, rfl⟩ := mem_Kset.1 hI
        exact mem_parts.2 (vPart_Spart a)
    · rw [fmap_nb hv hu hb]
      exact mem_Pi.2 ⟨_, forb_of_ok6 hD hu hb⟩

/-- The map into `𝓕'_{Σ,θ}`. -/
noncomputable def fpt6 (hv : Valid S ρ k) (hD : D6 e S ρ x) (hH : Hev e.d S ρ θ x)
    (u : Fin n) : FPt e.d θ := ⟨fmap e.d S ρ x u, fmap_valid6 hv hD hH u⟩

lemma part_eq (hcin : ∀ j, e.d.cin j = true) {I I' : ι → Bool} (hI : vPart e.d I)
    (hI' : vPart e.d I') : I = I' := by
  funext j
  have h1 := hI j; have h2 := hI' j
  rw [hcin j] at h1 h2
  cases h : I j <;> cases h' : I' j <;> simp_all

/-- **The partition lemma**: on `D6 ∧ Good6 ∧ H_Z` the clusters are an `𝓕'_{Σ,θ}`-partition. -/
theorem partition6 (hv : Valid S ρ k) (hwf : e.WF6) {small : Bool} (hD : D6 e S ρ x)
    (hG : Good6 e S ρ small x) (hH : Hev e.d S ρ θ x) :
    Function.Surjective (fpt6 hv hD hH) ∧ IsPMorphism (Rx x) (RF6 e θ) (fpt6 hv hD hH) := by
  obtain ⟨hcv, hcout, hA, -⟩ := (D6_iff hv x).1 hD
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
      obtain ⟨v, hvZ, hb, ho, -⟩ := hG.1.g5 o i hi
      exact ⟨v, Subtype.ext (by show fmap e.d S ρ x v = _; rw [fmap_nb hv hvZ hb, ho])⟩
    | blk K o M =>
      obtain ⟨v, hvZ, hb, hK, ho, hM, -⟩ := hH.h5 K o M hp
      exact ⟨v, Subtype.ext (by
        show fmap e.d S ρ x v = _; rw [fmap_bulk hv hvZ hb, hK, ho, hM])⟩
  · -- forth
    intro u u' huu
    simp only [Rx] at huu
    show arr6 e (fmap e.d S ρ x u) (fmap e.d S ρ x u') = true
    rcases point_cases hv u with hu | ⟨j, rfl⟩ | hu
    · rw [fmap_S hv hu]
      rcases point_cases hv u' with hu' | ⟨j', rfl⟩ | hu'
      · rw [fmap_S hv hu']; rfl
      · rw [fmap_rho hv]
        simp only [arr6]
        rw [← hcv j' u hu]; exact huu
      · by_cases hb : bulk S u' x
        · rw [fmap_bulk hv hu' hb]; rfl
        · rw [fmap_nb hv hu' hb]; rfl
    · rw [fmap_rho hv]
      rcases point_cases hv u' with hu' | ⟨j', rfl⟩ | hu'
      · rw [fmap_S hv hu']
        simp only [arr6]
        have : e.d.cout j = false := by
          by_contra h; rw [hcout j (by simpa using h) u' hu'] at huu; exact absurd huu (by simp)
        simp [this]
      · rw [fmap_rho hv]; simp only [arr6]; rw [← hA]; exact huu
      · by_cases hb : bulk S u' x
        · rw [fmap_bulk hv hu' hb]; rfl
        · rw [fmap_nb hv hu' hb]
          simp only [arr6, decide_eq_true_eq]
          exact ⟨ib ρ u' x, forb_of_ok6 hD hu' hb, huu⟩
    · by_cases hb : bulk S u x
      · rw [fmap_bulk hv hu hb]
        rcases point_cases hv u' with hu' | ⟨j', rfl⟩ | hu'
        · rw [fmap_S hv hu']
          simp only [arr6, decide_eq_true_eq]
          exact mem_Kset.2 ⟨u', hu', huu, rfl⟩
        · rw [fmap_rho hv]; exact huu
        · by_cases hb' : bulk S u' x
          · rw [fmap_bulk hv hu' hb']; rfl
          · rw [fmap_nb hv hu' hb']
            simp only [arr6, decide_eq_true_eq]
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
    change arr6 e (fmap e.d S ρ x u) p = true at hup
    have toBlk : ∀ w, w ∉ univ.image ρ → ∀ K o M (hp' : valid e.d θ (.blk K o M)),
        ∃ v, Rx x w v ∧ fpt6 hv hD hH v = ⟨.blk K o M, hp'⟩ := by
      intro w hw K o M hp'
      obtain ⟨v, hvZ, hb, hK, ho, hM, hx⟩ := hH.h6 w hw K o M hp'
      exact ⟨v, hx, Subtype.ext (by
        show fmap e.d S ρ x v = _; rw [fmap_bulk hv hvZ hb, hK, ho, hM])⟩
    have toEcl : ∀ w, (∀ π ∈ Pi e.d, ∃ e' ∈ Nset S ρ π x, x (w, e') = true) →
        ∀ π (hp' : valid e.d θ (.ecl π)), ∃ v, Rx x w v ∧ fpt6 hv hD hH v = ⟨.ecl π, hp'⟩ := by
      intro w hw π hp'
      obtain ⟨e', he, hx⟩ := hw π hp'
      obtain ⟨heZ, hb, ho⟩ := mem_Nset.1 he
      exact ⟨e', hx, Subtype.ext (by show fmap e.d S ρ x e' = _; rw [fmap_nb hv heZ hb, ho])⟩
    rcases point_cases hv u with hu | ⟨j, rfl⟩ | hu
    · rw [fmap_S hv hu] at hup
      cases p with
      | role j =>
        refine ⟨ρ j, ?_, Subtype.ext (fmap_rho hv j)⟩
        simp only [arr6] at hup
        simp only [Rx]; rw [hcv j u hu]; exact hup
      | part I =>
        obtain ⟨b, hb, hx⟩ := hG.2 u hu
        exact ⟨b, hx, Subtype.ext (by
          show fmap e.d S ρ x b = _
          rw [fmap_S hv hb, part_eq hwf.cin (vPart_Spart b) hp])⟩
      | ecl π => exact toEcl u (hH.h3S u hu) π hp
      | blk K o M => exact toBlk u (notMem_image_of_S hv hu) K o M hp
    · rw [fmap_rho hv] at hup
      cases p with
      | role j' =>
        exact ⟨ρ j', by simp only [Rx]; rw [hA]; exact hup, Subtype.ext (fmap_rho hv j')⟩
      | part I =>
        simp only [arr6, Bool.not_eq_eq_eq_not, Bool.not_true] at hup
        obtain ⟨a, ha, hI, hx⟩ := hH.h4 j hup I (mem_parts.2 hp)
        exact ⟨a, hx, Subtype.ext (by show fmap e.d S ρ x a = _; rw [fmap_S hv ha, hI])⟩
      | ecl π =>
        simp only [arr6, decide_eq_true_eq] at hup
        obtain ⟨i, hi, hij⟩ := hup
        obtain ⟨v, hvZ, hb, ho, hib⟩ := hG.1.g5 π i hi
        refine ⟨v, ?_, Subtype.ext (by show fmap e.d S ρ x v = _; rw [fmap_nb hv hvZ hb, ho])⟩
        have := congrFun hib j
        simp only [ib] at this
        simp only [Rx]; rw [this]; exact hij
      | blk K o M =>
        obtain ⟨v, hvZ, hb, hK, ho, hM, hx⟩ := hH.h5 K o M hp
        exact ⟨v, hx j, Subtype.ext (by
          show fmap e.d S ρ x v = _; rw [fmap_bulk hv hvZ hb, hK, ho, hM])⟩
    · by_cases hb : bulk S u x
      · rw [fmap_bulk hv hu hb] at hup
        cases p with
        | role j =>
          exact ⟨ρ j, hup, Subtype.ext (fmap_rho hv j)⟩
        | part I =>
          simp only [arr6, decide_eq_true_eq] at hup
          obtain ⟨a, ha, hx, hI⟩ := mem_Kset.1 hup
          exact ⟨a, hx, Subtype.ext (by show fmap e.d S ρ x a = _; rw [fmap_S hv ha, hI])⟩
        | ecl π =>
          simp only [arr6, decide_eq_true_eq] at hup
          have : ¬ ∀ e' ∈ Nset S ρ π x, x (u, e') = false := fun h =>
            hup (mem_Mset.2 ⟨hp, h⟩)
          push Not at this
          obtain ⟨e', he, hx⟩ := this
          obtain ⟨heZ, hb', ho⟩ := mem_Nset.1 he
          exact ⟨e', by simpa [Rx] using hx,
            Subtype.ext (by show fmap e.d S ρ x e' = _; rw [fmap_nb hv heZ hb', ho])⟩
        | blk K o M => exact toBlk u (notMem_image_of_O hu) K o M hp
      · rw [fmap_nb hv hu hb] at hup
        cases p with
        | role j => exact ⟨ρ j, hup, Subtype.ext (fmap_rho hv j)⟩
        | part I => exact absurd hup (by simp [arr6])
        | ecl π => exact toEcl u (hH.h3O u hu hb) π hp
        | blk K o M => exact toBlk u (notMem_image_of_O hu) K o M hp

/-! ## The type of `r` in the frame -/

lemma Val_eq6 (hv : Valid S ρ k) (hD : D6 e S ρ x) (hH : Hev e.d S ρ θ x) :
    Val e.d S ρ = fun a => (fpt6 hv hD hH) ⁻¹' VF e.d θ a := by
  funext a
  ext u
  simp only [Val, VF, Set.mem_setOf_eq, Set.mem_preimage, fpt6]
  rcases point_cases hv u with hu | ⟨j, rfl⟩ | hu
  · rw [fmap_S hv hu]; simp [colP, hu]
  · rw [fmap_rho hv]
    simp only [colP]
    constructor
    · rintro (h | ⟨j', e', hc⟩)
      · exact absurd h (hv.2.2 j)
      · rw [← hv.2.1 e']; exact hc
    · intro h; exact Or.inr ⟨j, rfl, h⟩
  · have h := notMem_Zs.1 hu
    by_cases hb : bulk S u x
    · rw [fmap_bulk hv hu hb]
      simp only [colP, Bool.false_eq_true, iff_false, not_or, not_exists, not_and]
      exact ⟨h.1, fun j e' _ => h.2 j e'⟩
    · rw [fmap_nb hv hu hb]
      simp only [colP, Bool.false_eq_true, iff_false, not_or, not_exists, not_and]
      exact ⟨h.1, fun j e' _ => h.2 j e'⟩

/-- A configuration with `D6 ∧ Good6 ∧ H_Z` gives a partition and the type of `r`. -/
lemma of_config6 (hwf : e.WF6) (hv : Valid S ρ k) {small : Bool} (hD : D6 e S ρ x)
    (hG : Good6 e S ρ small x) (hH : Hev e.d S ρ θ x) :
    MapsOnto (Rx x) (RF6 e θ) ∧
      tp3 (RF6 e θ) (VF e.d θ) ⟨.role e.d.r, trivial⟩ = (e.d.col e.d.r, e.Tcomp small) := by
  obtain ⟨hs, hp⟩ := partition6 hv hwf hD hG hH
  refine ⟨⟨_, hs, hp⟩, ?_⟩
  have ht := tp3_r6 hv hwf hD hG
  rw [← sat_hat3] at ht ⊢
  rw [Val_eq6 hv hD hH, hp.sat_iff] at ht
  have e' : fpt6 hv hD hH (ρ e.d.r) = ⟨.role e.d.r, trivial⟩ := Subtype.ext (fmap_rho hv e.d.r)
  rwa [e'] at ht

end Modal.S226
