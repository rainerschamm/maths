import Maths.Random.S224Fail

/-!
# S224: the bounds for (P5), (P6) and the empty labels, and Lemma B given the key

* `bnd5`, `bnd6`, `bnd7` (see `S224Fail.lean`);
* `bnd_key`: `P(D_Z ∧ key x = y ∧ ¬ H_Z) ≤ P(D_Z ∧ key x = y) β(y)`, for a key whose parts and
  classes are non-empty, with `β(y)` the sum of the six bounds (`beta`).
-/

set_option linter.unusedSectionVars false

namespace Modal.S224

open Modal.S223 Modal.Random Modal.S236 Finset
open Modal.S207 (Rx)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : Dat ι} {n : ℕ}
variable {S : Finset (Fin n)} {ρ : ι → Fin n} {k : ℕ}

/-- Two frames that agree on the pattern of `v` and on the arrows from `v` to outside points. -/
lemma agree_Kp_row {v : Fin n} {x z : St n}
    (h : ∀ a ∈ (↑(Kp S ρ v ∪ {v} ×ˢ (Zs S ρ)ᶜ) : Set (Fin n × Fin n)), x a = z a)
    (y : KeyT ι n) :
    (bulk S v x ↔ bulk S v z) ∧ K0 S y v x = K0 S y v z ∧ ob ρ v x = ob ρ v z ∧
      M0 d S ρ y v x = M0 d S ρ y v z ∧ ib ρ v x = ib ρ v z := by
  have hK : ∀ a ∈ (↑(Kp S ρ v) : Set _), x a = z a := fun a ha =>
    h a (by simp only [coe_union]; exact Or.inl ha)
  have hS : ∀ a ∈ S, x (v, a) = z (v, a) := fun a ha =>
    hK (v, a) (by rw [mem_coe, mem_Kp]; exact Or.inl ⟨by rfl, ha⟩)
  have hO : ∀ e, e ∉ Zs S ρ → x (v, e) = z (v, e) := fun e he =>
    h (v, e) (by simp [he])
  refine ⟨dep_bulk v x z hK, ?_, ob_eq hK, ?_, ib_eq hK⟩
  · ext I; rw [mem_K0, mem_K0]
    exact exists_congr fun a => and_congr_right fun ha => by rw [hS a ha]
  · ext π; rw [mem_M0, mem_M0]
    exact and_congr_right fun _ => forall₂_congr fun e he => by rw [hO e (mem_N0.1 he).1]

lemma kx_row : KxOK S ρ (fun u => {u} ×ˢ (Zs S ρ)ᶜ) := by
  refine ⟨fun u _ a ha => Or.inr ?_, fun u _ u' _ h => ?_⟩
  · obtain ⟨h1, h2⟩ := mem_product.1 ha
    exact ⟨mem_singleton.1 h1, mem_compl.1 h2⟩
  · rw [disjoint_left]; intro a h1 h2
    exact h ((mem_singleton.1 (mem_product.1 h1).1).symm.trans
      (mem_singleton.1 (mem_product.1 h2).1))

/-- The bulk points of a key. -/
noncomputable def Ub (S : Finset (Fin n)) (ρ : ι → Fin n) (y : KeyT ι n) : Finset (Fin n) := by
  classical exact (Zs S ρ)ᶜ.filter fun v => y.1 v = none

lemma mem_Ub {y : KeyT ι n} {v : Fin n} : v ∈ Ub S ρ y ↔ v ∉ Zs S ρ ∧ y.1 v = none := by
  classical unfold Ub; simp

variable (d S ρ) in
/-- The lower bound `c` of (P5). -/
noncomputable def c5 (y : KeyT ι n) (t : Finset (ι → Bool) × (ι → Bool) × Finset (ι → Bool)) :
    ℝ :=
  (1 / 4 : ℝ) ^ Fintype.card ι * ((1 / 2) ^ (t.1.card + (Pi d \ t.2.2).card) *
    (1 / 2) ^ ((SA S y t.1).card + (NB S ρ y t.2.2).card))

lemma c5_nonneg (y : KeyT ι n) (t : Finset (ι → Bool) × (ι → Bool) × Finset (ι → Bool)) :
    0 ≤ c5 d S ρ y t := by unfold c5; positivity

lemma mem_Tri {θ : ℝ} {t : Finset (ι → Bool) × (ι → Bool) × Finset (ι → Bool)} :
    t ∈ Tri d θ ↔ vBlk d θ t.1 t.2.2 := by
  classical unfold Tri; simp

lemma dep_Q5 (y : KeyT ι n) (t : Finset (ι → Bool) × (ι → Bool) × Finset (ι → Bool))
    (v : Fin n) :
    Modal.Random.DependsOn (Q5 d S ρ y t v) ↑(Kp S ρ v ∪ {v} ×ˢ (Zs S ρ)ᶜ) := by
  intro x z h
  obtain ⟨e1, e2, e3, e4, e5⟩ := agree_Kp_row h y
  unfold Q5
  rw [e1, e2, e3, e4]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => forall_congr' fun j => ?_
  have := congrFun e5 j
  simp only [ib] at this
  rw [this]

/-- **(P5)**: no bulk point of an admissible label that all roles see. -/
lemma bnd5 (hv : Valid S ρ k) {y : KeyT ι n} {x₀ : St n} (hy : key d S ρ x₀ = y)
    (hS0 : ∀ I ∈ parts d, (S0 S y I).Nonempty) (hN0 : ∀ π ∈ Pi d, (N0 S ρ y π).Nonempty)
    {θ : ℝ} {t : Finset (ι → Bool) × (ι → Bool) × Finset (ι → Bool)} (ht : t ∈ Tri d θ) :
    pr (1 / 2) (fun x => Cnd d S ρ y x ∧ ¬ ∃ v ∉ Zs S ρ, Q5 d S ρ y t v x) ≤
      pr (1 / 2) (Cnd d S ρ y) * (1 - c5 d S ρ y t) ^ (Ub S ρ y).card := by
  obtain ⟨hKne, hKp, hMp, -⟩ := mem_Tri.1 ht
  refine pr_cnd_noQ hy (Q5 d S ρ y t) _ kx_row (fun v _ => dep_Q5 y t v) (fun v x h => h.1)
    (Ub S ρ y) (fun v hv' => mem_compl.2 (mem_Ub.1 hv').1) (fun v hv' => (mem_Ub.1 hv').2)
    (c5_nonneg y t) fun v hv' => ?_
  refine (pr_HM_roles_ge hv hKp hS0 hN0 (mem_Ub.1 hv').1 t.2.1 (fun _ => true)).trans
    (pr_mono half_pos' half_le_one' fun x hx => ?_)
  obtain ⟨hb, hK, hM⟩ := HM_imp hKne hMp hx.1
  refine ⟨hb, hK, hx.2.1, hM, fun j => ?_⟩
  have := congrFun hx.2.2 j
  simpa [ib] using this

/-- The extra coordinates of (P6). -/
def kx6 (S : Finset (Fin n)) (ρ : ι → Fin n) (w : Fin n) (u : Fin n) :
    Finset (Fin n × Fin n) := if u = w then ∅ else {u} ×ˢ (Zs S ρ)ᶜ ∪ {(w, u)}

lemma kx6_ok {w : Fin n} (hw : w ∉ univ.image ρ) : KxOK S ρ (kx6 S ρ w) := by
  refine ⟨fun u _ a ha => ?_, fun u _ u' _ h => ?_⟩
  · unfold kx6 at ha
    split_ifs at ha with huw
    · exact absurd ha (notMem_empty a)
    · rcases mem_union.1 ha with ha | ha
      · obtain ⟨h1, h2⟩ := mem_product.1 ha
        exact Or.inr ⟨mem_singleton.1 h1, mem_compl.1 h2⟩
      · rw [mem_singleton] at ha; subst ha; exact Or.inl ⟨rfl, hw⟩
  · unfold kx6
    by_cases h1 : u = w
    · rw [if_pos h1]; exact disjoint_empty_left _
    by_cases h2 : u' = w
    · rw [if_pos h2]; exact disjoint_empty_right _
    rw [if_neg h1, if_neg h2, disjoint_left]
    intro a ha hb
    rcases mem_union.1 ha with ha | ha <;> rcases mem_union.1 hb with hb | hb
    · exact h ((mem_singleton.1 (mem_product.1 ha).1).symm.trans
        (mem_singleton.1 (mem_product.1 hb).1))
    · rw [mem_singleton] at hb; subst hb
      exact h1 (mem_singleton.1 (mem_product.1 ha).1).symm
    · rw [mem_singleton] at ha; subst ha
      exact h2 (mem_singleton.1 (mem_product.1 hb).1).symm
    · rw [mem_singleton] at ha hb; rw [ha] at hb
      exact h (Prod.mk.inj hb).2

lemma dep_Q6 (y : KeyT ι n) (w : Fin n) (t : Finset (ι → Bool) × (ι → Bool) × Finset (ι → Bool))
    (v : Fin n) : Modal.Random.DependsOn (Q6 d S ρ y w t v) ↑(Kp S ρ v ∪ kx6 S ρ w v) := by
  intro x z h
  by_cases hvw : v = w
  · simp [Q6, hvw]
  have h' : ∀ a ∈ (↑(Kp S ρ v ∪ {v} ×ˢ (Zs S ρ)ᶜ) : Set (Fin n × Fin n)), x a = z a :=
    fun a ha => h a (by
      simp only [kx6, if_neg hvw, coe_union, Set.mem_union] at ha ⊢; tauto)
  have hw : x (w, v) = z (w, v) := h _ (by simp [kx6, hvw])
  obtain ⟨e1, e2, e3, e4, -⟩ := agree_Kp_row h' y
  unfold Q6
  rw [e1, e2, e3, e4, hw]

/-- **(P6)**: no bulk point of an admissible label that a given point that is not a role sees. -/
lemma bnd6 (hv : Valid S ρ k) {y : KeyT ι n} {x₀ : St n} (hy : key d S ρ x₀ = y)
    (hS0 : ∀ I ∈ parts d, (S0 S y I).Nonempty) (hN0 : ∀ π ∈ Pi d, (N0 S ρ y π).Nonempty)
    {θ : ℝ} {t : Finset (ι → Bool) × (ι → Bool) × Finset (ι → Bool)} (ht : t ∈ Tri d θ)
    {w : Fin n} (hw : w ∉ univ.image ρ) :
    pr (1 / 2) (fun x => Cnd d S ρ y x ∧ ¬ ∃ v ∉ Zs S ρ, Q6 d S ρ y w t v x) ≤
      pr (1 / 2) (Cnd d S ρ y) * (1 - c5 d S ρ y t / 2) ^ ((Ub S ρ y).card - 1) := by
  obtain ⟨hKne, hKp, hMp, -⟩ := mem_Tri.1 ht
  have h := pr_cnd_noQ (c := c5 d S ρ y t / 2) hy (Q6 d S ρ y w t) _ (kx6_ok hw) (fun v _ => dep_Q6
      y w t v)
    (fun v x h => h.2.1) ((Ub S ρ y).erase w)
    (fun v hv' => mem_compl.2 (mem_Ub.1 (mem_of_mem_erase hv')).1)
    (fun v hv' => (mem_Ub.1 (mem_of_mem_erase hv')).2)
    (by have := c5_nonneg (d := d) (S := S) (ρ := ρ) y t; positivity) fun v hv' => by
      have hvw := ne_of_mem_erase hv'
      have hvZ := (mem_Ub.1 (mem_of_mem_erase hv')).1
      have hA := pr_HM_roles_ge (M := t.2.2) hv hKp hS0 hN0 hvZ t.2.1 (fun _ => true)
      have hdep : Modal.Random.DependsOn (fun x => HM (d := d) S ρ y t.1 t.2.2 v x ∧
          (ob ρ v x = t.2.1 ∧ ib ρ v x = fun _ => true)) (↑(Rv S ρ v) ∪ Set.range (roleArr ρ v)) :=
        (dep_HM y t.1 t.2.2 v).and (dep_roles v (fun o' i' => o' = t.2.1 ∧ i' = fun _ => true))
      have hnot : (w, v) ∉ (↑(Rv S ρ v) ∪ Set.range (roleArr ρ v) : Set (Fin n × Fin n)) := by
        rintro (h1 | ⟨c, hc⟩)
        · exact hvw (mem_singleton.1 (mem_product.1 (mem_coe.1 h1)).1).symm
        · cases c with
          | inl j => exact hvw (Prod.mk.inj hc).1
          | inr j => exact hw (mem_image.2 ⟨j, mem_univ _, (Prod.mk.inj hc).1⟩)
      have hc := pr_coin hdep hnot
      refine le_trans ?_ ((le_of_eq hc.symm).trans (pr_mono half_pos' half_le_one'
        fun x hx => ?_))
      · have h5 : c5 d S ρ y t ≤ _ := hA
        linarith
      · obtain ⟨hb, hK, hM⟩ := HM_imp hKne hMp hx.1.1
        exact ⟨hvw, hb, hK, hx.1.2.1, hM, hx.2⟩
  refine h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ?_ ?_ ?_) (pr_nonneg' _))
  · have : c5 d S ρ y t ≤ 1 := by
      unfold c5
      have h1 : (1 / 4 : ℝ) ^ Fintype.card ι ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h2 : (1 / 2 : ℝ) ^ (t.1.card + (Pi d \ t.2.2).card) ≤ 1 :=
        pow_le_one₀ (by norm_num) (by norm_num)
      have h3 : (1 / 2 : ℝ) ^ ((SA S y t.1).card + (NB S ρ y t.2.2).card) ≤ 1 :=
        pow_le_one₀ (by norm_num) (by norm_num)
      have := c5_nonneg (d := d) (S := S) (ρ := ρ) y t
      calc _ ≤ (1 : ℝ) * (1 * 1) := by gcongr
        _ = 1 := by ring
    linarith
  · have := c5_nonneg (d := d) (S := S) (ρ := ρ) y t; linarith
  · have := card_erase_le (s := Ub S ρ y) (a := w)
    have := pred_card_le_card_erase (s := Ub S ρ y) (a := w)
    omega

lemma dep_B7 (y : KeyT ι n) (KM : Finset (ι → Bool) × Finset (ι → Bool)) (v : Fin n) :
    Modal.Random.DependsOn (B7 d S ρ y KM v) ↑(Kp S ρ v ∪ {v} ×ˢ (Zs S ρ)ᶜ) := by
  intro x z h
  obtain ⟨e1, e2, -, e4, -⟩ := agree_Kp_row h y
  unfold B7; rw [e1, e2, e4]

/-- **(P5) for `δ ≥ 1`**: a given point has a label `(K, M)`. -/
lemma bnd7 (hv : Valid S ρ k) (hk : 1 ≤ k) {y : KeyT ι n} {x₀ : St n} (hy : key d S ρ x₀ = y)
    {v : Fin n} (hvZ : v ∉ Zs S ρ) (KM : Finset (ι → Bool) × Finset (ι → Bool))
    (hM : KM.2 ⊆ Pi d) :
    pr (1 / 2) (fun x => Cnd d S ρ y x ∧ B7 d S ρ y KM v x) ≤
      pr (1 / 2) (Cnd d S ρ y) * (2 * (1 / 2) ^ ((SA S y KM.1).card + (NB S ρ y KM.2).card)) := by
  refine (pr_cnd_Q hv hk hy hvZ (B7 d S ρ y KM v) _ (fun a ha => ?_) (dep_B7 y KM v)
    (fun x h => h.1)).trans (mul_le_mul_of_nonneg_left ?_ (pr_nonneg' _))
  · obtain ⟨h1, h2⟩ := mem_product.1 ha
    exact ⟨mem_singleton.1 h1, mem_compl.1 h2⟩
  have hdisj : Disjoint (SA S y KM.1) (NB S ρ y KM.2) := by
    rw [disjoint_left]; intro a h1 h2
    exact (mem_NB.1 h2).1 (S_sub_Zs (mem_SA.1 h1).1)
  have h := pr_mono (p := (1 / 2 : ℝ)) half_pos' half_le_one' (A := B7 d S ρ y KM v)
    (B := fun x => ∀ c ∈ {v} ×ˢ (SA S y KM.1 ∪ NB S ρ y KM.2), x c = false) (fun x hx c hc => by
      obtain ⟨-, hK, hM'⟩ := hx
      obtain ⟨h1, h2⟩ := mem_product.1 hc
      rw [mem_singleton] at h1
      rcases c with ⟨c1, c2⟩
      simp only at h1 h2; subst h1
      rcases mem_union.1 h2 with h2 | h2
      · obtain ⟨ha, hI⟩ := mem_SA.1 h2
        by_contra hx
        exact hI (hK ▸ mem_K0.2 ⟨c2, ha, by simpa using hx, rfl⟩)
      · obtain ⟨-, π, hπ, e⟩ := mem_NB.1 h2
        have : π ∈ M0 d S ρ y c1 x := hM' ▸ hπ
        exact (mem_M0.1 this).2 c2 (mem_N0.2 ⟨(mem_NB.1 h2).1, e⟩))
  rw [pr_allFalse, card_product, card_singleton, one_mul, card_union_of_disjoint hdisj] at h
  norm_num at h ⊢
  linarith

end Modal.S224
