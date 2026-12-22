import Maths.Random.S227CFail

/-!
# S227C: the failures 4 to 6, and the bound given the key

* `bndC5`: no free point of an admissible label `(K, o, M, N)` that all roles see
  (`(1 - c/2)^{|U|}`; the factor `1/2` pays for an arrow from `S`, which keeps the point out
  of `W`);
* `bndC6`: none that a given point that is not a role sees (`(1 - c/4)^{|U| - 1}`);
* `bndC7`: a given free point has a label that misses the set `ZZ` (`4 · 2^{-|ZZ|}`);
* `bnd_keyC`: `P(CndC Y ∧ ¬ HevC) ≤ P(CndC Y) · betaC Y`;
* `betaC_le`: `betaC Y ≤ BexprC` when the classes have the expected sizes.
-/

set_option linter.unusedSectionVars false

namespace Modal.S227C

open Modal.S223 Modal.S224 Modal.S227 Modal.Random Modal.S236 Finset
open Modal.S207 (Rx)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {e : Dat7 ι} {n : ℕ}
variable {S : Finset (Fin n)} {ρ : ι → Fin n} {k : ℕ}

/-- Two frames that agree on the pattern of `v`, the arrows from `S` to `v` and the arrows from
`v` to outside points. -/
lemma agreeC {v : Fin n} {x z : St n}
    (h : ∀ a ∈ (↑(Kp S ρ v ∪ (KS S v ∪ {v} ×ˢ (Zs S ρ)ᶜ)) : Set (Fin n × Fin n)), x a = z a)
    (Y : KeyC ι n) :
    (freeP e S ρ v x ↔ freeP e S ρ v z) ∧ K0 S Y.1 v x = K0 S Y.1 v z ∧ ob ρ v x = ob ρ v z ∧
      M0 e.d S ρ Y.1 v x = M0 e.d S ρ Y.1 v z ∧ N0W S ρ Y v x = N0W S ρ Y v z ∧
      ib ρ v x = ib ρ v z := by
  have h1 : ∀ a ∈ (↑(Kp S ρ v ∪ {v} ×ˢ (Zs S ρ)ᶜ) : Set (Fin n × Fin n)), x a = z a :=
    fun a ha => h a (by simp only [coe_union, Set.mem_union] at ha ⊢; tauto)
  have h2 : ∀ a ∈ (↑(Kp S ρ v ∪ KS S v) : Set (Fin n × Fin n)), x a = z a :=
    fun a ha => h a (by simp only [coe_union, Set.mem_union] at ha ⊢; tauto)
  obtain ⟨e1, e2, e3, e4, e5⟩ := agree_Kp_row (d := e.d) h1 Y.1
  have e6 := dep_inW (e := e) (S := S) (ρ := ρ) v x z h2
  refine ⟨?_, e2, e3, e4, ?_, e5⟩
  · unfold freeP; rw [e1, e6]
  · ext o; rw [mem_N0W, mem_N0W]
    exact forall₂_congr fun c hc => by rw [h1 (v, c) (by simp [(mem_Wc0.1 hc).1])]

lemma dep_Q5C (Y : KeyC ι n) (t : LabC ι) (v : Fin n) :
    Modal.Random.DependsOn (Q5C e S ρ Y t v)
      ↑(Kp S ρ v ∪ kxU S (fun u => {u} ×ˢ (Zs S ρ)ᶜ) v) := by
  intro x z h
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := agreeC (e := e) h Y
  unfold Q5C
  rw [e1, e2, e3, e4, e5]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun j => ?_
  have := congrFun e6 j
  simp only [ib] at this
  rw [this]

lemma dep_HMC_roles (Y : KeyC ι n) (K M N : Finset (ι → Bool)) (v : Fin n) (o : ι → Bool) :
    Modal.Random.DependsOn (fun x => HMC e S ρ Y K M N v x ∧
      (ob ρ v x = o ∧ ib ρ v x = fun _ => true)) (↑(Rv S ρ v) ∪ Set.range (roleArr ρ v)) :=
  (dep_HMC Y K M N v).and (dep_roles v (fun o' i' => o' = o ∧ i' = fun _ => true))

lemma disj_HMC_KS (hv : Valid S ρ k) {v : Fin n} (hvZ : v ∉ Zs S ρ) :
    Disjoint (↑(Rv S ρ v) ∪ Set.range (roleArr ρ v) : Set (Fin n × Fin n)) ↑(KS S v) := by
  rw [Set.disjoint_left]
  rintro ⟨a1, a2⟩ ha hb
  obtain ⟨hS, h2⟩ := mem_product.1 (mem_coe.1 hb)
  rw [mem_singleton] at h2
  simp only at hS h2
  rcases ha with ha | ⟨c, hc⟩
  · have := mem_singleton.1 (mem_product.1 (mem_coe.1 ha)).1
    simp only at this
    exact hvZ (S_sub_Zs (this ▸ hS))
  · cases c with
    | inl j =>
      have := (Prod.mk.inj hc).1
      exact hvZ (S_sub_Zs (this ▸ hS))
    | inr j =>
      have := (Prod.mk.inj hc).1
      exact S_notRole hv hS (mem_image.2 ⟨j, mem_univ _, this⟩)

/-- The label with an arrow from `S`. -/
lemma pr_HMC_S_ge (hv : Valid S ρ k) (hk : 1 ≤ k) {Y : KeyC ι n} (hc : ConsK S ρ Y)
    {K M N : Finset (ι → Bool)} (hK : K ⊆ parts e.d)
    (hS0 : ∀ I ∈ parts e.d, (S0 S Y.1 I).Nonempty)
    (hN0 : ∀ π ∈ Pi e.d, (N0 S ρ Y.1 π).Nonempty) (hW0 : ∀ o, (Wc0 S ρ Y o).Nonempty)
    {v : Fin n} (hvZ : v ∉ Zs S ρ) (o : ι → Bool) :
    c5C e S ρ Y K M N / 2 ≤
      pr (1 / 2) (fun x => (HMC e S ρ Y K M N v x ∧
        (ob ρ v x = o ∧ ib ρ v x = fun _ => true)) ∧ ∃ c ∈ KS S v, x c = true) := by
  have h := pr_and (p := (1 / 2 : ℝ)) (dep_HMC_roles (e := e) Y K M N v o) (K' := ↑(KS S v))
    (B := fun x : St n => ∃ c ∈ KS S v, x c = true)
    (fun x z h => exists_congr fun c => and_congr_right fun hc => by rw [h c (mem_coe.2 hc)])
    (disj_HMC_KS hv hvZ)
  rw [h, pr_someTrue, card_product, card_singleton, mul_one, hv.1]
  have hA := pr_HMC_roles_ge (e := e) (M := M) (N := N) hv hc hK hS0 hN0 hW0 hvZ o
    (fun _ => true)
  have ht : (1 / 2 : ℝ) ^ k ≤ 1 / 2 := pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
  have h0 := c5C_nonneg (e := e) (S := S) (ρ := ρ) Y K M N
  norm_num at ht ⊢
  nlinarith

lemma notW_of_KS {v : Fin n} {x : St n} (h : ∃ c ∈ KS S v, x c = true) :
    ¬ inW e S ρ v x := by
  obtain ⟨⟨a, b⟩, hc, hx⟩ := h
  obtain ⟨ha, hb⟩ := mem_product.1 hc
  rw [mem_singleton] at hb
  simp only at hb
  exact notW_of ⟨a, ha, hb ▸ hx⟩

/-- **Failure 4**: no free point of an admissible label that all roles see. -/
lemma bndC5 (hv : Valid S ρ k) (hk : 1 ≤ k) {Y : KeyC ι n} {x₀ : St n}
    (hy : keyC e S ρ x₀ = Y) (hS0 : ∀ I ∈ parts e.d, (S0 S Y.1 I).Nonempty)
    (hN0 : ∀ π ∈ Pi e.d, (N0 S ρ Y.1 π).Nonempty) (hW0 : ∀ o, (Wc0 S ρ Y o).Nonempty)
    {θ : ℝ} {t : LabC ι} (ht : t ∈ TriC e θ) :
    pr (1 / 2) (fun x => CndC e S ρ Y x ∧ ¬ ∃ v ∉ Zs S ρ, Q5C e S ρ Y t v x) ≤
      pr (1 / 2) (CndC e S ρ Y) *
        (1 - c5C e S ρ Y t.1 t.2.2.1 t.2.2.2 / 2) ^ (Uf S ρ Y).card := by
  obtain ⟨hKne, hKp, hMp, -⟩ := mem_TriC.1 ht
  have hc : ConsK S ρ Y := fun v hvZ h => key_cons hy hvZ h
  refine pr_cndC_noQ hv hy (Q5C e S ρ Y t) _ kx_row (fun v _ => dep_Q5C Y t v)
    (Uf S ρ Y) (fun v hv' => mem_compl.2 (mem_Uf.1 hv').1)
    (fun v hv' x h => (GkC_free_iff (mem_Uf.1 hv').2.1 (mem_Uf.1 hv').2.2).2 h.1)
    (by have := c5C_nonneg (e := e) (S := S) (ρ := ρ) Y t.1 t.2.2.1 t.2.2.2; positivity)
    fun v hv' => ?_
  refine (pr_HMC_S_ge hv hk hc hKp hS0 hN0 hW0 (mem_Uf.1 hv').1 t.2.1).trans
    (pr_mono half_pos' half_le_one' fun x hx => ?_)
  obtain ⟨hb, hK, hM, hN⟩ := HMC_imp hKne hMp hx.1.1
  refine ⟨⟨hb, notW_of_KS hx.2⟩, hK, hx.1.2.1, hM, hN, fun j => ?_⟩
  have := congrFun hx.1.2.2 j
  simpa [ib] using this

lemma dep_Q6C (Y : KeyC ι n) (w : Fin n) (t : LabC ι) (v : Fin n) :
    Modal.Random.DependsOn (Q6C e S ρ Y w t v) ↑(Kp S ρ v ∪ kxU S (kx6 S ρ w) v) := by
  intro x z h
  by_cases hvw : v = w
  · simp [Q6C, hvw]
  have h' : ∀ a ∈ (↑(Kp S ρ v ∪ (KS S v ∪ {v} ×ˢ (Zs S ρ)ᶜ)) : Set (Fin n × Fin n)),
      x a = z a := fun a ha => h a (by
    simp only [kxU, kx6, if_neg hvw, coe_union, Set.mem_union] at ha ⊢; tauto)
  have hw : x (w, v) = z (w, v) := h _ (by simp [kxU, kx6, hvw])
  obtain ⟨e1, e2, e3, e4, e5, -⟩ := agreeC (e := e) h' Y
  unfold Q6C
  rw [e1, e2, e3, e4, e5, hw]

/-- **Failure 5**: no free point of an admissible label that a given point sees. -/
lemma bndC6 (hv : Valid S ρ k) (hk : 1 ≤ k) {Y : KeyC ι n} {x₀ : St n}
    (hy : keyC e S ρ x₀ = Y) (hS0 : ∀ I ∈ parts e.d, (S0 S Y.1 I).Nonempty)
    (hN0 : ∀ π ∈ Pi e.d, (N0 S ρ Y.1 π).Nonempty) (hW0 : ∀ o, (Wc0 S ρ Y o).Nonempty)
    {θ : ℝ} {t : LabC ι} (ht : t ∈ TriC e θ) {w : Fin n} (hw : w ∉ univ.image ρ) :
    pr (1 / 2) (fun x => CndC e S ρ Y x ∧ ¬ ∃ v ∉ Zs S ρ, Q6C e S ρ Y w t v x) ≤
      pr (1 / 2) (CndC e S ρ Y) *
        (1 - c5C e S ρ Y t.1 t.2.2.1 t.2.2.2 / 4) ^ ((Uf S ρ Y).card - 1) := by
  obtain ⟨hKne, hKp, hMp, -⟩ := mem_TriC.1 ht
  have hc : ConsK S ρ Y := fun v hvZ h => key_cons hy hvZ h
  have h0 := c5C_nonneg (e := e) (S := S) (ρ := ρ) Y t.1 t.2.2.1 t.2.2.2
  have h1 := c5C_le_one (e := e) (S := S) (ρ := ρ) Y t.1 t.2.2.1 t.2.2.2
  have h := pr_cndC_noQ (c := c5C e S ρ Y t.1 t.2.2.1 t.2.2.2 / 4) hv hy (Q6C e S ρ Y w t) _
    (kx6_ok hw) (fun v _ => dep_Q6C Y w t v) ((Uf S ρ Y).erase w)
    (fun v hv' => mem_compl.2 (mem_Uf.1 (mem_of_mem_erase hv')).1)
    (fun v hv' x h => (GkC_free_iff (mem_Uf.1 (mem_of_mem_erase hv')).2.1
      (mem_Uf.1 (mem_of_mem_erase hv')).2.2).2 h.2.1)
    (by positivity) fun v hv' => by
      have hvw := ne_of_mem_erase hv'
      have hvZ := (mem_Uf.1 (mem_of_mem_erase hv')).1
      have hdep := dep_HMC_roles (e := e) (S := S) (ρ := ρ) Y t.1 t.2.2.1 t.2.2.2 v t.2.1
      have hnot : (w, v) ∉ (↑(Rv S ρ v) ∪ Set.range (roleArr ρ v) : Set (Fin n × Fin n)) := by
        rintro (h1 | ⟨c, hc⟩)
        · exact hvw (mem_singleton.1 (mem_product.1 (mem_coe.1 h1)).1).symm
        · cases c with
          | inl j => exact hvw (Prod.mk.inj hc).1
          | inr j => exact hw (mem_image.2 ⟨j, mem_univ _, (Prod.mk.inj hc).1⟩)
      by_cases hwS : w ∈ S
      · have hA := pr_HMC_roles_ge (e := e) (M := t.2.2.1) (N := t.2.2.2) hv hc hKp hS0 hN0 hW0
          hvZ t.2.1 (fun _ => true)
        have hcn := pr_coin hdep hnot
        refine le_trans ?_ ((le_of_eq hcn.symm).trans (pr_mono half_pos' half_le_one'
          fun x hx => ?_))
        · linarith
        · obtain ⟨hb, hK, hM, hN⟩ := HMC_imp hKne hMp hx.1.1
          exact ⟨hvw, ⟨hb, notW_of ⟨w, hwS, hx.2⟩⟩, hK, hx.1.2.1, hM, hN, hx.2⟩
      · have hA := pr_HMC_S_ge (e := e) (M := t.2.2.1) (N := t.2.2.2) hv hk hc hKp hS0 hN0 hW0
          hvZ t.2.1
        have hdep2 : Modal.Random.DependsOn (fun x : St n => (HMC e S ρ Y t.1 t.2.2.1 t.2.2.2 v x ∧
            (ob ρ v x = t.2.1 ∧ ib ρ v x = fun _ => true)) ∧ ∃ c ∈ KS S v, x c = true)
            ((↑(Rv S ρ v) ∪ Set.range (roleArr ρ v)) ∪ ↑(KS S v)) :=
          hdep.and (fun x z h => exists_congr fun c => and_congr_right fun hc => by
            rw [h c (mem_coe.2 hc)])
        have hnot2 : (w, v) ∉ ((↑(Rv S ρ v) ∪ Set.range (roleArr ρ v)) ∪ ↑(KS S v) :
            Set (Fin n × Fin n)) := by
          rintro (h1 | h1)
          · exact hnot h1
          · exact hwS (mem_product.1 (mem_coe.1 h1)).1
        have hcn := pr_coin hdep2 hnot2
        refine le_trans ?_ ((le_of_eq hcn.symm).trans (pr_mono half_pos' half_le_one'
          fun x hx => ?_))
        · linarith
        · obtain ⟨hb, hK, hM, hN⟩ := HMC_imp hKne hMp hx.1.1.1
          exact ⟨hvw, ⟨hb, notW_of_KS hx.1.2⟩, hK, hx.1.1.2.1, hM, hN, hx.2⟩
  refine h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ?_ ?_ ?_) (pr_nonneg' _))
  · linarith
  · linarith
  · have := card_erase_le (s := Uf S ρ Y) (a := w)
    have := pred_card_le_card_erase (s := Uf S ρ Y) (a := w)
    omega

lemma dep_B7C (Y : KeyC ι n) (t : Finset (ι → Bool) × Finset (ι → Bool) × Finset (ι → Bool))
    (v : Fin n) :
    Modal.Random.DependsOn (B7C e S ρ Y t v)
      ↑(Kp S ρ v ∪ (KS S v ∪ {v} ×ˢ (Zs S ρ)ᶜ)) := by
  intro x z h
  obtain ⟨e1, e2, -, e4, e5, -⟩ := agreeC (e := e) h Y
  unfold B7C; rw [e1, e2, e4, e5]

/-- **Failure 6**: a given point is free with a label `(K, M, N)`. -/
lemma bndC7 (hv : Valid S ρ k) (hk : 1 ≤ k) {Y : KeyC ι n} {x₀ : St n}
    (hy : keyC e S ρ x₀ = Y) {v : Fin n} (hvZ : v ∉ Zs S ρ)
    (t : Finset (ι → Bool) × Finset (ι → Bool) × Finset (ι → Bool)) :
    pr (1 / 2) (fun x => CndC e S ρ Y x ∧ B7C e S ρ Y t v x) ≤
      pr (1 / 2) (CndC e S ρ Y) * (4 * (1 / 2) ^ (ZZ S ρ Y t.1 t.2.1 t.2.2).card) := by
  refine pr_cndC_pt hv hy hvZ (B7C e S ρ Y t v) ({v} ×ˢ (Zs S ρ)ᶜ) (fun a ha => ?_)
    (dep_B7C Y t v) ?_
  · obtain ⟨h1, h2⟩ := mem_product.1 ha
    exact Or.inr ⟨mem_singleton.1 h1, mem_compl.1 h2⟩
  have h0 : (0 : ℝ) ≤ 4 * (1 / 2) ^ (ZZ S ρ Y t.1 t.2.1 t.2.2).card := by positivity
  by_cases hU : Y.1.1 v = none ∧ Y.2 v = none
  · have hG : ∀ x, GkC e S ρ Y v x ↔ freeP e S ρ v x := fun x => GkC_free_iff hU.1 hU.2
    rw [pr_congr (A := GkC e S ρ Y v) (B := freeP e S ρ v) hG]
    have hge : 1 / 4 ≤ pr (1 / 2) (freeP e S ρ v) := pr_free_ge hv hk hvZ
    have h := pr_mono (p := (1 / 2 : ℝ)) half_pos' half_le_one'
      (A := fun x => GkC e S ρ Y v x ∧ B7C e S ρ Y t v x)
      (B := fun x => ∀ c ∈ {v} ×ˢ ZZ S ρ Y t.1 t.2.1 t.2.2, x c = false) (fun x hx c hc => by
        obtain ⟨-, -, hK, hM', hN'⟩ := hx
        obtain ⟨h1, h2⟩ := mem_product.1 hc
        rw [mem_singleton] at h1
        rcases c with ⟨c1, c2⟩
        simp only at h1 h2; subst h1
        unfold ZZ at h2
        rcases mem_union.1 h2 with h2 | h2
        · rcases mem_union.1 h2 with h2 | h2
          · obtain ⟨ha, hI⟩ := mem_SA.1 h2
            by_contra hx
            exact hI (hK ▸ mem_K0.2 ⟨c2, ha, by simpa using hx, rfl⟩)
          · obtain ⟨-, π, hπ, e'⟩ := mem_NB.1 h2
            have : π ∈ M0 e.d S ρ Y.1 c1 x := hM' ▸ hπ
            exact (mem_M0.1 this).2 c2 (mem_N0.2 ⟨(mem_NB.1 h2).1, e'⟩)
        · obtain ⟨hcZ, o, ho, e'⟩ := mem_WB.1 h2
          have : o ∈ N0W S ρ Y c1 x := hN' ▸ ho
          exact mem_N0W.1 this c2 (mem_Wc0.2 ⟨hcZ, e'⟩))
    rw [pr_allFalse, card_product, card_singleton, one_mul] at h
    have h2 : (0 : ℝ) ≤ (1 / 2) ^ (ZZ S ρ Y t.1 t.2.1 t.2.2).card := by positivity
    norm_num at h ⊢
    nlinarith
  · rw [pr_congr (A := fun x => GkC e S ρ Y v x ∧ B7C e S ρ Y t v x) (B := fun _ => False)
      (fun x => ⟨fun h => ?_, False.elim⟩), pr_false]
    · exact mul_nonneg h0 (pr_nonneg' _)
    · by_cases h1 : Y.1.1 v = none
      · have h2 : Y.2 v ≠ none := fun h2 => hU ⟨h1, h2⟩
        obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.1 h2
        exact h.2.1.2 ((GkC_W_iff h1 ho).1 h.1).2.1
      · exact GkC_nb h1 h.1 h.2.1.1

/-! ## The bound given the key -/

variable (e S ρ) in
/-- The sum of the six bounds. -/
noncomputable def betaC (θ : ℝ) (Y : KeyC ι n) : ℝ :=
  (∑ _u ∈ Nb S ρ Y.1 ∪ Wb S ρ Y, ∑ o ∈ (univ : Finset (ι → Bool)),
    (1 / 2 : ℝ) ^ (Wc0 S ρ Y o).card) +
  (∑ _u ∈ Wb S ρ Y, ∑ π ∈ Pi e.d, (1 / 2 : ℝ) ^ (N0 S ρ Y.1 π).card) +
  (∑ _u ∈ Wb S ρ Y, ∑ I ∈ parts e.d, 2 * (1 / 2 : ℝ) ^ (S0 S Y.1 I).card) +
  (∑ t ∈ TriC e θ, (1 - c5C e S ρ Y t.1 t.2.2.1 t.2.2.2 / 2) ^ (Uf S ρ Y).card) +
  (∑ _w ∈ univ.filter (fun w : Fin n => w ∉ univ.image ρ), ∑ t ∈ TriC e θ,
    (1 - c5C e S ρ Y t.1 t.2.2.1 t.2.2.2 / 4) ^ ((Uf S ρ Y).card - 1)) +
  (∑ _v ∈ (Zs S ρ)ᶜ, ∑ t ∈ BadC e θ, 4 * (1 / 2 : ℝ) ^ (ZZ S ρ Y t.1 t.2.1 t.2.2).card)

/-- **The bound given the key.** -/
theorem bnd_keyC (hv : Valid S ρ k) (hk : 1 ≤ k) {Y : KeyC ι n} {x₀ : St n}
    (hy : keyC e S ρ x₀ = Y) (hS0 : ∀ I ∈ parts e.d, (S0 S Y.1 I).Nonempty)
    (hN0 : ∀ π ∈ Pi e.d, (N0 S ρ Y.1 π).Nonempty) (hW0 : ∀ o, (Wc0 S ρ Y o).Nonempty)
    (θ : ℝ) :
    pr (1 / 2) (fun x => CndC e S ρ Y x ∧ ¬ HevC e S ρ θ x) ≤
      pr (1 / 2) (CndC e S ρ Y) * betaC e S ρ θ Y := by
  classical
  set C := CndC e S ρ Y
  have hsub := pr_mono (p := (1 / 2 : ℝ)) half_pos' half_le_one'
    (A := fun x => C x ∧ ¬ HevC e S ρ θ x)
    (B := fun x => (C x ∧ ∃ u ∈ Nb S ρ Y.1 ∪ Wb S ρ Y, ∃ o ∈ (univ : Finset (ι → Bool)),
        ∀ c ∈ Wc0 S ρ Y o, x (u, c) = false) ∨
      (C x ∧ ∃ u ∈ Wb S ρ Y, ∃ π ∈ Pi e.d, ∀ c ∈ N0 S ρ Y.1 π, x (u, c) = false) ∨
      (C x ∧ ∃ u ∈ Wb S ρ Y, ∃ I ∈ parts e.d, ∀ a ∈ S0 S Y.1 I, x (u, a) = false) ∨
      (C x ∧ ∃ t ∈ TriC e θ, ¬ ∃ v ∉ Zs S ρ, Q5C e S ρ Y t v x) ∨
      (C x ∧ ∃ w ∈ univ.filter (fun w => w ∉ univ.image ρ), ∃ t ∈ TriC e θ,
        ¬ ∃ v ∉ Zs S ρ, Q6C e S ρ Y w t v x) ∨
      (C x ∧ ∃ v ∈ (Zs S ρ)ᶜ, ∃ t ∈ BadC e θ, B7C e S ρ Y t v x))
    (fun x h => by
      rcases fail_of_not_HevC h.1 h.2 with h' | h' | h' | h' | h' | h'
      · exact Or.inl ⟨h.1, h'⟩
      · exact Or.inr (Or.inl ⟨h.1, h'⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h.1, h'⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, h'⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, h'⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h.1, h'⟩)))))
  have o := fun A B => pr_or_le (p := (1 / 2 : ℝ)) (ι := Fin n × Fin n) half_pos' half_le_one' A B
  have b1 := bndC1 (e := e) hy
  have b2 := bndC2 (e := e) hy
  have b3 := bndC3 (e := e) hv hk hy
  have b4 := pr_cndC_exists_le (e := e) (S := S) (ρ := ρ) (Y := Y) (TriC e θ)
    (fun t x => ¬ ∃ v ∉ Zs S ρ, Q5C e S ρ Y t v x)
    (fun t => (1 - c5C e S ρ Y t.1 t.2.2.1 t.2.2.2 / 2) ^ (Uf S ρ Y).card)
    (fun t ht => bndC5 hv hk hy hS0 hN0 hW0 ht)
  have b5 := pr_cndC_exists_le (e := e) (S := S) (ρ := ρ) (Y := Y)
    (univ.filter (fun w => w ∉ univ.image ρ))
    (fun w x => ∃ t ∈ TriC e θ, ¬ ∃ v ∉ Zs S ρ, Q6C e S ρ Y w t v x)
    (fun _ => ∑ t ∈ TriC e θ,
      (1 - c5C e S ρ Y t.1 t.2.2.1 t.2.2.2 / 4) ^ ((Uf S ρ Y).card - 1))
    (fun w hw => pr_cndC_exists_le _ _ _ fun t ht =>
      bndC6 hv hk hy hS0 hN0 hW0 ht (mem_filter.1 hw).2)
  have b6 := pr_cndC_exists_le (e := e) (S := S) (ρ := ρ) (Y := Y) ((Zs S ρ)ᶜ)
    (fun v x => ∃ t ∈ BadC e θ, B7C e S ρ Y t v x)
    (fun _ => ∑ t ∈ BadC e θ, 4 * (1 / 2 : ℝ) ^ (ZZ S ρ Y t.1 t.2.1 t.2.2).card)
    (fun v hv' => pr_cndC_exists_le _ _ _ fun t _ => bndC7 hv hk hy (mem_compl.1 hv') t)
  refine hsub.trans ?_
  refine (o _ _).trans ?_
  refine (add_le_add le_rfl (o _ _)).trans ?_
  refine (add_le_add le_rfl (add_le_add le_rfl (o _ _))).trans ?_
  refine (add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl (o _ _)))).trans ?_
  refine (add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl
    (add_le_add le_rfl (o _ _))))).trans ?_
  unfold betaC
  rw [mul_add, mul_add, mul_add, mul_add, mul_add]
  linarith

/-! ## The bound when the classes have the expected sizes -/

/-- `c₀' = 4^{-s} 2^{-3·2^s}`. -/
noncomputable def c0C (ι : Type*) [Fintype ι] : ℝ :=
  (1 / 4 : ℝ) ^ Fintype.card ι * (1 / 2) ^ (3 * 2 ^ Fintype.card ι)

lemma c0C_pos : 0 < c0C ι := by unfold c0C; positivity

lemma card_TT_le (K M N : Finset (ι → Bool)) : (TT e K M N).card ≤ 3 * 2 ^ Fintype.card ι := by
  unfold TT
  rw [card_disjSum, card_disjSum]
  have := card_fs_le K; have := card_fs_le (Pi e.d \ M)
  have := card_fs_le ((univ : Finset (ι → Bool)) \ N)
  omega

lemma c5C_ge {Y : KeyC ι n} {K M N : Finset (ι → Bool)} {L₁ : ℝ}
    (h : ((ZZ S ρ Y K M N).card : ℝ) ≤ L₁) : c0C ι * E2 L₁ ≤ c5C e S ρ Y K M N := by
  unfold c5C c0C
  have h1 : (1 / 2 : ℝ) ^ (3 * 2 ^ Fintype.card ι) ≤ (1 / 2) ^ (TT e K M N).card :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (card_TT_le K M N)
  have h2 : E2 L₁ ≤ (1 / 2 : ℝ) ^ (ZZ S ρ Y K M N).card := half_pow_ge h
  have h3 := E2_pos L₁
  calc (1 / 4 : ℝ) ^ Fintype.card ι * (1 / 2) ^ (3 * 2 ^ Fintype.card ι) * E2 L₁
      = (1 / 4 : ℝ) ^ Fintype.card ι * ((1 / 2) ^ (3 * 2 ^ Fintype.card ι) * E2 L₁) := by ring
    _ ≤ _ := by gcongr

variable (e) in
/-- The bound. -/
noncomputable def BexprC (θ : ℝ) (n k : ℕ) (c₁ B L₁ L₂ : ℝ) : ℝ :=
  (B * (2 : ℝ) ^ Fintype.card ι + B * (Pi e.d).card + 2 * B * (parts e.d).card) * E2 (c₁ * k) +
  (TriC e θ).card * Real.exp (-(c0C ι * E2 L₁ / 2 * ((n - (k + Fintype.card ι) : ℕ) - B))) +
  n * (TriC e θ).card *
    Real.exp (-(c0C ι * E2 L₁ / 4 * ((n - (k + Fintype.card ι) : ℕ) - B - 1))) +
  (n - (k + Fintype.card ι) : ℕ) * (BadC e θ).card * (4 * E2 L₂)

lemma card_Uf_ge (Y : KeyC ι n) :
    (Zs S ρ)ᶜ.card ≤ (Uf S ρ Y).card + (Nb S ρ Y.1 ∪ Wb S ρ Y).card := by
  classical
  rw [← card_union_add_card_inter]
  refine le_trans (card_le_card fun v hv => ?_) (Nat.le_add_right _ _)
  have hvZ := mem_compl.1 hv
  by_cases h1 : Y.1.1 v = none
  · by_cases h2 : Y.2 v = none
    · exact mem_union_left _ (mem_Uf.2 ⟨hvZ, h1, h2⟩)
    · exact mem_union_right _ (mem_union_right _ (mem_Wb.2 ⟨hvZ, h2⟩))
  · exact mem_union_right _ (mem_union_left _ (mem_Nb.2 ⟨hvZ, h1⟩))

/-- **`betaC Y ≤ BexprC`.** -/
theorem betaC_le (hv : Valid S ρ k) {θ : ℝ} {Y : KeyC ι n} {c₁ B L₁ L₂ : ℝ}
    (h1 : ∀ I ∈ parts e.d, c₁ * k ≤ (S0 S Y.1 I).card)
    (h2 : ∀ π ∈ Pi e.d, c₁ * k ≤ (N0 S ρ Y.1 π).card)
    (h2W : ∀ o, c₁ * k ≤ (Wc0 S ρ Y o).card)
    (h3 : ((Nb S ρ Y.1 ∪ Wb S ρ Y).card : ℝ) ≤ B)
    (h4 : ∀ t ∈ TriC e θ, ((ZZ S ρ Y t.1 t.2.2.1 t.2.2.2).card : ℝ) ≤ L₁)
    (h5 : ∀ t ∈ BadC e θ, L₂ ≤ ((ZZ S ρ Y t.1 t.2.1 t.2.2).card : ℝ)) :
    betaC e S ρ θ Y ≤ BexprC e θ n k c₁ B L₁ L₂ := by
  classical
  have hE := E2_pos (c₁ * k)
  have hB0 : (0 : ℝ) ≤ B := le_trans (Nat.cast_nonneg _) h3
  have hWb : ((Wb S ρ Y).card : ℝ) ≤ B :=
    le_trans (by exact_mod_cast card_le_card subset_union_right) h3
  have hO : ((Zs S ρ)ᶜ.card : ℝ) = ((n - (k + Fintype.card ι) : ℕ) : ℝ) := by
    rw [card_O hv]
  have hUb : ((n - (k + Fintype.card ι) : ℕ) : ℝ) - B ≤ (Uf S ρ Y).card := by
    have := card_Uf_ge (S := S) (ρ := ρ) Y
    have e' : ((Zs S ρ)ᶜ.card : ℝ) ≤ ((Uf S ρ Y).card : ℝ) + (Nb S ρ Y.1 ∪ Wb S ρ Y).card := by
      exact_mod_cast this
    linarith
  have b1 : ∑ _u ∈ Nb S ρ Y.1 ∪ Wb S ρ Y, ∑ o ∈ (univ : Finset (ι → Bool)),
      (1 / 2 : ℝ) ^ (Wc0 S ρ Y o).card ≤ B * (2 : ℝ) ^ Fintype.card ι * E2 (c₁ * k) := by
    calc _ ≤ ∑ _u ∈ Nb S ρ Y.1 ∪ Wb S ρ Y, ∑ _o ∈ (univ : Finset (ι → Bool)), E2 (c₁ * k) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun o _ => half_pow_le (h2W o)
      _ = (Nb S ρ Y.1 ∪ Wb S ρ Y).card * (2 : ℝ) ^ Fintype.card ι * E2 (c₁ * k) := by
          rw [sum_const, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool]
          simp; ring
      _ ≤ _ := by gcongr
  have b2 : ∑ _u ∈ Wb S ρ Y, ∑ π ∈ Pi e.d, (1 / 2 : ℝ) ^ (N0 S ρ Y.1 π).card ≤
      B * (Pi e.d).card * E2 (c₁ * k) := by
    calc _ ≤ ∑ _u ∈ Wb S ρ Y, ∑ _π ∈ Pi e.d, E2 (c₁ * k) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun π hπ => half_pow_le (h2 π hπ)
      _ = (Wb S ρ Y).card * (Pi e.d).card * E2 (c₁ * k) := by
          rw [sum_const, sum_const]; simp; ring
      _ ≤ _ := by gcongr
  have b3 : ∑ _u ∈ Wb S ρ Y, ∑ I ∈ parts e.d, 2 * (1 / 2 : ℝ) ^ (S0 S Y.1 I).card ≤
      2 * B * (parts e.d).card * E2 (c₁ * k) := by
    calc _ ≤ ∑ _u ∈ Wb S ρ Y, ∑ _I ∈ parts e.d, 2 * E2 (c₁ * k) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun I hI => by
            have := half_pow_le (h1 I hI); linarith
      _ = 2 * (Wb S ρ Y).card * (parts e.d).card * E2 (c₁ * k) := by
          rw [sum_const, sum_const]; simp; ring
      _ ≤ _ := by gcongr
  have hc0 := c0C_pos (ι := ι)
  have b4 : ∑ t ∈ TriC e θ, (1 - c5C e S ρ Y t.1 t.2.2.1 t.2.2.2 / 2) ^ (Uf S ρ Y).card ≤
      (TriC e θ).card *
        Real.exp (-(c0C ι * E2 L₁ / 2 * ((n - (k + Fintype.card ι) : ℕ) - B))) := by
    calc _ ≤ ∑ _t ∈ TriC e θ,
          Real.exp (-(c0C ι * E2 L₁ / 2 * ((n - (k + Fintype.card ι) : ℕ) - B))) :=
          Finset.sum_le_sum fun t ht => one_sub_pow_le (by have := E2_pos L₁; positivity)
            (by linarith [c5C_ge (e := e) (h4 t ht)])
            (by have := c5C_le_one (e := e) (S := S) (ρ := ρ) Y t.1 t.2.2.1 t.2.2.2
                have := c5C_nonneg (e := e) (S := S) (ρ := ρ) Y t.1 t.2.2.1 t.2.2.2
                linarith) hUb
      _ = _ := by rw [sum_const]; simp
  have b5 : ∑ _w ∈ univ.filter (fun w : Fin n => w ∉ univ.image ρ), ∑ t ∈ TriC e θ,
      (1 - c5C e S ρ Y t.1 t.2.2.1 t.2.2.2 / 4) ^ ((Uf S ρ Y).card - 1) ≤ n * (TriC e θ).card *
      Real.exp (-(c0C ι * E2 L₁ / 4 * ((n - (k + Fintype.card ι) : ℕ) - B - 1))) := by
    have hU1 : ((n - (k + Fintype.card ι) : ℕ) : ℝ) - B - 1 ≤
        (((Uf S ρ Y).card - 1 : ℕ) : ℝ) := by
      have : ((Uf S ρ Y).card : ℝ) - 1 ≤ (((Uf S ρ Y).card - 1 : ℕ) : ℝ) := by
        rcases Nat.eq_zero_or_pos (Uf S ρ Y).card with h | h
        · rw [h]; simp
        · rw [Nat.cast_sub h]; simp
      linarith
    calc _ ≤ ∑ _w ∈ univ.filter (fun w : Fin n => w ∉ univ.image ρ), ∑ _t ∈ TriC e θ,
          Real.exp (-(c0C ι * E2 L₁ / 4 * ((n - (k + Fintype.card ι) : ℕ) - B - 1))) :=
          Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun t ht => one_sub_pow_le
            (by have := E2_pos L₁; positivity) (by linarith [c5C_ge (e := e) (h4 t ht)])
            (by have := c5C_le_one (e := e) (S := S) (ρ := ρ) Y t.1 t.2.2.1 t.2.2.2
                have := c5C_nonneg (e := e) (S := S) (ρ := ρ) Y t.1 t.2.2.1 t.2.2.2
                linarith) hU1
      _ = (univ.filter (fun w : Fin n => w ∉ univ.image ρ)).card * (TriC e θ).card *
          Real.exp (-(c0C ι * E2 L₁ / 4 * ((n - (k + Fintype.card ι) : ℕ) - B - 1))) := by
          rw [sum_const, sum_const]; simp; ring
      _ ≤ _ := by
          gcongr
          have := card_le_univ (univ.filter (fun w : Fin n => w ∉ univ.image ρ))
          rw [Fintype.card_fin] at this
          exact_mod_cast this
  have b6 : ∑ _v ∈ (Zs S ρ)ᶜ, ∑ t ∈ BadC e θ,
      4 * (1 / 2 : ℝ) ^ (ZZ S ρ Y t.1 t.2.1 t.2.2).card ≤
      (n - (k + Fintype.card ι) : ℕ) * (BadC e θ).card * (4 * E2 L₂) := by
    calc _ ≤ ∑ _v ∈ (Zs S ρ)ᶜ, ∑ _t ∈ BadC e θ, 4 * E2 L₂ :=
          Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun t ht => by
            have := half_pow_le (m := (ZZ S ρ Y t.1 t.2.1 t.2.2).card) (z := L₂) (h5 t ht)
            linarith
      _ = _ := by rw [sum_const, sum_const, card_O hv]; simp; ring
  unfold betaC BexprC
  linarith

end Modal.S227C
