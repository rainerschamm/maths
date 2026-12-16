import Maths.Random.S223Bad

/-!
# S223: the pair bound (the book's Lemma 1, "The ratio")

For two configurations `Z = (S, ρ)`, `Z' = (S', ρ')` with `i = |Z ∩ S'|` (`Z` as a set of
`k + s` points):

* `pr_pair_prod`: `P(D_Z ∧ D_{Z'}) ≤ 2^{-|Pre ∪ Pre'|} ∏_{v ∉ Z ∪ Z'} P(ok_Z v ∧ ok_{Z'} v)`
  (the conditions at the points of `Z ∪ Z'` dropped, as in the book);
* `pr_okok_le`: `P(ok_Z v ∧ ok_{Z'} v) ≤ 1 - 2q₀ + q₀ 2^{-(k-i)}` (`q₀ = 2^{-k} λ`; forbidden
  for both needs no arrow from `v` to the `k - i` points of `S' \ Z`);
* `card_inter_PreSet_le`: the arrows prescribed by both number at most
  `i² + ∑_{j : ρ' j ∈ Z} (cnt j · i + s)` (the book: `i² + i c_Q + a₀`; here the `a₀` arrows
  among the roles are charged `s` per role of `Z'` that lies in `Z`, so that the bound
  factorises over the roles);
* `pr_pair_le`: `P(D_Z ∧ D_{Z'}) pok^{2(k+s)} ≤ P(D)² 2^{b̂} (1 + q₀ 2^{-(k-i)}/pok²)^n`.
-/

set_option linter.unusedSectionVars false

namespace Modal.S223

open Modal.Random Modal.S236 Modal.S209 Modal.S207 Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : Dat ι} {n : ℕ}
variable {S S' : Finset (Fin n)} {ρ ρ' : ι → Fin n} {k : ℕ}

/-- `q₀ = 2^{-k} λ`. -/
noncomputable def q0 (d : Dat ι) (k : ℕ) : ℝ := (1 / 2) ^ k * d.lam

lemma pok_eq : pok d k = 1 - q0 d k := rfl

lemma q0_nonneg : 0 ≤ q0 d k := by
  unfold q0; have := lam_nonneg (d := d); positivity

lemma q0_le (hk : 1 ≤ k) : q0 d k ≤ 1 / 2 := by
  have := pok_ge (d := d) hk; rw [pok_eq] at this; linarith

/-! ## The product -/

lemma disj_pairblock {v w : Fin n} (hv : v ∉ Zs S ρ ∪ Zs S' ρ') (hw : w ∉ Zs S ρ ∪ Zs S' ρ')
    (h : v ≠ w) : Disjoint (Kp S ρ v ∪ Kp S' ρ' v) (Kp S ρ w ∪ Kp S' ρ' w) := by
  rw [mem_union, not_or] at hv hw
  rw [disjoint_left]; intro a h1 h2
  have c1 : (a.1 = v ∧ (a.2 ∈ Zs S ρ ∨ a.2 ∈ Zs S' ρ')) ∨
      (a.2 = v ∧ (a.1 ∈ Zs S ρ ∨ a.1 ∈ Zs S' ρ')) := by
    rcases mem_union.1 h1 with h | h <;> rcases Kp_cases h with ⟨e, f⟩ | ⟨e, f⟩
    · exact Or.inl ⟨e, Or.inl f⟩
    · exact Or.inr ⟨e, Or.inl (image_sub_Zs f)⟩
    · exact Or.inl ⟨e, Or.inr f⟩
    · exact Or.inr ⟨e, Or.inr (image_sub_Zs f)⟩
  have c2 : (a.1 = w ∧ (a.2 ∈ Zs S ρ ∨ a.2 ∈ Zs S' ρ')) ∨
      (a.2 = w ∧ (a.1 ∈ Zs S ρ ∨ a.1 ∈ Zs S' ρ')) := by
    rcases mem_union.1 h2 with h | h <;> rcases Kp_cases h with ⟨e, f⟩ | ⟨e, f⟩
    · exact Or.inl ⟨e, Or.inl f⟩
    · exact Or.inr ⟨e, Or.inl (image_sub_Zs f)⟩
    · exact Or.inl ⟨e, Or.inr f⟩
    · exact Or.inr ⟨e, Or.inr (image_sub_Zs f)⟩
  rcases c1 with ⟨e1, f1⟩ | ⟨e1, f1⟩ <;> rcases c2 with ⟨e2, f2⟩ | ⟨e2, f2⟩
  · exact h (e1.symm.trans e2)
  · rw [← e2] at hw; rcases f1 with f | f
    · exact hw.1 f
    · exact hw.2 f
  · rw [← e1] at hv; rcases f2 with f | f
    · exact hv.1 f
    · exact hv.2 f
  · exact h (e1.symm.trans e2)

lemma disj_pairblock_pre {v : Fin n} (hv : v ∉ Zs S ρ ∪ Zs S' ρ') :
    Disjoint (Kp S ρ v ∪ Kp S' ρ' v) (PreSet d S ρ ∪ PreSet d S' ρ') := by
  rw [mem_union, not_or] at hv
  rw [disjoint_left]; intro a h1 h2
  have hP : (a.1 ∈ Zs S ρ ∨ a.1 ∈ Zs S' ρ') ∧ (a.2 ∈ Zs S ρ ∨ a.2 ∈ Zs S' ρ') := by
    rcases mem_union.1 h2 with h | h
    · have := PreSet_sub a h; exact ⟨Or.inl this.1, Or.inl this.2⟩
    · have := PreSet_sub a h; exact ⟨Or.inr this.1, Or.inr this.2⟩
  have hvv : ¬ (v ∈ Zs S ρ ∨ v ∈ Zs S' ρ') := by tauto
  rcases mem_union.1 h1 with h | h <;> rcases Kp_cases h with ⟨e, -⟩ | ⟨e, -⟩
  · exact hvv (e ▸ hP.1)
  · exact hvv (e ▸ hP.2)
  · exact hvv (e ▸ hP.1)
  · exact hvv (e ▸ hP.2)

/-- **The product for a pair.** -/
lemma pr_pair_prod :
    pr (1 / 2) (fun x => D d S ρ x ∧ D d S' ρ' x) ≤
      (1 / 2) ^ (PreSet d S ρ ∪ PreSet d S' ρ').card *
        ∏ v ∈ (Zs S ρ ∪ Zs S' ρ')ᶜ, pr (1 / 2) (fun x => ok d S ρ v x ∧ ok d S' ρ' v x) := by
  classical
  set g : Fin n × Fin n → Bool := fun c => if c ∈ PreSet d S ρ then pv d ρ c else pv d ρ' c
  have hsub := pr_mono (p := (1 / 2 : ℝ)) half_pos' half_le_one'
    (A := fun x => D d S ρ x ∧ D d S' ρ' x)
    (B := fun x => (∀ c ∈ PreSet d S ρ ∪ PreSet d S' ρ', x c = g c) ∧
      ∀ v ∈ (Zs S ρ ∪ Zs S' ρ')ᶜ, ok d S ρ v x ∧ ok d S' ρ' v x) (by
      rintro x ⟨⟨hP, hO⟩, ⟨hP', hO'⟩⟩
      refine ⟨fun c hc => ?_, fun v hv => ?_⟩
      · by_cases h : c ∈ PreSet d S ρ
        · simp only [g, if_pos h]; exact hP c h
        · simp only [g, if_neg h]; exact hP' c ((mem_union.1 hc).resolve_left h)
      · rw [mem_compl, mem_union, not_or] at hv
        exact ⟨hO v (mem_compl.2 hv.1), hO' v (mem_compl.2 hv.2)⟩)
  refine hsub.trans (le_of_eq ?_)
  have hall := pr_forall_finset (p := (1 / 2 : ℝ)) (Zs S ρ ∪ Zs S' ρ')ᶜ
    (fun v x => ok d S ρ v x ∧ ok d S' ρ' v x) (fun v => ↑(Kp S ρ v ∪ Kp S' ρ' v))
    (fun v _ => by
      intro x y h
      have h1 : ∀ a ∈ (↑(Kp S ρ v) : Set _), x a = y a := fun a ha =>
        h a (by simp only [coe_union]; exact Or.inl ha)
      have h2 : ∀ a ∈ (↑(Kp S' ρ' v) : Set _), x a = y a := fun a ha =>
        h a (by simp only [coe_union]; exact Or.inr ha)
      simp only
      rw [dep_ok v x y h1, dep_ok v x y h2])
    (fun v hv w hw h => by
      rw [Finset.disjoint_coe]; exact disj_pairblock (mem_compl.1 hv) (mem_compl.1 hw) h)
  rw [← hall]
  rw [pr_and (K := ↑(PreSet d S ρ ∪ PreSet d S' ρ'))
    (fun x y h => forall₂_congr fun c hc => by rw [h c hc])
    (Modal.Random.DependsOn.forall_finset _ _ (fun v => ↑(Kp S ρ v ∪ Kp S' ρ' v)) fun v _ => by
      intro x y h
      have h1 : ∀ a ∈ (↑(Kp S ρ v) : Set _), x a = y a := fun a ha =>
        h a (mem_coe.2 (mem_union_left _ (mem_coe.1 ha)))
      have h2 : ∀ a ∈ (↑(Kp S' ρ' v) : Set _), x a = y a := fun a ha =>
        h a (mem_coe.2 (mem_union_right _ (mem_coe.1 ha)))
      exact and_congr (dep_ok v x y h1) (dep_ok v x y h2))]
  · rw [pr_allEq, Finset.prod_congr rfl fun a _ => af_half _, prod_const]
  · refine Set.disjoint_iUnion₂_right.2 fun v hv => ?_
    rw [Finset.disjoint_coe]; exact (disj_pairblock_pre (mem_compl.1 hv)).symm

/-! ## One outside point -/

lemma pr_okok_le (hv : Valid S ρ k) (hv' : Valid S' ρ' k) {v : Fin n}
    (hvZ : v ∉ Zs S ρ ∪ Zs S' ρ') :
    pr (1 / 2) (fun x => ok d S ρ v x ∧ ok d S' ρ' v x) ≤
      1 - 2 * q0 d k + q0 d k * (1 / 2) ^ (S' \ Zs S ρ).card := by
  rw [mem_union, not_or] at hvZ
  have h1 := pr_and_add_or (p := (1 / 2 : ℝ)) (ok d S ρ v) (ok d S' ρ' v)
  have h2 := pr_add_not (p := (1 / 2 : ℝ)) (fun x => ok d S ρ v x ∨ ok d S' ρ' v x)
  have hA := pr_ok (d := d) hv hvZ.1
  have hB := pr_ok (d := d) hv' hvZ.2
  -- both forbidden
  have hboth : pr (1 / 2) (fun x => ¬ (ok d S ρ v x ∨ ok d S' ρ' v x)) ≤
      q0 d k * (1 / 2) ^ (S' \ Zs S ρ).card := by
    have hsub := pr_mono (p := (1 / 2 : ℝ)) half_pos' half_le_one'
      (A := fun x => ¬ (ok d S ρ v x ∨ ok d S' ρ' v x))
      (B := fun x => ¬ ok d S ρ v x ∧ ∀ a ∈ S' \ Zs S ρ, x (v, a) = false) (by
        intro x h
        rw [not_or] at h
        refine ⟨h.1, fun a ha => ?_⟩
        have := (not_ok_iff.1 h.2).1
        rw [not_bulk_iff] at this
        exact this a (mem_sdiff.1 ha).1)
    refine hsub.trans (le_of_eq ?_)
    have hdisj : Disjoint (↑(Kp S ρ v) : Set (Fin n × Fin n)) ↑({v} ×ˢ (S' \ Zs S ρ)) := by
      rw [Finset.disjoint_coe, disjoint_left]
      intro a h1 h2
      obtain ⟨h3, h4⟩ := mem_product.1 h2
      rw [mem_singleton] at h3
      rcases Kp_cases h1 with ⟨-, f⟩ | ⟨-, f⟩
      · exact (mem_sdiff.1 h4).2 f
      · exact hvZ.1 (h3 ▸ image_sub_Zs f)
    rw [pr_and (dep_ok v).not (fun x y h => forall₂_congr fun a ha => by
      rw [h _ (mem_coe.2 (mem_product.2 ⟨mem_singleton_self v, ha⟩))]) hdisj]
    have hn : pr (1 / 2) (fun x => ¬ ok d S ρ v x) = q0 d k := by
      have := pr_add_not (p := (1 / 2 : ℝ)) (ok d S ρ v)
      rw [hA, pok_eq] at this; linarith
    rw [hn, pr_congr (B := fun x : St n => ∀ i ∈ ({v} ×ˢ (S' \ Zs S ρ)), x i = false)
      (fun x => by simp), pr_allFalse, card_product, card_singleton, one_mul]
    norm_num
  rw [pok_eq] at hA hB
  linarith

/-! ## The overlap of the prescribed arrows -/

/-- The bound `b̂` for the overlap. -/
def bhat (d : Dat ι) (Z : Finset (Fin n)) (ρ' : ι → Fin n) (i : ℕ) : ℕ :=
  i ^ 2 + ∑ j ∈ univ.filter (fun j => ρ' j ∈ Z), (d.cnt j * i + Fintype.card ι)

lemma card_inter_PreSet_le (hv' : Valid S' ρ' k) :
    (PreSet d S ρ ∩ PreSet d S' ρ').card ≤ bhat d (Zs S ρ) ρ' (Zs S ρ ∩ S').card := by
  classical
  set Z := Zs S ρ
  set I := Z ∩ S'
  set Q := univ.filter (fun j => ρ' j ∈ Z)
  have hsub : PreSet d S ρ ∩ PreSet d S' ρ' ⊆
      I ×ˢ I ∪ (Q.filter fun j => d.cin j = true).biUnion (fun j => I ×ˢ {ρ' j}) ∪
        (Q.filter fun j => d.cout j = true).biUnion (fun j => {ρ' j} ×ˢ I) ∪
        (Q ×ˢ Q).image (fun p => (ρ' p.1, ρ' p.2)) := by
    intro a ha
    obtain ⟨h1, h2⟩ := mem_inter.1 ha
    have hZ := PreSet_sub a h1
    unfold PreSet at h2
    simp only [mem_union, mem_product, mem_biUnion, mem_filter, mem_univ, true_and,
      mem_singleton, mem_image] at h2 ⊢
    rcases h2 with ((⟨e1, e2⟩ | ⟨j, hj, e1, e2⟩) | ⟨j, hj, e1, e2⟩) | ⟨⟨j, j'⟩, he⟩
    · exact Or.inl (Or.inl (Or.inl ⟨mem_inter.2 ⟨hZ.1, e1⟩, mem_inter.2 ⟨hZ.2, e2⟩⟩))
    · refine Or.inl (Or.inl (Or.inr ⟨j, ⟨mem_filter.2 ⟨mem_univ _, ?_⟩, hj⟩,
        mem_inter.2 ⟨hZ.1, e1⟩, e2⟩))
      rw [← e2]; exact hZ.2
    · refine Or.inl (Or.inr ⟨j, ⟨mem_filter.2 ⟨mem_univ _, ?_⟩, hj⟩, e1,
        mem_inter.2 ⟨hZ.2, e2⟩⟩)
      rw [← e1]; exact hZ.1
    · rw [← he] at hZ
      exact Or.inr ⟨(j, j'), ⟨mem_filter.2 ⟨mem_univ _, hZ.1⟩, mem_filter.2 ⟨mem_univ _, hZ.2⟩⟩,
        he⟩
  refine (card_le_card hsub).trans ?_
  refine (card_union_le _ _).trans ?_
  refine (add_le_add ((card_union_le _ _).trans (add_le_add
    (card_union_le _ _) le_rfl)) le_rfl).trans ?_
  have e1 : (I ×ˢ I).card = I.card ^ 2 := by rw [card_product, sq]
  have e2 := card_biUnion_le (s := Q.filter fun j => d.cin j = true)
    (t := fun j => I ×ˢ {ρ' j})
  have e3 := card_biUnion_le (s := Q.filter fun j => d.cout j = true)
    (t := fun j => {ρ' j} ×ˢ I)
  have e4 : ((Q ×ˢ Q).image (fun p => (ρ' p.1, ρ' p.2))).card ≤ Q.card * Fintype.card ι := by
    refine card_image_le.trans ?_
    rw [card_product]
    exact Nat.mul_le_mul_left _ (card_le_univ Q)
  simp only [card_product, card_singleton, mul_one, one_mul] at e2 e3
  rw [sum_const, smul_eq_mul] at e2 e3
  have hsum : ∑ j ∈ Q, (d.cnt j * I.card + Fintype.card ι) =
      (Q.filter fun j => d.cin j = true).card * I.card +
        (Q.filter fun j => d.cout j = true).card * I.card + Q.card * Fintype.card ι := by
    rw [sum_add_distrib, sum_const, smul_eq_mul, ← sum_mul]
    unfold Dat.cnt
    rw [sum_add_distrib, sum_ite, sum_ite, sum_const_zero, sum_const_zero, add_zero, add_zero,
      sum_const, sum_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one, add_mul]
  unfold bhat
  rw [hsum, e1]
  omega

/-! ## The bound for a pair -/

lemma half_pow_union {A B : Finset (Fin n × Fin n)} {a b : ℕ} (hA : A.card = a)
    (hB : B.card = a) (hb : (A ∩ B).card ≤ b) :
    (1 / 2 : ℝ) ^ (A ∪ B).card ≤ (1 / 2) ^ a * (1 / 2) ^ a * 2 ^ b := by
  have h := card_union_add_card_inter A B
  have hle : (A ∩ B).card ≤ a := hA ▸ card_le_card inter_subset_left
  have e : (A ∪ B).card = 2 * a - (A ∩ B).card := by omega
  rw [e]
  have e2 : (1 / 2 : ℝ) ^ (2 * a - (A ∩ B).card) * (1 / 2) ^ (A ∩ B).card =
      (1 / 2) ^ a * (1 / 2) ^ a := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have h2 : (1 / 2 : ℝ) ^ (2 * a - (A ∩ B).card) =
      (1 / 2) ^ a * (1 / 2) ^ a * 2 ^ (A ∩ B).card := by
    rw [← e2, mul_assoc, ← mul_pow]; norm_num
  rw [h2]
  have : (2 : ℝ) ^ (A ∩ B).card ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) hb
  have : (0 : ℝ) ≤ (1 / 2) ^ a * (1 / 2) ^ a := by positivity
  nlinarith

/-- **The pair bound.** -/
theorem pr_pair_le (hv : Valid S ρ k) (hv' : Valid S' ρ' k) (hk : 1 ≤ k)
    (hn : 2 * (k + Fintype.card ι) ≤ n) :
    pr (1 / 2) (fun x => D d S ρ x ∧ D d S' ρ' x) * pok d k ^ (2 * (k + Fintype.card ι)) ≤
      PD d n k ^ 2 * 2 ^ bhat d (Zs S ρ) ρ' (Zs S ρ ∩ S').card *
        (1 + q0 d k * (1 / 2) ^ (k - (Zs S ρ ∩ S').card) / pok d k ^ 2) ^ n := by
  set s := Fintype.card ι
  set i := (Zs S ρ ∩ S').card
  set q := q0 d k
  set p := pok d k with hpdef
  set t : ℝ := (1 / 2) ^ (k - i)
  have hp0 : 0 < p := pok_pos hk
  have hq0 : 0 ≤ q := q0_nonneg
  have hq1 : q ≤ 1 / 2 := q0_le hk
  have hpq : p = 1 - q := pok_eq
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hsd : (S' \ Zs S ρ).card = k - i := by
    have := card_sdiff_add_card_inter S' (Zs S ρ)
    rw [inter_comm] at this
    have hk' : S'.card = k := hv'.1
    omega
  set y : ℝ := 1 - 2 * q + q * t
  have hy0 : 0 ≤ y := by
    have : 0 ≤ q * t := mul_nonneg hq0 ht0
    linarith
  have hy1 : y ≤ 1 := by
    have : q * t ≤ q := by nlinarith
    linarith
  -- the product over the outside points
  have hprod : ∏ v ∈ (Zs S ρ ∪ Zs S' ρ')ᶜ,
      pr (1 / 2) (fun x => ok d S ρ v x ∧ ok d S' ρ' v x) ≤ y ^ (n - 2 * (k + s)) := by
    refine (prod_le_pow (c := y) (fun v _ => pr_nonneg' _) fun v hv0 => ?_).trans ?_
    · have := pr_okok_le (d := d) hv hv' (mem_compl.1 hv0)
      rwa [hsd] at this
    · refine pow_le_pow_of_le_one hy0 hy1 ?_
      have h1 := card_union_le (Zs S ρ) (Zs S' ρ')
      rw [card_Zs hv, card_Zs hv'] at h1
      rw [card_compl, Fintype.card_fin]
      omega
  have hy : y ≤ p ^ 2 * (1 + q * t / p ^ 2) := by
    rw [mul_add, mul_one, mul_div_cancel₀ _ (by positivity), hpq]
    nlinarith
  have hyp : y ^ (n - 2 * (k + s)) ≤ p ^ (2 * (n - 2 * (k + s))) * (1 + q * t / p ^ 2) ^ n := by
    have h1 : y ^ (n - 2 * (k + s)) ≤ (p ^ 2 * (1 + q * t / p ^ 2)) ^ (n - 2 * (k + s)) :=
      pow_le_pow_left₀ hy0 hy _
    rw [mul_pow, ← pow_mul] at h1
    have hw : 1 ≤ 1 + q * t / p ^ 2 := by
      have : 0 ≤ q * t / p ^ 2 := by positivity
      linarith
    have h2 : (1 + q * t / p ^ 2) ^ (n - 2 * (k + s)) ≤ (1 + q * t / p ^ 2) ^ n :=
      pow_le_pow_right₀ hw (Nat.sub_le _ _)
    calc y ^ (n - 2 * (k + s)) ≤ p ^ (2 * (n - 2 * (k + s))) *
          (1 + q * t / p ^ 2) ^ (n - 2 * (k + s)) := h1
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hpre := half_pow_union (card_PreSet hv) (card_PreSet hv')
    (card_inter_PreSet_le (d := d) (ρ := ρ) hv')
  have hmain := pr_pair_prod (d := d) (S := S) (ρ := ρ) (S' := S') (ρ' := ρ')
  have hPD : PD d n k ^ 2 = (1 / 2) ^ aPre d k * (1 / 2) ^ aPre d k *
      (p ^ (2 * (n - 2 * (k + s))) * p ^ (2 * (k + s))) := by
    have e : p ^ (2 * (n - 2 * (k + s))) * p ^ (2 * (k + s)) = (p ^ (n - (k + s))) ^ 2 := by
      rw [← pow_add, ← pow_mul]; congr 1; omega
    rw [e, PD, ← hpdef]; ring
  have hcard : (PreSet d S ρ).card = aPre d k := card_PreSet hv
  have hpw : 0 ≤ (1 + q * t / p ^ 2) ^ n := by
    have : 0 ≤ q * t / p ^ 2 := by positivity
    positivity
  calc pr (1 / 2) (fun x => D d S ρ x ∧ D d S' ρ' x) * p ^ (2 * (k + s))
      ≤ ((1 / 2) ^ (PreSet d S ρ ∪ PreSet d S' ρ').card * y ^ (n - 2 * (k + s))) *
          p ^ (2 * (k + s)) := by
        refine mul_le_mul_of_nonneg_right (hmain.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left hprod (by positivity)
    _ ≤ (((1 / 2) ^ aPre d k * (1 / 2) ^ aPre d k * 2 ^ bhat d (Zs S ρ) ρ' i) *
          (p ^ (2 * (n - 2 * (k + s))) * (1 + q * t / p ^ 2) ^ n)) * p ^ (2 * (k + s)) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ hyp (by positivity) (by positivity))
          (by positivity)
        exact hpre
    _ = PD d n k ^ 2 * 2 ^ bhat d (Zs S ρ) ρ' i * (1 + q * t / p ^ 2) ^ n := by
        rw [hPD]; ring

end Modal.S223
