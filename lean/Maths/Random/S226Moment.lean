import Maths.Random.S226Type

/-!
# S226: the pair bound and the second moment (the book's Lemma 1)

As in Theorem 223 (`Maths/Random/S223Pair.lean`, `S223Moment.lean`), with the prescribed arrows
`PreSet6 = PreSet \ (S × S)` (nothing is prescribed inside the block) and the values `pv6`
(`cv` on the block `S → ρ(ι)`):

* `D6_iff_pre`: `D6 ↔ (prescribed arrows) ∧ no outside point forbidden`;
* `card_PreSet6`: `|PreSet6| = aPre6 = k (s + #cout) + s²`;
* `card_inter_PreSet6_le`: the arrows prescribed by both `Z` and `Z'` number at most
  `b̂₆ = ∑_{j : ρ' j ∈ Z} (cnt j · i + s)`, `i = |Z ∩ S'|` (the book: `i c_Q + a₀`; "there is no
  term `i²`, because nothing is prescribed inside `G`");
* `pr_pair_le6`: `P(D6_Z ∧ D6_{Z'}) pok^{2(k+s)} ≤ P(D6)² 2^{b̂₆} (1 + q₀ 2^{-(k-i)}/pok²)^n`;
* `ex_Y2_le6`: `E[Y²] ≤ Rr6 E[Y]²` with
  `Rr6 = pok^{-2(k+s)} ∑_{i ≤ k} C(k+s,i) C(N,k-i)/C(n,k) (1 + q₀ 2^{-(k-i)}/pok²)^n
    ∏_j (1 + (k+s) 2^{cnt_j i + s}/N)` (`Tm6`: Theorem 223's `T_i` without `2^{i²}`).
-/

set_option linter.unusedSectionVars false

namespace Modal.S226

open Modal.Random Modal.S236 Modal.S209 Modal.S223 Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {e : Dat6 ι} {n : ℕ}
variable {S S' : Finset (Fin n)} {ρ ρ' : ι → Fin n} {k : ℕ}

section defs

variable (e : Dat6 ι) (S : Finset (Fin n)) (ρ : ι → Fin n)

/-- The prescribed arrows of `D6`. -/
def PreSet6 : Finset (Fin n × Fin n) := PreSet e.d S ρ \ (S ×ˢ S)

/-- Their values. -/
def pv6 (c : Fin n × Fin n) : Bool := if c.1 ∈ S then fcv e ρ c else pv e.d ρ c

end defs

lemma PreSet6_sub_Z (c : Fin n × Fin n) (h : c ∈ PreSet6 e S ρ) :
    c.1 ∈ Zs S ρ ∧ c.2 ∈ Zs S ρ := PreSet_sub c (mem_sdiff.1 h).1

lemma mem_PreSet6 (hv : Valid S ρ k) (hcin : ∀ j, e.d.cin j = true) {c : Fin n × Fin n} :
    c ∈ PreSet6 e S ρ ↔ (c.1 ∈ S ∧ ∃ j, c.2 = ρ j) ∨
      (∃ j, e.d.cout j = true ∧ c.1 = ρ j ∧ c.2 ∈ S) ∨ ∃ j j', c = (ρ j, ρ j') := by
  unfold PreSet6 PreSet
  obtain ⟨a, b⟩ := c
  simp only [mem_sdiff, mem_union, mem_product, mem_biUnion, mem_filter, mem_univ, true_and,
    mem_singleton, mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨((⟨ha, hb⟩ | ⟨j, -, ha, hb⟩) | ⟨j, hj, ha, hb⟩) | ⟨⟨j, j'⟩, he⟩, hn⟩
    · exact absurd ⟨ha, hb⟩ hn
    · exact Or.inl ⟨ha, j, hb⟩
    · exact Or.inr (Or.inl ⟨j, hj, ha, hb⟩)
    · exact Or.inr (Or.inr ⟨j, j', he.1.symm, he.2.symm⟩)
  · rintro (⟨ha, j, hb⟩ | ⟨j, hj, ha, hb⟩ | ⟨j, j', ha, hb⟩)
    · exact ⟨Or.inl (Or.inl (Or.inr ⟨j, hcin j, ha, hb⟩)), fun h => hv.2.2 j (hb ▸ h.2)⟩
    · exact ⟨Or.inl (Or.inr ⟨j, hj, ha, hb⟩), fun h => hv.2.2 j (ha ▸ h.1)⟩
    · exact ⟨Or.inr ⟨⟨j, j'⟩, ha.symm, hb.symm⟩, fun h => hv.2.2 j (ha ▸ h.1)⟩

lemma card_PreSet6 (hv : Valid S ρ k) (hcin : ∀ j, e.d.cin j = true) :
    (PreSet6 e S ρ).card = aPre6 e.d k := by
  have hsub : S ×ˢ S ⊆ PreSet e.d S ρ := fun c hc => by
    unfold PreSet; exact mem_union_left _ (mem_union_left _ (mem_union_left _ hc))
  have h1 := card_sdiff_add_card_eq_card hsub
  have h2 := card_PreSet (d := e.d) hv
  rw [card_product, hv.1] at h1
  have h3 := aPre_eq (e := e) hcin k
  unfold aPre at h3
  unfold PreSet6
  have hk2 : k ^ 2 = k * k := sq k
  omega

lemma D6_iff_pre (hv : Valid S ρ k) (hcin : ∀ j, e.d.cin j = true) (x : St n) :
    D6 e S ρ x ↔ (∀ c ∈ PreSet6 e S ρ, x c = pv6 e S ρ c) ∧
      ∀ v ∈ (Zs S ρ)ᶜ, ok e.d S ρ v x := by
  rw [D6_iff hv]
  unfold Hr
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun c hc => ?_, h4⟩
    rcases (mem_PreSet6 hv hcin).1 hc with ⟨ha, j, hb⟩ | ⟨j, hj, ha, hb⟩ | ⟨j, j', rfl⟩
    · obtain ⟨a, b⟩ := c; simp only at ha hb; subst hb
      unfold pv6; rw [if_pos ha, fcv_rho hv, h1 j a ha]
    · obtain ⟨a, b⟩ := c; simp only at ha hb; subst ha
      unfold pv6; rw [if_neg (hv.2.2 j), pv_of_S2 hv hb, h2 j hj b hb]
    · unfold pv6; rw [if_neg (hv.2.2 j), pv_rho hv, h3]
  · rintro ⟨h, h4⟩
    refine ⟨fun j a ha => ?_, fun j hj a ha => ?_, fun j j' => ?_, h4⟩
    · have := h (a, ρ j) ((mem_PreSet6 hv hcin).2 (Or.inl ⟨ha, j, rfl⟩))
      unfold pv6 at this; rw [if_pos ha, fcv_rho hv] at this; exact this
    · have := h (ρ j, a) ((mem_PreSet6 hv hcin).2 (Or.inr (Or.inl ⟨j, hj, rfl, ha⟩)))
      unfold pv6 at this; rw [if_neg (hv.2.2 j), pv_of_S2 hv ha] at this; exact this
    · have := h (ρ j, ρ j') ((mem_PreSet6 hv hcin).2 (Or.inr (Or.inr ⟨j, j', rfl⟩)))
      unfold pv6 at this; rw [if_neg (hv.2.2 j), pv_rho hv] at this; exact this

/-! ## The pair -/

/-- **The product for a pair.** -/
lemma pr_pair_prod6 (hv : Valid S ρ k) (hv' : Valid S' ρ' k) (hcin : ∀ j, e.d.cin j = true) :
    pr (1 / 2) (fun x => D6 e S ρ x ∧ D6 e S' ρ' x) ≤
      (1 / 2) ^ (PreSet6 e S ρ ∪ PreSet6 e S' ρ').card *
        ∏ v ∈ (Zs S ρ ∪ Zs S' ρ')ᶜ, pr (1 / 2) (fun x => ok e.d S ρ v x ∧ ok e.d S' ρ' v x) := by
  classical
  set g : Fin n × Fin n → Bool := fun c =>
    if c ∈ PreSet6 e S ρ then pv6 e S ρ c else pv6 e S' ρ' c
  have hsub := pr_mono (p := (1 / 2 : ℝ)) half_pos' half_le_one'
    (A := fun x => D6 e S ρ x ∧ D6 e S' ρ' x)
    (B := fun x => (∀ c ∈ PreSet6 e S ρ ∪ PreSet6 e S' ρ', x c = g c) ∧
      ∀ v ∈ (Zs S ρ ∪ Zs S' ρ')ᶜ, ok e.d S ρ v x ∧ ok e.d S' ρ' v x) (by
      rintro x ⟨h1, h2⟩
      obtain ⟨hP, hO⟩ := (D6_iff_pre hv hcin x).1 h1
      obtain ⟨hP', hO'⟩ := (D6_iff_pre hv' hcin x).1 h2
      refine ⟨fun c hc => ?_, fun v hv0 => ?_⟩
      · by_cases h : c ∈ PreSet6 e S ρ
        · simp only [g, if_pos h]; exact hP c h
        · simp only [g, if_neg h]; exact hP' c ((mem_union.1 hc).resolve_left h)
      · rw [mem_compl, mem_union, not_or] at hv0
        exact ⟨hO v (mem_compl.2 hv0.1), hO' v (mem_compl.2 hv0.2)⟩)
  refine hsub.trans (le_of_eq ?_)
  have hall := pr_forall_finset (p := (1 / 2 : ℝ)) (Zs S ρ ∪ Zs S' ρ')ᶜ
    (fun v x => ok e.d S ρ v x ∧ ok e.d S' ρ' v x) (fun v => ↑(Kp S ρ v ∪ Kp S' ρ' v))
    (fun v _ => by
      intro x y h
      have h1 : ∀ a ∈ (↑(Kp S ρ v) : Set _), x a = y a := fun a ha =>
        h a (by simp only [coe_union]; exact Or.inl ha)
      have h2 : ∀ a ∈ (↑(Kp S' ρ' v) : Set _), x a = y a := fun a ha =>
        h a (by simp only [coe_union]; exact Or.inr ha)
      simp only
      rw [dep_ok v x y h1, dep_ok v x y h2])
    (fun v hv0 w hw h => by
      rw [Finset.disjoint_coe]; exact disj_pairblock (mem_compl.1 hv0) (mem_compl.1 hw) h)
  rw [← hall]
  rw [pr_and (K := ↑(PreSet6 e S ρ ∪ PreSet6 e S' ρ'))
    (fun x y h => forall₂_congr fun c hc => by rw [h c hc])
    (Modal.Random.DependsOn.forall_finset _ _ (fun v => ↑(Kp S ρ v ∪ Kp S' ρ' v)) fun v _ => by
      intro x y h
      have h1 : ∀ a ∈ (↑(Kp S ρ v) : Set _), x a = y a := fun a ha =>
        h a (mem_coe.2 (mem_union_left _ (mem_coe.1 ha)))
      have h2 : ∀ a ∈ (↑(Kp S' ρ' v) : Set _), x a = y a := fun a ha =>
        h a (mem_coe.2 (mem_union_right _ (mem_coe.1 ha)))
      exact and_congr (dep_ok v x y h1) (dep_ok v x y h2))]
  · rw [pr_allEq, Finset.prod_congr rfl fun a _ => af_half _, prod_const]
  · refine Set.disjoint_iUnion₂_right.2 fun v hv0 => ?_
    rw [Finset.disjoint_coe]
    refine (Disjoint.mono_right (union_subset_union sdiff_subset sdiff_subset)
      (disj_pairblock_pre (d := e.d) (mem_compl.1 hv0))).symm

/-- The bound `b̂₆` for the overlap. -/
def bhat6 (d : Dat ι) (Z : Finset (Fin n)) (ρ' : ι → Fin n) (i : ℕ) : ℕ :=
  ∑ j ∈ univ.filter (fun j => ρ' j ∈ Z), (d.cnt j * i + Fintype.card ι)

lemma card_inter_PreSet6_le (hv' : Valid S' ρ' k)
    (hcin : ∀ j, e.d.cin j = true) :
    (PreSet6 e S ρ ∩ PreSet6 e S' ρ').card ≤ bhat6 e.d (Zs S ρ) ρ' (Zs S ρ ∩ S').card := by
  classical
  set Z := Zs S ρ
  set I := Z ∩ S'
  set Q := univ.filter (fun j => ρ' j ∈ Z)
  have hsub : PreSet6 e S ρ ∩ PreSet6 e S' ρ' ⊆
      (Q.filter fun j => e.d.cin j = true).biUnion (fun j => I ×ˢ {ρ' j}) ∪
        (Q.filter fun j => e.d.cout j = true).biUnion (fun j => {ρ' j} ×ˢ I) ∪
        (Q ×ˢ Q).image (fun p => (ρ' p.1, ρ' p.2)) := by
    intro c hc
    obtain ⟨h1, h2⟩ := mem_inter.1 hc
    have hZ := PreSet6_sub_Z c h1
    rcases (mem_PreSet6 hv' hcin).1 h2 with ⟨e1, j, e2⟩ | ⟨j, hj, e1, e2⟩ | ⟨j, j', rfl⟩
    · simp only [mem_union, mem_biUnion, mem_filter, mem_product, mem_singleton, mem_image]
      refine Or.inl (Or.inl ⟨j, ⟨?_, hcin j⟩, mem_inter.2 ⟨hZ.1, e1⟩, e2⟩)
      simp only [Q, mem_filter, mem_univ, true_and]; rw [← e2]; exact hZ.2
    · simp only [mem_union, mem_biUnion, mem_filter, mem_product, mem_singleton, mem_image]
      refine Or.inl (Or.inr ⟨j, ⟨?_, hj⟩, e1, mem_inter.2 ⟨hZ.2, e2⟩⟩)
      simp only [Q, mem_filter, mem_univ, true_and]; rw [← e1]; exact hZ.1
    · simp only [mem_union, mem_biUnion, mem_filter, mem_product, mem_singleton, mem_image]
      exact Or.inr ⟨(j, j'), ⟨mem_filter.2 ⟨mem_univ _, hZ.1⟩, mem_filter.2 ⟨mem_univ _, hZ.2⟩⟩,
        rfl⟩
  refine (card_le_card hsub).trans ?_
  refine (card_union_le _ _).trans ?_
  refine (add_le_add (card_union_le _ _) le_rfl).trans ?_
  have e2 := card_biUnion_le (s := Q.filter fun j => e.d.cin j = true)
    (t := fun j => I ×ˢ {ρ' j})
  have e3 := card_biUnion_le (s := Q.filter fun j => e.d.cout j = true)
    (t := fun j => {ρ' j} ×ˢ I)
  have e4 : ((Q ×ˢ Q).image (fun p => (ρ' p.1, ρ' p.2))).card ≤ Q.card * Fintype.card ι := by
    refine card_image_le.trans ?_
    rw [card_product]
    exact Nat.mul_le_mul_left _ (card_le_univ Q)
  simp only [card_product, card_singleton, mul_one, one_mul] at e2 e3
  rw [sum_const, smul_eq_mul] at e2 e3
  have hsum : ∑ j ∈ Q, (e.d.cnt j * I.card + Fintype.card ι) =
      (Q.filter fun j => e.d.cin j = true).card * I.card +
        (Q.filter fun j => e.d.cout j = true).card * I.card + Q.card * Fintype.card ι := by
    rw [sum_add_distrib, sum_const, smul_eq_mul, ← sum_mul]
    unfold Dat.cnt
    rw [sum_add_distrib, sum_ite, sum_ite, sum_const_zero, sum_const_zero, add_zero, add_zero,
      sum_const, sum_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one, add_mul]
  unfold bhat6
  rw [hsum]
  omega

/-- **The pair bound.** -/
theorem pr_pair_le6 (hv : Valid S ρ k) (hv' : Valid S' ρ' k) (hk : 1 ≤ k)
    (hcin : ∀ j, e.d.cin j = true) (hn : 2 * (k + Fintype.card ι) ≤ n) :
    pr (1 / 2) (fun x => D6 e S ρ x ∧ D6 e S' ρ' x) * pok e.d k ^ (2 * (k + Fintype.card ι)) ≤
      PD6 e.d n k ^ 2 * 2 ^ bhat6 e.d (Zs S ρ) ρ' (Zs S ρ ∩ S').card *
        (1 + q0 e.d k * (1 / 2) ^ (k - (Zs S ρ ∩ S').card) / pok e.d k ^ 2) ^ n := by
  set s := Fintype.card ι
  set i := (Zs S ρ ∩ S').card
  set q := q0 e.d k
  set p := pok e.d k with hpdef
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
  have hprod : ∏ v ∈ (Zs S ρ ∪ Zs S' ρ')ᶜ,
      pr (1 / 2) (fun x => ok e.d S ρ v x ∧ ok e.d S' ρ' v x) ≤ y ^ (n - 2 * (k + s)) := by
    refine (prod_le_pow (c := y) (fun v _ => pr_nonneg' _) fun v hv0 => ?_).trans ?_
    · have := pr_okok_le (d := e.d) hv hv' (mem_compl.1 hv0)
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
  have hpre := half_pow_union (card_PreSet6 hv hcin) (card_PreSet6 hv' hcin)
    (card_inter_PreSet6_le (e := e) (S := S) (ρ := ρ) hv' hcin)
  have hmain := pr_pair_prod6 (e := e) hv hv' hcin
  have hPD : PD6 e.d n k ^ 2 = (1 / 2) ^ aPre6 e.d k * (1 / 2) ^ aPre6 e.d k *
      (p ^ (2 * (n - 2 * (k + s))) * p ^ (2 * (k + s))) := by
    have e' : p ^ (2 * (n - 2 * (k + s))) * p ^ (2 * (k + s)) = (p ^ (n - (k + s))) ^ 2 := by
      rw [← pow_add, ← pow_mul]; congr 1; omega
    rw [e', PD6, ← hpdef]; ring
  have hpw : 0 ≤ (1 + q * t / p ^ 2) ^ n := by
    have : 0 ≤ q * t / p ^ 2 := by positivity
    positivity
  calc pr (1 / 2) (fun x => D6 e S ρ x ∧ D6 e S' ρ' x) * p ^ (2 * (k + s))
      ≤ ((1 / 2) ^ (PreSet6 e S ρ ∪ PreSet6 e S' ρ').card * y ^ (n - 2 * (k + s))) *
          p ^ (2 * (k + s)) := by
        refine mul_le_mul_of_nonneg_right (hmain.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left hprod (by positivity)
    _ ≤ (((1 / 2) ^ aPre6 e.d k * (1 / 2) ^ aPre6 e.d k * 2 ^ bhat6 e.d (Zs S ρ) ρ' i) *
          (p ^ (2 * (n - 2 * (k + s))) * (1 + q * t / p ^ 2) ^ n)) * p ^ (2 * (k + s)) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ hyp (by positivity) (by positivity))
          (by positivity)
        exact hpre
    _ = PD6 e.d n k ^ 2 * 2 ^ bhat6 e.d (Zs S ρ) ρ' i * (1 + q * t / p ^ 2) ^ n := by
        rw [hPD]; ring

/-! ## The count and its moments -/

variable (e) in
/-- `Y`: the number of configurations with `D6`. -/
noncomputable def Ycnt6 (k : ℕ) (x : St n) : ℝ := by
  classical exact ∑ Z ∈ Cf ι n k, if D6 e Z.1 Z.2 x then (1 : ℝ) else 0

lemma ex_Y6 (hcin : ∀ j, e.d.cin j = true) (k : ℕ) :
    ex (1 / 2) (Ycnt6 e (n := n) k) = (Cf ι n k).card * PD6 e.d n k := by
  classical
  unfold Ycnt6
  rw [s055_ex_sum]
  rw [Finset.sum_congr rfl fun Z hZ => by rw [s055_ex_ind, pr_D6 (mem_Cf.1 hZ) hcin], sum_const,
    nsmul_eq_mul]

lemma two_pow_bhat6 (Z : Finset (Fin n)) (ρ' : ι → Fin n) (i : ℕ) :
    (2 : ℝ) ^ bhat6 e.d Z ρ' i =
      ∏ j, (if ρ' j ∈ Z then (2 : ℝ) ^ (e.d.cnt j * i + Fintype.card ι) else 1) := by
  unfold bhat6
  rw [← Finset.prod_pow_eq_pow_sum, Finset.prod_filter]

/-- The term `T_i` (Theorem 223's without `2^{i²}`). -/
noncomputable def Tm6 (d : Dat ι) (n k i : ℕ) : ℝ :=
  let s := Fintype.card ι
  ((k + s).choose i : ℝ) * ((n - (k + s)).choose (k - i) : ℝ) / n.choose k *
    (1 + q0 d k * (1 / 2) ^ (k - i) / pok d k ^ 2) ^ n *
    ∏ j, (1 + ((k + s : ℕ) : ℝ) * 2 ^ (d.cnt j * i + s) / ((n - (k + s) : ℕ) : ℝ))

/-- The ratio bound. -/
noncomputable def Rr6 (d : Dat ι) (n k : ℕ) : ℝ :=
  (∑ i ∈ range (k + 1), Tm6 d n k i) / pok d k ^ (2 * (k + Fintype.card ι))

lemma Tm6_nonneg (n k i : ℕ) (hk : 1 ≤ k) : 0 ≤ Tm6 e.d n k i := by
  unfold Tm6
  have := pok_pos (d := e.d) hk
  have := q0_nonneg (d := e.d) (k := k)
  refine mul_nonneg (mul_nonneg (by positivity) (by positivity))
    (Finset.prod_nonneg fun j _ => by positivity)

lemma Tm6_le_Tm (n k i : ℕ) (hk : 1 ≤ k) : Tm6 e.d n k i ≤ Tm e.d n k i := by
  unfold Tm6 Tm
  simp only
  have := pok_pos (d := e.d) hk
  have := q0_nonneg (d := e.d) (k := k)
  have h1 : (1 : ℝ) ≤ 2 ^ (i ^ 2) := one_le_pow₀ (by norm_num)
  have h0 : 0 ≤ ((k + Fintype.card ι).choose i : ℝ) *
      ((n - (k + Fintype.card ι)).choose (k - i) : ℝ) / n.choose k := by positivity
  have hP : 0 ≤ ∏ j, (1 + ((k + Fintype.card ι : ℕ) : ℝ) * 2 ^ (e.d.cnt j * i + Fintype.card ι) /
      ((n - (k + Fintype.card ι) : ℕ) : ℝ)) := Finset.prod_nonneg fun j _ => by positivity
  have hW : 0 ≤ (1 + q0 e.d k * (1 / 2) ^ (k - i) / pok e.d k ^ 2) ^ n := by positivity
  have := le_mul_of_one_le_right h0 h1
  gcongr

/-- The summand before the normalisation. -/
noncomputable def Gt6 (d : Dat ι) (n k i : ℕ) : ℝ :=
  Wt d n k i * ∏ j, (((n - (k + Fintype.card ι) : ℕ) : ℝ) +
    ((k + Fintype.card ι : ℕ) : ℝ) * 2 ^ (d.cnt j * i + Fintype.card ι))

lemma Gt6_nonneg (n k i : ℕ) (hk : 1 ≤ k) : 0 ≤ Gt6 e.d n k i := by
  unfold Gt6
  exact mul_nonneg (Wt_nonneg n k i hk) (Finset.prod_nonneg fun j _ => by positivity)

lemma Tm6_mul (n k i : ℕ) (hN : k + Fintype.card ι < n) :
    (n.choose k : ℝ) * ((n - (k + Fintype.card ι) : ℕ) : ℝ) ^ Fintype.card ι * Tm6 e.d n k i =
      ((k + Fintype.card ι).choose i : ℝ) * ((n - (k + Fintype.card ι)).choose (k - i) : ℝ) *
        Gt6 e.d n k i := by
  have hch : (n.choose k : ℝ) ≠ 0 := by
    have : 0 < n.choose k := Nat.choose_pos (by omega)
    positivity
  have hN0 : ((n - (k + Fintype.card ι) : ℕ) : ℝ) ≠ 0 := by
    have : 0 < n - (k + Fintype.card ι) := by omega
    positivity
  have hprod : ∏ j, (((n - (k + Fintype.card ι) : ℕ) : ℝ) +
      ((k + Fintype.card ι : ℕ) : ℝ) * 2 ^ (e.d.cnt j * i + Fintype.card ι)) =
      ((n - (k + Fintype.card ι) : ℕ) : ℝ) ^ Fintype.card ι *
        ∏ j, (1 + ((k + Fintype.card ι : ℕ) : ℝ) * 2 ^ (e.d.cnt j * i + Fintype.card ι) /
          ((n - (k + Fintype.card ι) : ℕ) : ℝ)) := by
    rw [show ((n - (k + Fintype.card ι) : ℕ) : ℝ) ^ Fintype.card ι =
      ∏ _j : ι, ((n - (k + Fintype.card ι) : ℕ) : ℝ) by rw [prod_const, card_univ],
      ← prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    field_simp
  unfold Tm6 Gt6 Wt
  simp only
  rw [hprod]
  field_simp

/-- The inner sum for one configuration `Z`. -/
lemma inner_sum_le6 (k : ℕ) {S : Finset (Fin n)} {ρ : ι → Fin n} (hv : Valid S ρ k) (hk : 1 ≤ k)
    (hN : k + Fintype.card ι < n) :
    ∑ Z' ∈ Cf ι n k, (2 : ℝ) ^ bhat6 e.d (Zs S ρ) Z'.2 (Zs S ρ ∩ Z'.1).card *
      Wt e.d n k (Zs S ρ ∩ Z'.1).card ≤
      (n.choose k : ℝ) * ((n - (k + Fintype.card ι) : ℕ) : ℝ) ^ Fintype.card ι *
        ∑ i ∈ range (k + 1), Tm6 e.d n k i := by
  classical
  have hZ : (Zs S ρ).card = k + Fintype.card ι := card_Zs hv
  have h1 : ∑ Z' ∈ Cf ι n k, (2 : ℝ) ^ bhat6 e.d (Zs S ρ) Z'.2 (Zs S ρ ∩ Z'.1).card *
      Wt e.d n k (Zs S ρ ∩ Z'.1).card ≤
      ∑ S' ∈ (univ : Finset (Fin n)).powersetCard k, ∑ ρ' : ι → Fin n,
        (2 : ℝ) ^ bhat6 e.d (Zs S ρ) ρ' (Zs S ρ ∩ S').card * Wt e.d n k (Zs S ρ ∩ S').card := by
    rw [← Finset.sum_product']
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun Z' hZ' => ?_) (fun _ _ _ =>
      mul_nonneg (by positivity) (Wt_nonneg _ _ _ hk))
    unfold Cf at hZ'; exact (mem_filter.1 hZ').1
  refine h1.trans ?_
  have h2 : ∀ S' ∈ (univ : Finset (Fin n)).powersetCard k, ∑ ρ' : ι → Fin n,
      (2 : ℝ) ^ bhat6 e.d (Zs S ρ) ρ' (Zs S ρ ∩ S').card * Wt e.d n k (Zs S ρ ∩ S').card =
      Gt6 e.d n k (Zs S ρ ∩ S').card := by
    intro S' _
    simp_rw [two_pow_bhat6]
    rw [← Finset.sum_mul, sum_rho, hZ, Gt6]
    ring
  rw [Finset.sum_congr rfl h2]
  have h3 := sum_inter_le' (Zs S ρ) k (Gt6 e.d n k) (fun i => Gt6_nonneg n k i hk)
  rw [hZ] at h3
  refine h3.trans (le_of_eq ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (Tm6_mul n k i hN).symm

/-- **The second moment**: `E[Y²] ≤ Rr6 E[Y]²`. -/
theorem ex_Y2_le6 (hcin : ∀ j, e.d.cin j = true) (k : ℕ) (hk : 1 ≤ k)
    (hn : 2 * (k + Fintype.card ι) ≤ n) :
    ex (1 / 2) (fun x : St n => Ycnt6 e k x ^ 2) ≤
      Rr6 e.d n k * ex (1 / 2) (Ycnt6 e (n := n) k) ^ 2 := by
  classical
  set s := Fintype.card ι
  have hN : k + s < n := by omega
  have hp0 := pok_pos (d := e.d) hk
  have hsq : ∀ x, Ycnt6 e (n := n) k x ^ 2 = ∑ Z ∈ Cf ι n k, ∑ Z' ∈ Cf ι n k,
      if (D6 e Z.1 Z.2 x ∧ D6 e Z'.1 Z'.2 x) then (1 : ℝ) else 0 := by
    intro x
    unfold Ycnt6
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun Z _ => Finset.sum_congr rfl fun Z' _ => ?_
    by_cases h1 : D6 e Z.1 Z.2 x <;> by_cases h2 : D6 e Z'.1 Z'.2 x <;> simp [h1, h2]
  simp only [hsq]
  rw [s055_ex_sum, ex_Y6 hcin]
  have hpair : ∀ Z ∈ Cf ι n k, ex (1 / 2) (fun x => ∑ Z' ∈ Cf ι n k,
      if (D6 e Z.1 Z.2 x ∧ D6 e Z'.1 Z'.2 x) then (1 : ℝ) else 0) ≤
      PD6 e.d n k ^ 2 / pok e.d k ^ (2 * (k + s)) * ((n.choose k : ℝ) *
        ((n - (k + s) : ℕ) : ℝ) ^ s * ∑ i ∈ range (k + 1), Tm6 e.d n k i) := by
    intro Z hZ
    have hv := mem_Cf.1 hZ
    rw [s055_ex_sum]
    calc ∑ Z' ∈ Cf ι n k, ex (1 / 2) (fun x =>
          if (D6 e Z.1 Z.2 x ∧ D6 e Z'.1 Z'.2 x) then (1 : ℝ) else 0)
        = ∑ Z' ∈ Cf ι n k, pr (1 / 2) (fun x => D6 e Z.1 Z.2 x ∧ D6 e Z'.1 Z'.2 x) :=
          Finset.sum_congr rfl fun Z' _ => s055_ex_ind _
      _ ≤ ∑ Z' ∈ Cf ι n k, PD6 e.d n k ^ 2 / pok e.d k ^ (2 * (k + s)) *
          ((2 : ℝ) ^ bhat6 e.d (Zs Z.1 Z.2) Z'.2 (Zs Z.1 Z.2 ∩ Z'.1).card *
          Wt e.d n k (Zs Z.1 Z.2 ∩ Z'.1).card) := by
          refine Finset.sum_le_sum fun Z' hZ' => ?_
          unfold Wt
          have h := pr_pair_le6 (e := e) hv (mem_Cf.1 hZ') hk hcin hn
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          linarith
      _ = PD6 e.d n k ^ 2 / pok e.d k ^ (2 * (k + s)) * ∑ Z' ∈ Cf ι n k,
          ((2 : ℝ) ^ bhat6 e.d (Zs Z.1 Z.2) Z'.2 (Zs Z.1 Z.2 ∩ Z'.1).card *
          Wt e.d n k (Zs Z.1 Z.2 ∩ Z'.1).card) := by
          rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (inner_sum_le6 k hv hk hN) (by positivity)
  refine (Finset.sum_le_sum hpair).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have hC := card_Cf_ge (ι := ι) (n := n) k
  have hT : 0 ≤ ∑ i ∈ range (k + 1), Tm6 e.d n k i :=
    Finset.sum_nonneg fun i _ => Tm6_nonneg n k i hk
  have hPD := PD6_nonneg (e := e) (n := n) (k := k)
  unfold Rr6
  have e' : ((Cf ι n k).card : ℝ) * (PD6 e.d n k ^ 2 / pok e.d k ^ (2 * (k + s)) *
      ((n.choose k : ℝ) * ((n - (k + s) : ℕ) : ℝ) ^ s * ∑ i ∈ range (k + 1), Tm6 e.d n k i)) =
      ((Cf ι n k).card : ℝ) * ((n.choose k : ℝ) * ((n - (k + s) : ℕ) : ℝ) ^ s) *
        ((∑ i ∈ range (k + 1), Tm6 e.d n k i) / pok e.d k ^ (2 * (k + s)) * PD6 e.d n k ^ 2) := by
    ring
  rw [e']
  have h0 : 0 ≤ (∑ i ∈ range (k + 1), Tm6 e.d n k i) / pok e.d k ^ (2 * (k + s)) *
      PD6 e.d n k ^ 2 := by positivity
  calc ((Cf ι n k).card : ℝ) * ((n.choose k : ℝ) * ((n - (k + s) : ℕ) : ℝ) ^ s) *
        ((∑ i ∈ range (k + 1), Tm6 e.d n k i) / pok e.d k ^ (2 * (k + s)) * PD6 e.d n k ^ 2)
      ≤ ((Cf ι n k).card : ℝ) * (Cf ι n k).card *
        ((∑ i ∈ range (k + 1), Tm6 e.d n k i) / pok e.d k ^ (2 * (k + s)) * PD6 e.d n k ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC (by positivity)) h0
    _ = _ := by ring

end Modal.S226
