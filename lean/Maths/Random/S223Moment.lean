import Maths.Random.S223Pair

/-!
# S223: the count `Y` and its moments (the book's Lemma 1, "The count")

`Cf k`: the configurations `(S, ρ)` (`|S| = k`, `ρ` injective, avoiding `S`); `Ycnt k` the number
of them with `D_Z`. With `s = |ι|`, `N = n - (k + s)`:

* `card_Cf_ge`: `|Cf| ≥ C(n,k) N^s`;
* `ex_Y`: `E[Y] = |Cf| P(D)`;
* `sum_inter_le'`: the `k`-sets `S'` with `|Z ∩ S'| = i` number at most
  `C(|Z|, i) C(n - |Z|, k - i)`;
* `ex_Y2_le`: `E[Y²] ≤ R E[Y]²` with
  `R = pok^{-2(k+s)} ∑_{i ≤ k} C(k+s,i) C(N,k-i)/C(n,k) · 2^{i²} (1 + q₀ 2^{-(k-i)}/pok²)^n
    ∏_j (1 + (k+s) 2^{cnt_j i + s}/N)` (`Rr`, `Tm`).
-/

set_option linter.unusedSectionVars false

namespace Modal.S223

open Modal.Random Modal.S236 Modal.S209 Modal.S207 Modal.S222 Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : Dat ι} {n : ℕ}

variable (ι n) in
open Classical in
/-- The configurations. -/
noncomputable def Cf (k : ℕ) : Finset (Finset (Fin n) × (ι → Fin n)) :=
  (((univ : Finset (Fin n)).powersetCard k) ×ˢ (univ : Finset (ι → Fin n))).filter
    (fun Z => Valid Z.1 Z.2 k)

lemma mem_Cf {k : ℕ} {Z : Finset (Fin n) × (ι → Fin n)} : Z ∈ Cf ι n k ↔ Valid Z.1 Z.2 k := by
  classical
  unfold Cf
  simp only [mem_filter, mem_product, mem_powersetCard, subset_univ, true_and, mem_univ,
    and_true]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

variable (d) in
/-- `Y`: the number of configurations with `D_Z`. -/
noncomputable def Ycnt (k : ℕ) (x : St n) : ℝ := by
  classical exact ∑ Z ∈ Cf ι n k, if D d Z.1 Z.2 x then (1 : ℝ) else 0

/-- `|Cf| ≥ C(n,k) (n - (k+s))^s`. -/
lemma card_Cf_ge (k : ℕ) :
    (n.choose k : ℝ) * ((n - (k + Fintype.card ι) : ℕ) : ℝ) ^ Fintype.card ι ≤
      (Cf ι n k).card := by
  classical
  unfold Cf
  rw [Finset.card_filter, Finset.sum_product]
  have h : ∀ S ∈ (univ : Finset (Fin n)).powersetCard k,
      (n - (k + Fintype.card ι)) ^ Fintype.card ι ≤
        ∑ ρ ∈ (univ : Finset (ι → Fin n)), if Valid S ρ k then 1 else 0 := by
    intro S hS
    have hSk : S.card = k := (mem_powersetCard.1 hS).2
    rw [← Finset.card_filter]
    -- injective maps into `Sᶜ`
    let f : (ι ↪ {x // x ∈ Sᶜ}) → (ι → Fin n) := fun e j => (e j).1
    have hf : Function.Injective f := by
      intro e e' h
      ext j
      exact congrArg Fin.val (congrFun h j)
    have himg : (univ.map ⟨f, hf⟩) ⊆ (univ : Finset (ι → Fin n)).filter
        fun ρ => Valid S ρ k := by
      intro ρ hρ
      obtain ⟨e, -, rfl⟩ := mem_map.1 hρ
      refine mem_filter.2 ⟨mem_univ _, hSk, fun a b h => e.injective (Subtype.ext h), fun j => ?_⟩
      exact mem_compl.1 (e j).2
    have hc := card_le_card himg
    rw [card_map, card_univ, Fintype.card_embedding_eq, Fintype.card_coe, card_compl,
      Fintype.card_fin, hSk] at hc
    refine le_trans ?_ hc
    have := Nat.pow_sub_le_descFactorial (n - k) (Fintype.card ι)
    refine le_trans (Nat.pow_le_pow_left ?_ _) this
    omega
  have h2 := Finset.sum_le_sum h
  rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul] at h2
  exact_mod_cast h2

lemma ex_Y (k : ℕ) : ex (1 / 2) (Ycnt d (n := n) k) = (Cf ι n k).card * PD d n k := by
  classical
  unfold Ycnt
  rw [s055_ex_sum]
  rw [Finset.sum_congr rfl fun Z hZ => by rw [s055_ex_ind, pr_D (mem_Cf.1 hZ)], sum_const,
    nsmul_eq_mul]

/-- The `k`-sets by their intersection with a set `Z`. -/
lemma sum_inter_le' (Z : Finset (Fin n)) (k : ℕ) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ S' ∈ (univ : Finset (Fin n)).powersetCard k, f (Z ∩ S').card ≤
      ∑ i ∈ range (k + 1),
        (Z.card.choose i : ℝ) * ((n - Z.card).choose (k - i) : ℝ) * f i := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun S' => (Z ∩ S').card) (t := range (k + 1))
    (fun S' hS' => mem_range.2 (Nat.lt_succ_of_le ((card_le_card inter_subset_right).trans
      (mem_powersetCard.1 hS').2.le)))]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.sum_congr rfl (fun S' hS' => by rw [(mem_filter.1 hS').2]), Finset.sum_const,
    nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hf i)
  have hcard : (((univ : Finset (Fin n)).powersetCard k).filter
      fun S' => (Z ∩ S').card = i).card ≤ (Z.powersetCard i ×ˢ Zᶜ.powersetCard (k - i)).card := by
    refine Finset.card_le_card_of_injOn (fun S' => (Z ∩ S', S' \ Z)) ?_ ?_
    · intro S' hS'
      rw [mem_coe, mem_filter, mem_powersetCard] at hS'
      rw [mem_coe, mem_product, mem_powersetCard, mem_powersetCard]
      refine ⟨⟨inter_subset_left, hS'.2⟩, ?_, ?_⟩
      · intro u hu; exact mem_compl.2 (Finset.mem_sdiff.1 hu).2
      · show (S' \ Z).card = k - i
        have h1 := Finset.card_sdiff_add_card_inter S' Z
        have h2 : (S' ∩ Z).card = i := by rw [inter_comm]; exact hS'.2
        have h3 := hS'.1.2
        omega
    · intro A _ B _ h
      simp only [Prod.mk.injEq] at h
      rw [← Finset.sdiff_union_inter A Z, ← Finset.sdiff_union_inter B Z, h.2, inter_comm A,
        inter_comm B, h.1]
  rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_compl,
    Fintype.card_fin] at hcard
  exact_mod_cast hcard

/-- `2^{b̂}` as a product over the roles. -/
lemma two_pow_bhat (Z : Finset (Fin n)) (ρ' : ι → Fin n) (i : ℕ) :
    (2 : ℝ) ^ bhat d Z ρ' i =
      2 ^ (i ^ 2) * ∏ j, (if ρ' j ∈ Z then (2 : ℝ) ^ (d.cnt j * i + Fintype.card ι) else 1) := by
  unfold bhat
  rw [pow_add, ← Finset.prod_pow_eq_pow_sum, Finset.prod_filter]

/-- The sum over the maps `ρ'`. -/
lemma sum_rho (Z : Finset (Fin n)) (e : ι → ℕ) :
    ∑ ρ' : ι → Fin n, ∏ j, (if ρ' j ∈ Z then (2 : ℝ) ^ e j else 1) =
      ∏ j, (((n - Z.card : ℕ) : ℝ) + Z.card * 2 ^ e j) := by
  classical
  rw [← Fintype.prod_sum (fun j (y : Fin n) => if y ∈ Z then (2 : ℝ) ^ e j else 1)]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Finset.sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one,
    Finset.filter_mem_eq_inter, univ_inter, add_comm]
  congr 2
  rw [Finset.filter_not, Finset.filter_mem_eq_inter, univ_inter, ← compl_eq_univ_sdiff,
    card_compl, Fintype.card_fin]

/-- The term `T_i`. -/
noncomputable def Tm (d : Dat ι) (n k i : ℕ) : ℝ :=
  let s := Fintype.card ι
  ((k + s).choose i : ℝ) * ((n - (k + s)).choose (k - i) : ℝ) / n.choose k * 2 ^ (i ^ 2) *
    (1 + q0 d k * (1 / 2) ^ (k - i) / pok d k ^ 2) ^ n *
    ∏ j, (1 + ((k + s : ℕ) : ℝ) * 2 ^ (d.cnt j * i + s) / ((n - (k + s) : ℕ) : ℝ))

/-- The ratio bound. -/
noncomputable def Rr (d : Dat ι) (n k : ℕ) : ℝ :=
  (∑ i ∈ range (k + 1), Tm d n k i) / pok d k ^ (2 * (k + Fintype.card ι))

lemma Tm_nonneg (n k i : ℕ) (hk : 1 ≤ k) : 0 ≤ Tm d n k i := by
  unfold Tm
  have := pok_pos (d := d) hk
  have := q0_nonneg (d := d) (k := k)
  refine mul_nonneg (mul_nonneg (by positivity) (by positivity))
    (Finset.prod_nonneg fun j _ => by positivity)

/-- The weight of the outside points. -/
noncomputable def Wt (d : Dat ι) (n k i : ℕ) : ℝ :=
  (1 + q0 d k * (1 / 2) ^ (k - i) / pok d k ^ 2) ^ n

/-- The summand before the normalisation. -/
noncomputable def Gt (d : Dat ι) (n k i : ℕ) : ℝ :=
  2 ^ (i ^ 2) * Wt d n k i * ∏ j, (((n - (k + Fintype.card ι) : ℕ) : ℝ) +
    ((k + Fintype.card ι : ℕ) : ℝ) * 2 ^ (d.cnt j * i + Fintype.card ι))

lemma Wt_nonneg (n k i : ℕ) (hk : 1 ≤ k) : 0 ≤ Wt d n k i := by
  unfold Wt; have := pok_pos (d := d) hk; have := q0_nonneg (d := d) (k := k); positivity

lemma Gt_nonneg (n k i : ℕ) (hk : 1 ≤ k) : 0 ≤ Gt d n k i := by
  unfold Gt
  exact mul_nonneg (mul_nonneg (by positivity) (Wt_nonneg n k i hk))
    (Finset.prod_nonneg fun j _ => by positivity)

lemma Tm_mul (n k i : ℕ) (hN : k + Fintype.card ι < n) :
    (n.choose k : ℝ) * ((n - (k + Fintype.card ι) : ℕ) : ℝ) ^ Fintype.card ι * Tm d n k i =
      ((k + Fintype.card ι).choose i : ℝ) * ((n - (k + Fintype.card ι)).choose (k - i) : ℝ) *
        Gt d n k i := by
  have hch : (n.choose k : ℝ) ≠ 0 := by
    have : 0 < n.choose k := Nat.choose_pos (by omega)
    positivity
  have hN0 : ((n - (k + Fintype.card ι) : ℕ) : ℝ) ≠ 0 := by
    have : 0 < n - (k + Fintype.card ι) := by omega
    positivity
  have hprod : ∏ j, (((n - (k + Fintype.card ι) : ℕ) : ℝ) +
      ((k + Fintype.card ι : ℕ) : ℝ) * 2 ^ (d.cnt j * i + Fintype.card ι)) =
      ((n - (k + Fintype.card ι) : ℕ) : ℝ) ^ Fintype.card ι *
        ∏ j, (1 + ((k + Fintype.card ι : ℕ) : ℝ) * 2 ^ (d.cnt j * i + Fintype.card ι) /
          ((n - (k + Fintype.card ι) : ℕ) : ℝ)) := by
    rw [show ((n - (k + Fintype.card ι) : ℕ) : ℝ) ^ Fintype.card ι =
      ∏ _j : ι, ((n - (k + Fintype.card ι) : ℕ) : ℝ) by rw [prod_const, card_univ],
      ← prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    field_simp
  unfold Tm Gt Wt
  simp only
  rw [hprod]
  field_simp

/-- The inner sum for one configuration `Z`. -/
lemma inner_sum_le (k : ℕ) {S : Finset (Fin n)} {ρ : ι → Fin n} (hv : Valid S ρ k) (hk : 1 ≤ k)
    (hN : k + Fintype.card ι < n) :
    ∑ Z' ∈ Cf ι n k, (2 : ℝ) ^ bhat d (Zs S ρ) Z'.2 (Zs S ρ ∩ Z'.1).card *
      Wt d n k (Zs S ρ ∩ Z'.1).card ≤
      (n.choose k : ℝ) * ((n - (k + Fintype.card ι) : ℕ) : ℝ) ^ Fintype.card ι *
        ∑ i ∈ range (k + 1), Tm d n k i := by
  classical
  have hZ : (Zs S ρ).card = k + Fintype.card ι := card_Zs hv
  -- drop the validity filter
  have h1 : ∑ Z' ∈ Cf ι n k, (2 : ℝ) ^ bhat d (Zs S ρ) Z'.2 (Zs S ρ ∩ Z'.1).card *
      Wt d n k (Zs S ρ ∩ Z'.1).card ≤
      ∑ S' ∈ (univ : Finset (Fin n)).powersetCard k, ∑ ρ' : ι → Fin n,
        (2 : ℝ) ^ bhat d (Zs S ρ) ρ' (Zs S ρ ∩ S').card * Wt d n k (Zs S ρ ∩ S').card := by
    rw [← Finset.sum_product']
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun Z' hZ' => ?_) (fun _ _ _ =>
      mul_nonneg (by positivity) (Wt_nonneg _ _ _ hk))
    unfold Cf at hZ'; exact (mem_filter.1 hZ').1
  refine h1.trans ?_
  -- the sum over `ρ'`
  have h2 : ∀ S' ∈ (univ : Finset (Fin n)).powersetCard k, ∑ ρ' : ι → Fin n,
      (2 : ℝ) ^ bhat d (Zs S ρ) ρ' (Zs S ρ ∩ S').card * Wt d n k (Zs S ρ ∩ S').card =
      Gt d n k (Zs S ρ ∩ S').card := by
    intro S' _
    simp_rw [two_pow_bhat]
    rw [← Finset.sum_mul, ← Finset.mul_sum, sum_rho, hZ, Gt]
    ring
  rw [Finset.sum_congr rfl h2]
  have h3 := sum_inter_le' (Zs S ρ) k (Gt d n k) (fun i => Gt_nonneg n k i hk)
  rw [hZ] at h3
  refine h3.trans (le_of_eq ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (Tm_mul n k i hN).symm

/-- **The second moment**: `E[Y²] ≤ R E[Y]²`. -/
theorem ex_Y2_le (k : ℕ) (hk : 1 ≤ k) (hn : 2 * (k + Fintype.card ι) ≤ n) :
    ex (1 / 2) (fun x : St n => Ycnt d k x ^ 2) ≤
      Rr d n k * ex (1 / 2) (Ycnt d (n := n) k) ^ 2 := by
  classical
  set s := Fintype.card ι
  have hN : k + s < n := by omega
  have hp0 := pok_pos (d := d) hk
  have hsq : ∀ x, Ycnt d (n := n) k x ^ 2 = ∑ Z ∈ Cf ι n k, ∑ Z' ∈ Cf ι n k,
      if (D d Z.1 Z.2 x ∧ D d Z'.1 Z'.2 x) then (1 : ℝ) else 0 := by
    intro x
    unfold Ycnt
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun Z _ => Finset.sum_congr rfl fun Z' _ => ?_
    by_cases h1 : D d Z.1 Z.2 x <;> by_cases h2 : D d Z'.1 Z'.2 x <;> simp [h1, h2]
  simp only [hsq]
  rw [s055_ex_sum, ex_Y]
  have hpair : ∀ Z ∈ Cf ι n k, ex (1 / 2) (fun x => ∑ Z' ∈ Cf ι n k,
      if (D d Z.1 Z.2 x ∧ D d Z'.1 Z'.2 x) then (1 : ℝ) else 0) ≤
      PD d n k ^ 2 / pok d k ^ (2 * (k + s)) * ((n.choose k : ℝ) *
        ((n - (k + s) : ℕ) : ℝ) ^ s * ∑ i ∈ range (k + 1), Tm d n k i) := by
    intro Z hZ
    have hv := mem_Cf.1 hZ
    rw [s055_ex_sum]
    calc ∑ Z' ∈ Cf ι n k, ex (1 / 2) (fun x =>
          if (D d Z.1 Z.2 x ∧ D d Z'.1 Z'.2 x) then (1 : ℝ) else 0)
        = ∑ Z' ∈ Cf ι n k, pr (1 / 2) (fun x => D d Z.1 Z.2 x ∧ D d Z'.1 Z'.2 x) :=
          Finset.sum_congr rfl fun Z' _ => s055_ex_ind _
      _ ≤ ∑ Z' ∈ Cf ι n k, PD d n k ^ 2 / pok d k ^ (2 * (k + s)) *
          ((2 : ℝ) ^ bhat d (Zs Z.1 Z.2) Z'.2 (Zs Z.1 Z.2 ∩ Z'.1).card *
          Wt d n k (Zs Z.1 Z.2 ∩ Z'.1).card) := by
          refine Finset.sum_le_sum fun Z' hZ' => ?_
          unfold Wt
          have h := pr_pair_le (d := d) hv (mem_Cf.1 hZ') hk hn
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          linarith
      _ = PD d n k ^ 2 / pok d k ^ (2 * (k + s)) * ∑ Z' ∈ Cf ι n k,
          ((2 : ℝ) ^ bhat d (Zs Z.1 Z.2) Z'.2 (Zs Z.1 Z.2 ∩ Z'.1).card *
          Wt d n k (Zs Z.1 Z.2 ∩ Z'.1).card) := by
          rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (inner_sum_le k hv hk hN) (by positivity)
  refine (Finset.sum_le_sum hpair).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have hC := card_Cf_ge (ι := ι) (n := n) k
  have hT : 0 ≤ ∑ i ∈ range (k + 1), Tm d n k i :=
    Finset.sum_nonneg fun i _ => Tm_nonneg n k i hk
  have hPD := PD_nonneg (d := d) (n := n) (k := k)
  unfold Rr
  have e : ((Cf ι n k).card : ℝ) * (PD d n k ^ 2 / pok d k ^ (2 * (k + s)) *
      ((n.choose k : ℝ) * ((n - (k + s) : ℕ) : ℝ) ^ s * ∑ i ∈ range (k + 1), Tm d n k i)) =
      ((Cf ι n k).card : ℝ) * ((n.choose k : ℝ) * ((n - (k + s) : ℕ) : ℝ) ^ s) *
        ((∑ i ∈ range (k + 1), Tm d n k i) / pok d k ^ (2 * (k + s)) * PD d n k ^ 2) := by
    ring
  rw [e]
  have h0 : 0 ≤ (∑ i ∈ range (k + 1), Tm d n k i) / pok d k ^ (2 * (k + s)) * PD d n k ^ 2 := by
    positivity
  calc ((Cf ι n k).card : ℝ) * ((n.choose k : ℝ) * ((n - (k + s) : ℕ) : ℝ) ^ s) *
        ((∑ i ∈ range (k + 1), Tm d n k i) / pok d k ^ (2 * (k + s)) * PD d n k ^ 2)
      ≤ ((Cf ι n k).card : ℝ) * (Cf ι n k).card *
        ((∑ i ∈ range (k + 1), Tm d n k i) / pok d k ^ (2 * (k + s)) * PD d n k ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC (by positivity)) h0
    _ = _ := by ring

end Modal.S223
