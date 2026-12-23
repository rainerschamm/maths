import Maths.Random.S227DFlip

/-!
# S227D: the second moment for `DA` (Theorem 223's Lemma 1 with present blocks)

The pair bound of Theorem 223 (`pr_pair_prod`, `pr_pair_le`) uses the prescribed arrows only
through the set `PreSet` and the fact that a state in `D_Z ∧ D_{Z'}` has *some* fixed values on
`PreSet ∪ PreSet'` (the values themselves are never used: if two configurations prescribe
contradictory values the joint probability is `0`, which only helps). So the same proof gives
the same bound for `DA` (`pr_pair_prod8`, `pr_pair_le8`, with the values `pvA` in place of `pv`),
and with it the same second moment `E[Y²] ≤ R E[Y]²` for the count `Ycnt8` of the configurations
with `DA` (`ex_Y2_le8`; `R = Rr`, Theorem 223's ratio, unchanged).
-/

set_option linter.unusedSectionVars false

namespace Modal.S227D

open Modal.Random Modal.S236 Modal.S209 Modal.S223 Modal.S227 Finset
open Modal.S207 hiding St

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} {f : Dat8 ι}
variable {S S' : Finset (Fin n)} {ρ ρ' : ι → Fin n} {k : ℕ}

/-- `DA`: the prescribed arrows have the values `pvA`, and no outside point is forbidden. -/
lemma DA_sub {x : St n} (hD : DA S ρ f x) :
    (∀ a ∈ PreSet f.e.d S ρ, x a = pvA f.J S ρ f.e.d a) ∧
      ∀ v ∈ (Zs S ρ)ᶜ, ok f.e.d S ρ v x := by
  obtain ⟨hP, hO⟩ := hD
  refine ⟨fun a ha => ?_, fun v hv => (ok_flp (mem_compl.1 hv) x).1 (hO v hv)⟩
  have := hP a ha
  unfold flp at this
  unfold pvA
  split_ifs at this ⊢ with h
  · rw [← this]; simp
  · exact this

/-- **The product for a pair**, for `DA`. -/
lemma pr_pair_prod8 :
    pr (1 / 2) (fun x => DA S ρ f x ∧ DA S' ρ' f x) ≤
      (1 / 2) ^ (PreSet f.e.d S ρ ∪ PreSet f.e.d S' ρ').card *
        ∏ v ∈ (Zs S ρ ∪ Zs S' ρ')ᶜ,
          pr (1 / 2) (fun x => ok f.e.d S ρ v x ∧ ok f.e.d S' ρ' v x) := by
  classical
  set d := f.e.d
  set g : Fin n × Fin n → Bool := fun c =>
    if c ∈ PreSet d S ρ then pvA f.J S ρ d c else pvA f.J S' ρ' d c
  have hsub := pr_mono (p := (1 / 2 : ℝ)) half_pos' half_le_one'
    (A := fun x => DA S ρ f x ∧ DA S' ρ' f x)
    (B := fun x => (∀ c ∈ PreSet d S ρ ∪ PreSet d S' ρ', x c = g c) ∧
      ∀ v ∈ (Zs S ρ ∪ Zs S' ρ')ᶜ, ok d S ρ v x ∧ ok d S' ρ' v x) (by
      rintro x ⟨h1, h2⟩
      obtain ⟨hP, hO⟩ := DA_sub h1
      obtain ⟨hP', hO'⟩ := DA_sub h2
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

/-- **The pair bound** for `DA` (Theorem 223's `pr_pair_le`, the same bound). -/
theorem pr_pair_le8 (hv : Valid S ρ k) (hv' : Valid S' ρ' k) (hk : 1 ≤ k)
    (hn : 2 * (k + Fintype.card ι) ≤ n) :
    pr (1 / 2) (fun x => DA S ρ f x ∧ DA S' ρ' f x) *
        pok f.e.d k ^ (2 * (k + Fintype.card ι)) ≤
      PD f.e.d n k ^ 2 * 2 ^ bhat f.e.d (Zs S ρ) ρ' (Zs S ρ ∩ S').card *
        (1 + q0 f.e.d k * (1 / 2) ^ (k - (Zs S ρ ∩ S').card) / pok f.e.d k ^ 2) ^ n := by
  set d := f.e.d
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
  have hmain := pr_pair_prod8 (f := f) (S := S) (ρ := ρ) (S' := S') (ρ' := ρ')
  have hPD : PD d n k ^ 2 = (1 / 2) ^ aPre d k * (1 / 2) ^ aPre d k *
      (p ^ (2 * (n - 2 * (k + s))) * p ^ (2 * (k + s))) := by
    have e : p ^ (2 * (n - 2 * (k + s))) * p ^ (2 * (k + s)) = (p ^ (n - (k + s))) ^ 2 := by
      rw [← pow_add, ← pow_mul]; congr 1; omega
    rw [e, PD, ← hpdef]; ring
  have hpw : 0 ≤ (1 + q * t / p ^ 2) ^ n := by
    have : 0 ≤ q * t / p ^ 2 := by positivity
    positivity
  calc pr (1 / 2) (fun x => DA S ρ f x ∧ DA S' ρ' f x) * p ^ (2 * (k + s))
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

/-! ## The count and its moments -/

variable (f) in
/-- `Y`: the number of configurations with `DA`. -/
noncomputable def Ycnt8 (k : ℕ) (x : St n) : ℝ := by
  classical exact ∑ Z ∈ Cf ι n k, if DA Z.1 Z.2 f x then (1 : ℝ) else 0

lemma ex_Y8 (k : ℕ) : ex (1 / 2) (Ycnt8 f (n := n) k) = (Cf ι n k).card * PD f.e.d n k := by
  classical
  unfold Ycnt8
  rw [s055_ex_sum]
  rw [Finset.sum_congr rfl fun Z hZ => by rw [s055_ex_ind, pr_DA (mem_Cf.1 hZ)], sum_const,
    nsmul_eq_mul]

/-- **The second moment** for `DA`: `E[Y²] ≤ R E[Y]²`, with Theorem 223's `R`. -/
theorem ex_Y2_le8 (k : ℕ) (hk : 1 ≤ k) (hn : 2 * (k + Fintype.card ι) ≤ n) :
    ex (1 / 2) (fun x : St n => Ycnt8 f k x ^ 2) ≤
      Rr f.e.d n k * ex (1 / 2) (Ycnt8 f (n := n) k) ^ 2 := by
  classical
  set d := f.e.d
  set s := Fintype.card ι
  have hN : k + s < n := by omega
  have hp0 := pok_pos (d := d) hk
  have hsq : ∀ x, Ycnt8 f (n := n) k x ^ 2 = ∑ Z ∈ Cf ι n k, ∑ Z' ∈ Cf ι n k,
      if (DA Z.1 Z.2 f x ∧ DA Z'.1 Z'.2 f x) then (1 : ℝ) else 0 := by
    intro x
    unfold Ycnt8
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun Z _ => Finset.sum_congr rfl fun Z' _ => ?_
    by_cases h1 : DA Z.1 Z.2 f x <;> by_cases h2 : DA Z'.1 Z'.2 f x <;> simp [h1, h2]
  simp only [hsq]
  rw [s055_ex_sum, ex_Y8]
  have hpair : ∀ Z ∈ Cf ι n k, ex (1 / 2) (fun x => ∑ Z' ∈ Cf ι n k,
      if (DA Z.1 Z.2 f x ∧ DA Z'.1 Z'.2 f x) then (1 : ℝ) else 0) ≤
      PD d n k ^ 2 / pok d k ^ (2 * (k + s)) * ((n.choose k : ℝ) *
        ((n - (k + s) : ℕ) : ℝ) ^ s * ∑ i ∈ range (k + 1), Tm d n k i) := by
    intro Z hZ
    have hv := mem_Cf.1 hZ
    rw [s055_ex_sum]
    calc ∑ Z' ∈ Cf ι n k, ex (1 / 2) (fun x =>
          if (DA Z.1 Z.2 f x ∧ DA Z'.1 Z'.2 f x) then (1 : ℝ) else 0)
        = ∑ Z' ∈ Cf ι n k, pr (1 / 2) (fun x => DA Z.1 Z.2 f x ∧ DA Z'.1 Z'.2 f x) :=
          Finset.sum_congr rfl fun Z' _ => s055_ex_ind _
      _ ≤ ∑ Z' ∈ Cf ι n k, PD d n k ^ 2 / pok d k ^ (2 * (k + s)) *
          ((2 : ℝ) ^ bhat d (Zs Z.1 Z.2) Z'.2 (Zs Z.1 Z.2 ∩ Z'.1).card *
          Wt d n k (Zs Z.1 Z.2 ∩ Z'.1).card) := by
          refine Finset.sum_le_sum fun Z' hZ' => ?_
          unfold Wt
          have h := pr_pair_le8 (f := f) hv (mem_Cf.1 hZ') hk hn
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

end Modal.S227D
