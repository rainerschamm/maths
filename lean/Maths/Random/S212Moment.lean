import Maths.Random.S212Pair
import Maths.Random.S093Part

/-!
# S212: the counts `Z`, `W` and Paley–Zygmund at a fixed size

`Cfg n k q`: the configurations `(S, x₀, r)`, `S` a `k`-subset of `P`, `x₀ ≠ r` in `Q`.
`Z` counts those with `D_σ`, `W` those with `D_σ ∧ H_σ` (`W ≤ Z`).

* `ex_Z`: `E[Z] = |Cfg| P₀`, `P₀ = P(D_σ) = 2^{-(k²+2k+1)} β^{n-k-1}`;
* `ex_W_ge`: `E[W] ≥ (1/8 - ε) E[Z]` (from `good_ge`);
* `ex_Z2_le`: `E[Z²] ≤ |Cfg| ∑_i C(k,i) C(n-k,k-i) ((q-1)² B₀₀ + (q-1)(B₁₀ + B₀₁) + B₁₁)`;
* `fixed_bound`: `Pr(𝒢_n ↠ ℱ_x) E[Z²] ≥ ((1/8 - ε) E[Z])²` (Paley–Zygmund, `s093_pz`, and Lemma 2).
-/

namespace Modal.S212

open Finset Modal.Random Real

variable {n : ℕ}

local notation "β" => Modal.S207.beta

/-- The configurations. -/
def Cfg (n k q : ℕ) : Finset (Finset (Fin n) × Fin n × Fin n) :=
  ((Ps n q).powersetCard k) ×ˢ ((Qs n q ×ˢ Qs n q).filter fun p => p.1 ≠ p.2)

open Classical in
/-- `Z`. -/
noncomputable def Zc (k q : ℕ) (x : St n) : ℝ :=
  ∑ σ ∈ Cfg n k q, if Dev σ.1 σ.2.1 σ.2.2 x then (1 : ℝ) else 0

open Classical in
/-- `W`. -/
noncomputable def Wc (k q : ℕ) (x : St n) : ℝ :=
  ∑ σ ∈ Cfg n k q, if Dev σ.1 σ.2.1 σ.2.2 x ∧ Hev σ.1 σ.2.1 σ.2.2 x then (1 : ℝ) else 0

/-- `P₀`. -/
noncomputable def P0 (n k : ℕ) : ℝ := (1 / 2) ^ (k ^ 2 + 2 * k + 1) * β k ^ (n - k - 1)

lemma mem_Cfg {k q : ℕ} {σ : Finset (Fin n) × Fin n × Fin n} :
    σ ∈ Cfg n k q ↔ (σ.1 ⊆ Ps n q ∧ σ.1.card = k) ∧ (σ.2.1 ∈ Qs n q ∧ σ.2.2 ∈ Qs n q) ∧
      σ.2.1 ≠ σ.2.2 := by
  simp [Cfg, mem_powersetCard, and_assoc]

lemma Cfg_facts {k q : ℕ} {σ : Finset (Fin n) × Fin n × Fin n} (h : σ ∈ Cfg n k q) :
    σ.2.1 ∉ σ.1 ∧ σ.2.2 ∉ σ.1 ∧ σ.2.1 ≠ σ.2.2 := by
  obtain ⟨⟨hS, -⟩, ⟨h0, hr⟩, hne⟩ := mem_Cfg.1 h
  exact ⟨fun h' => not_mem_P_of_Q h0 (hS h'), fun h' => not_mem_P_of_Q hr (hS h'), hne⟩

lemma card_OutF {S : Finset (Fin n)} {x0 r : Fin n} (hS0 : x0 ∉ S) (hSr : r ∉ S)
    (hxr : x0 ≠ r) : (OutF S x0 r).card = n - S.card - 2 := by
  classical
  have : OutF S x0 r = (S ∪ {x0, r})ᶜ := by
    ext v; rw [mem_OutF, mem_compl]; simp [not_or]; tauto
  rw [this, card_compl, Fintype.card_fin, card_union_of_disjoint (by
    rw [Finset.disjoint_left]; intro v hv h
    simp only [mem_insert, mem_singleton] at h
    rcases h with rfl | rfl <;> contradiction), card_pair hxr]
  omega

lemma pr_Dev_eq {S : Finset (Fin n)} {x0 r : Fin n} (hS0 : x0 ∉ S) (hSr : r ∉ S)
    (hxr : x0 ≠ r) (hk : S.card + 2 ≤ n) :
    pr (1 / 2) (Dev S x0 r) = P0 n S.card := by
  rw [pr_Dev hS0 hSr hxr, pr_Core hS0 hSr hxr, card_OutF hS0 hSr hxr, P0, mul_assoc, ← pow_succ']
  congr 2; omega

lemma card_Cfg {k q : ℕ} (hq : q ≤ n) :
    (Cfg n k q).card = (n - q).choose k * (q * (q - 1)) := by
  classical
  unfold Cfg
  rw [card_product, card_powersetCard]
  have hP : (Ps n q).card = n - q := by
    have : Ps n q = (Qs n q)ᶜ := by ext v; simp [Ps, Qs]
    rw [this, card_compl, Fintype.card_fin]
    congr 1
    unfold Qs
    rw [show (univ.filter fun v : Fin n => v.val < q) = (univ : Finset (Fin n)).filter
      (fun v => v.val < q) from rfl]
    rw [Fin.card_filter_val_lt]; omega
  have hQ : (Qs n q).card = q := by
    unfold Qs; rw [Fin.card_filter_val_lt]; omega
  rw [hP]
  congr 1
  have := Finset.card_filter_add_card_filter_not (s := Qs n q ×ˢ Qs n q) (fun p => p.1 ≠ p.2)
  have hd : ((Qs n q ×ˢ Qs n q).filter fun p => ¬ (p.1 ≠ p.2)).card = (Qs n q).card := by
    refine card_bij (fun p _ => p.1) (fun p hp => (mem_product.1 (mem_filter.1 hp).1).1)
      (fun p hp p' hp' h => ?_) (fun v hv => ⟨(v, v), by simp [hv], rfl⟩)
    have e1 := (mem_filter.1 hp).2; have e2 := (mem_filter.1 hp').2
    simp only [ne_eq, not_not] at e1 e2
    exact Prod.ext h (by rw [← e1, ← e2, h])
  rw [card_product, hd, hQ] at this
  rcases q with _ | q
  · simp at this ⊢; omega
  · simp only [Nat.add_sub_cancel]
    have : ((Qs n (q + 1) ×ˢ Qs n (q + 1)).filter fun p => p.1 ≠ p.2).card = (q + 1) * q := by
      have h2 : (q + 1) * (q + 1) = (q + 1) * q + (q + 1) := by ring
      omega
    exact this

lemma Cfg_card_k {k q : ℕ} {σ : Finset (Fin n) × Fin n × Fin n} (h : σ ∈ Cfg n k q) :
    σ.1.card = k := (mem_Cfg.1 h).1.2

/-- `E[Z] = |Cfg| P₀`. -/
theorem ex_Z {k q : ℕ} (hk : k + 2 ≤ n) :
    ex (1 / 2) (Zc (n := n) k q) = (Cfg n k q).card * P0 n k := by
  classical
  unfold Zc
  rw [s055_ex_sum, Finset.sum_congr rfl fun σ hσ => by
    obtain ⟨h0, hr, hne⟩ := Cfg_facts hσ
    rw [s055_ex_ind, pr_Dev_eq h0 hr hne (by rw [Cfg_card_k hσ]; exact hk), Cfg_card_k hσ],
    Finset.sum_const, nsmul_eq_mul]

/-- `E[W] ≥ (1/8 - ε) E[Z]`. -/
theorem ex_W_ge {k q : ℕ} (hk : k + 2 ≤ n) (P : Par) (hP : ParOk n k (n - k - 2) P) :
    (1 / 8 - epsTot n k (n - k - 2) P) * ex (1 / 2) (Zc (n := n) k q) ≤
      ex (1 / 2) (Wc (n := n) k q) := by
  classical
  unfold Zc Wc
  rw [s055_ex_sum, s055_ex_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun σ hσ => ?_
  obtain ⟨h0, hr, hne⟩ := Cfg_facts hσ
  have hcard := Cfg_card_k hσ
  rw [s055_ex_ind, s055_ex_ind]
  have hN : (OutF σ.1 σ.2.1 σ.2.2).card = n - k - 2 := by rw [card_OutF h0 hr hne, hcard]
  have := good_ge h0 hr hne P (by rw [hcard, hN]; exact hP)
  rw [hcard, hN] at this
  exact this

lemma Bpair_nonneg (n k i : ℕ) (e0 e1 : Bool) : 0 ≤ Bpair n k i e0 e1 := by
  unfold Bpair
  have := gpair_nonneg k i e0
  positivity

/-- The bound for the sum over `x₀', r'`. -/
noncomputable def Bsum (n k q i : ℕ) : ℝ :=
  ((q : ℝ) - 1) ^ 2 * Bpair n k i false false +
    ((q : ℝ) - 1) * (Bpair n k i true false + Bpair n k i false true) + Bpair n k i true true

lemma Bsum_nonneg {q : ℕ} (hq : 1 ≤ q) (n k i : ℕ) : 0 ≤ Bsum n k q i := by
  unfold Bsum
  have hq' : (0 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have h1 := Bpair_nonneg n k i false false
  have h2 := Bpair_nonneg n k i true false
  have h3 := Bpair_nonneg n k i false true
  have h4 := Bpair_nonneg n k i true true
  positivity

lemma sum_decide {α : Type*} [DecidableEq α] (Q : Finset α) {a : α} (ha : a ∈ Q) (g : Bool → ℝ) :
    ∑ b ∈ Q, g (decide (a = b)) = g true + ((Q.card : ℝ) - 1) * g false := by
  rw [← Finset.add_sum_erase Q _ ha, decide_eq_true rfl]
  rw [Finset.sum_congr rfl (g := fun _ => g false) (fun b hb => by
    rw [decide_eq_false (fun h => (ne_of_mem_erase hb) h.symm)]), Finset.sum_const,
    card_erase_of_mem ha, nsmul_eq_mul]
  have : 1 ≤ Q.card := card_pos.2 ⟨a, ha⟩
  push_cast [this]; ring

/-- `E[Z²] ≤ |Cfg| ∑_i C(k,i) C(n-k,k-i) B_sum(i)`. -/
theorem ex_Z2_le {k q : ℕ} (hq : q ≤ n) (hq1 : 1 ≤ q) :
    ex (1 / 2) (fun x => Zc (n := n) k q x ^ 2) ≤
      (Cfg n k q).card * ∑ i ∈ range (k + 1),
        (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) * Bsum n k q i := by
  classical
  have hsq : ∀ x, Zc (n := n) k q x ^ 2 = ∑ σ ∈ Cfg n k q, ∑ σ' ∈ Cfg n k q,
      if (Dev σ.1 σ.2.1 σ.2.2 x ∧ Dev σ'.1 σ'.2.1 σ'.2.2 x) then (1 : ℝ) else 0 := by
    intro x
    unfold Zc
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ' _ => ?_
    by_cases h1 : Dev σ.1 σ.2.1 σ.2.2 x <;> by_cases h2 : Dev σ'.1 σ'.2.1 σ'.2.2 x <;>
      simp [h1, h2]
  simp only [hsq]
  rw [s055_ex_sum]
  have hQ : (Qs n q).card = q := by unfold Qs; rw [Fin.card_filter_val_lt]; omega
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun σ hσ => ?_
  obtain ⟨⟨hS, hSk⟩, ⟨h0, hr⟩, hne⟩ := mem_Cfg.1 hσ
  rw [s055_ex_sum]
  -- each pair
  have h1 : ∀ σ' ∈ Cfg n k q, ex (1 / 2) (fun x =>
      if (Dev σ.1 σ.2.1 σ.2.2 x ∧ Dev σ'.1 σ'.2.1 σ'.2.2 x) then (1 : ℝ) else 0) ≤
      Bpair n k (σ.1 ∩ σ'.1).card (decide (σ.2.1 = σ'.2.1)) (decide (σ.2.2 = σ'.2.2)) := by
    intro σ' hσ'
    obtain ⟨⟨hS', hSk'⟩, ⟨h0', hr'⟩, hne'⟩ := mem_Cfg.1 hσ'
    rw [s055_ex_ind, ← hSk]
    exact pr_pair_le hS hS' h0 hr h0' hr' hne hne' (by rw [hSk, hSk'])
  refine (Finset.sum_le_sum h1).trans ?_
  -- drop the condition `x₀' ≠ r'`
  have h2 : ∑ σ' ∈ Cfg n k q, Bpair n k (σ.1 ∩ σ'.1).card (decide (σ.2.1 = σ'.2.1))
      (decide (σ.2.2 = σ'.2.2)) ≤ ∑ S' ∈ (Ps n q).powersetCard k, Bsum n k q (σ.1 ∩ S').card := by
    unfold Cfg
    rw [Finset.sum_product]
    refine Finset.sum_le_sum fun S' _ => ?_
    calc ∑ p ∈ (Qs n q ×ˢ Qs n q).filter (fun p => p.1 ≠ p.2),
          Bpair n k (σ.1 ∩ S').card (decide (σ.2.1 = p.1)) (decide (σ.2.2 = p.2))
        ≤ ∑ p ∈ Qs n q ×ˢ Qs n q,
          Bpair n k (σ.1 ∩ S').card (decide (σ.2.1 = p.1)) (decide (σ.2.2 = p.2)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            fun _ _ _ => Bpair_nonneg _ _ _ _ _
      _ = Bsum n k q (σ.1 ∩ S').card := by
          rw [Finset.sum_product]
          rw [Finset.sum_congr rfl fun a _ => sum_decide (Qs n q) hr
            (fun e1 => Bpair n k (σ.1 ∩ S').card (decide (σ.2.1 = a)) e1)]
          rw [Finset.sum_add_distrib, sum_decide (Qs n q) h0
            (fun e0 => Bpair n k (σ.1 ∩ S').card e0 true), ← Finset.mul_sum,
            sum_decide (Qs n q) h0 (fun e0 => Bpair n k (σ.1 ∩ S').card e0 false), hQ]
          unfold Bsum; ring
  refine h2.trans ?_
  have h3 : ∑ S' ∈ (Ps n q).powersetCard k, Bsum n k q (σ.1 ∩ S').card ≤
      ∑ S' ∈ (univ : Finset (Fin n)).powersetCard k, Bsum n k q (σ.1 ∩ S').card := by
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (powersetCard_mono (subset_univ _)) fun _ _ _ => Bsum_nonneg hq1 _ _ _
  refine h3.trans ?_
  have := s055_sum_inter_le σ.1 (fun i => Bsum n k q i) (fun i => Bsum_nonneg hq1 _ _ _)
  rw [hSk] at this
  convert this using 2

/-- **Paley–Zygmund at a fixed size**: `((1/8 - ε) E[Z])² ≤ Pr(𝒢_n ↠ ℱ_x) · bound(E[Z²])`. -/
theorem fixed_bound {k q : ℕ} (hk : k + 2 ≤ n) (hq : q ≤ n) (hq1 : 1 ≤ q) (P : Par)
    (hP : ParOk n k (n - k - 2) P) (hε : epsTot n k (n - k - 2) P ≤ 1 / 8) :
    ((1 / 8 - epsTot n k (n - k - 2) P) * ((Cfg n k q).card * P0 n k)) ^ 2 ≤
      prob (1 / 2) (fun E : Config n => MapsOnto (rel E) Fx) *
        ((Cfg n k q).card * ∑ i ∈ range (k + 1),
          (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) * Bsum n k q i) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hW0 : ∀ x, 0 ≤ Wc (n := n) k q x := fun x =>
    Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hWZ : ∀ x, Wc (n := n) k q x ≤ Zc (n := n) k q x := fun x =>
    Finset.sum_le_sum fun σ _ => by
      by_cases h1 : Dev σ.1 σ.2.1 σ.2.2 x <;> by_cases h2 : Hev σ.1 σ.2.1 σ.2.2 x <;> simp [h1, h2]
  -- `W ≠ 0` gives a partition
  have hprob : pr (1 / 2 : ℝ) (fun x => Wc (n := n) k q x ≠ 0) ≤
      prob (1 / 2 : ℝ) (fun E : Config n => MapsOnto (rel E) Fx) := by
    rw [prob_eq_pr]
    refine pr_mono hp hp1 fun x hx => ?_
    obtain ⟨σ, hσ, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    have hc : Dev σ.1 σ.2.1 σ.2.2 x ∧ Hev σ.1 σ.2.1 σ.2.2 x := by
      by_contra h; simp [h] at hne
    obtain ⟨h0, hr, hne'⟩ := Cfg_facts hσ
    exact lemma2 ⟨h0, hr, hne', hc.1, hc.2⟩
  have hEW := ex_W_ge (q := q) hk P hP
  rw [ex_Z hk] at hEW
  have hpz := s093_pz (Wc (n := n) k q)
  have hsq : ex (1 / 2 : ℝ) (fun x => Wc (n := n) k q x ^ 2) ≤
      ex (1 / 2 : ℝ) (fun x => Zc (n := n) k q x ^ 2) :=
    s055_ex_mono hp hp1 fun x => pow_le_pow_left₀ (hW0 x) (hWZ x) 2
  have hZ2 := ex_Z2_le (k := k) hq hq1 (n := n)
  have hP0 : 0 ≤ P0 n k := by unfold P0; have := beta_pos' k; positivity
  have h0 : 0 ≤ (1 / 8 - epsTot n k (n - k - 2) P) * ((Cfg n k q).card * P0 n k) := by
    have : 0 ≤ 1 / 8 - epsTot n k (n - k - 2) P := by linarith
    positivity
  have hPr0 := pr_nonneg (p := (1 / 2 : ℝ)) hp hp1 (fun x => Wc (n := n) k q x ≠ 0)
  have hE20 : 0 ≤ ex (1 / 2 : ℝ) (fun x => Wc (n := n) k q x ^ 2) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (wt_nonneg hp hp1 x) (sq_nonneg _)
  calc ((1 / 8 - epsTot n k (n - k - 2) P) * ((Cfg n k q).card * P0 n k)) ^ 2
      ≤ ex (1 / 2 : ℝ) (Wc (n := n) k q) ^ 2 := pow_le_pow_left₀ h0 hEW 2
    _ ≤ ex (1 / 2 : ℝ) (fun x => Wc (n := n) k q x ^ 2) *
          pr (1 / 2 : ℝ) (fun x => Wc (n := n) k q x ≠ 0) := hpz
    _ ≤ ((Cfg n k q).card * ∑ i ∈ range (k + 1),
          (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) * Bsum n k q i) *
          prob (1 / 2 : ℝ) (fun E : Config n => MapsOnto (rel E) Fx) :=
        mul_le_mul (hsq.trans hZ2) hprob hPr0 (hE20.trans (hsq.trans hZ2))
    _ = _ := mul_comm _ _

end Modal.S212
