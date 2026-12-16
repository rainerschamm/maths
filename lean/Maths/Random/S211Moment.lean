import Maths.Random.S211Pair

/-!
# S211: the counts and the second-moment inequality for a fixed `n`

Fix a set `Q` of `q` points and let `a = n - q`. The triples counted are `(S, x₀, r)` with `S` a
`k`-subset of `Qᶜ` and `x₀ ≠ r` in `Q` (`Zc`). (The book lets `x₀, r` range over all points
outside `S`; restricting them to `Q` and `S` to `Qᶜ` removes the book's overlap cases `r ∈ S'`,
`x₀ ∈ S'`; with `q = 2^k` it changes the counts only by factors `e^{O(1)}`.)

* `ex_Z_eq`: `E[Z] = C(a,k) q (q-1) P`, `P = 2^{-(k²+2k+1)} β^{n-k-1}`;
* `ex_Z2_le`: `E[Z²] ≤ C(a,k) q (q-1) ∑_{i ≤ k} C(k,i) C(a-k,k-i) H(i)`, with
  `H(i) = B₁₁ + (q-1)(B₁₀ + B₀₁) + (q-1)² B₀₀` (`Hh`), `B_{ef}` the pair bound `Bd` of
  `S211Pair.lean` (`e = [x₀ = x₀']`, `f = [r = r']`);
* `s211_fixed`: `P(no point has the type T₃ under one valuation and T₄ under another)
  ≤ R/(1-ε)² - 1`, `R = ∑_i C(k,i) C(a-k,k-i) H(i) / (C(a,k) q (q-1) P²)` (`ratio2`) and `ε` the
  bound of `pr_bad_le` (`epsB2`). As in S207: `P(Z* = 0) ≤ E[Z*²]/E[Z*]² - 1`, `Z* ≤ Z`,
  `E[Z*] ≥ (1-ε) E[Z]`.
-/

namespace Modal.S211

open Modal.Random Modal.S236 Modal.S209 Modal.S207 Finset

variable {n : ℕ}

/-- `P(D_σ)`. -/
noncomputable def P1 (n k : ℕ) : ℝ := (1 / 2) ^ (k ^ 2 + 2 * k + 1) * beta k ^ (n - k - 1)

/-- `H(i)`. -/
noncomputable def Hh (n k q i : ℕ) : ℝ :=
  Bd n k i true true + ((q : ℝ) - 1) * (Bd n k i true false + Bd n k i false true) +
    ((q : ℝ) - 1) ^ 2 * Bd n k i false false

open Classical in
/-- The number of triples with `D`. -/
noncomputable def Zc (Q : Finset (Fin n)) (k : ℕ) (x : St n) : ℝ :=
  ∑ S ∈ Qᶜ.powersetCard k, ∑ x0 ∈ Q, ∑ r ∈ Q.erase x0, if Dev S x0 r x then (1 : ℝ) else 0

lemma P1_pos (n k : ℕ) : 0 < P1 n k := by unfold P1; have := beta_pos k; positivity

/-- The sets meeting a `k`-set `S ⊆ A` in `i` points: a sum over the `k`-subsets of `A`. -/
lemma sum_inter_le' (A S : Finset (Fin n)) (hSA : S ⊆ A) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ S' ∈ A.powersetCard S.card, f (S ∩ S').card ≤
      ∑ i ∈ range (S.card + 1),
        (S.card.choose i : ℝ) * ((A.card - S.card).choose (S.card - i) : ℝ) * f i := by
  classical
  set k := S.card
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun S' => (S ∩ S').card) (t := range (k + 1))
    (fun S' _ => mem_range.2 (Nat.lt_succ_of_le (Finset.card_le_card inter_subset_left)))]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.sum_congr rfl (fun S' hS' => by rw [(mem_filter.1 hS').2]), Finset.sum_const,
    nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hf i)
  have hcard : ((A.powersetCard k).filter fun S' => (S ∩ S').card = i).card ≤
      (S.powersetCard i ×ˢ (A \ S).powersetCard (k - i)).card := by
    refine Finset.card_le_card_of_injOn (fun S' => (S ∩ S', S' \ S)) ?_ ?_
    · intro S' hS'
      rw [mem_coe, mem_filter, mem_powersetCard] at hS'
      rw [mem_coe, mem_product, mem_powersetCard, mem_powersetCard]
      refine ⟨⟨inter_subset_left, hS'.2⟩, ?_, ?_⟩
      · intro u hu
        have := Finset.mem_sdiff.1 hu
        exact Finset.mem_sdiff.2 ⟨hS'.1.1 this.1, this.2⟩
      · show (S' \ S).card = k - i
        have h1 := Finset.card_sdiff_add_card_inter S' S
        have h2 : (S' ∩ S).card = i := by rw [inter_comm]; exact hS'.2
        have h3 := hS'.1.2
        omega
    · intro X _ Y _ h
      simp only [Prod.mk.injEq] at h
      rw [← Finset.sdiff_union_inter X S, ← Finset.sdiff_union_inter Y S, h.2, inter_comm X,
        inter_comm Y, h.1]
  rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
    Finset.card_sdiff_of_subset hSA] at hcard
  exact_mod_cast hcard

/-- `∑_{z ∈ Q} h [y = z] = h 1 + (q - 1) h 0`. -/
lemma sum_decide {Q : Finset (Fin n)} {y : Fin n} (hy : y ∈ Q) (h : Bool → ℝ) :
    ∑ z ∈ Q, h (decide (y = z)) = h true + ((Q.card : ℝ) - 1) * h false := by
  rw [← add_sum_erase Q _ hy]
  simp only [decide_true]
  rw [Finset.sum_congr rfl (g := fun _ => h false) (fun z hz => by
    rw [decide_eq_false (Ne.symm (mem_erase.1 hz).1)]), Finset.sum_const, card_erase_of_mem hy,
    nsmul_eq_mul]
  have : 1 ≤ Q.card := card_pos.2 ⟨y, hy⟩
  push_cast [this]
  ring

lemma Hh_nonneg (n k i : ℕ) {q : ℕ} (hq : 1 ≤ q) : 0 ≤ Hh n k q i := by
  unfold Hh
  have : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have := Bd_nonneg n k i true true
  have := Bd_nonneg n k i true false
  have := Bd_nonneg n k i false true
  have := Bd_nonneg n k i false false
  have : (0 : ℝ) ≤ q - 1 := by linarith
  positivity

section counts

variable {Q : Finset (Fin n)}

lemma mem_triple {S : Finset (Fin n)} {x0 r : Fin n} (hS : S ∈ Qᶜ.powersetCard k)
    (hx0 : x0 ∈ Q) (hr : r ∈ Q.erase x0) :
    S.card = k ∧ x0 ∉ S ∧ r ∉ S ∧ x0 ≠ r := by
  obtain ⟨hSQ, hSk⟩ := mem_powersetCard.1 hS
  obtain ⟨hrx, hrQ⟩ := mem_erase.1 hr
  exact ⟨hSk, fun h => mem_compl.1 (hSQ h) hx0, fun h => mem_compl.1 (hSQ h) hrQ, Ne.symm hrx⟩

/-- `E[Z] = C(a,k) q (q-1) P`. -/
theorem ex_Z_eq (k : ℕ) (hkn : k + 1 ≤ n) :
    ex (1 / 2) (Zc Q k) = Qᶜ.card.choose k * Q.card * ((Q.card : ℝ) - 1) * P1 n k := by
  classical
  unfold Zc
  rw [s055_ex_sum]
  have hS : ∀ S ∈ Qᶜ.powersetCard k, ex (1 / 2) (fun x => ∑ x0 ∈ Q, ∑ r ∈ Q.erase x0,
      if Dev S x0 r x then (1 : ℝ) else 0) = Q.card * ((Q.card : ℝ) - 1) * P1 n k := by
    intro S hS
    rw [s055_ex_sum]
    have hx : ∀ x0 ∈ Q, ex (1 / 2) (fun x => ∑ r ∈ Q.erase x0,
        if Dev S x0 r x then (1 : ℝ) else 0) = ((Q.card : ℝ) - 1) * P1 n k := by
      intro x0 hx0
      rw [s055_ex_sum, Finset.sum_congr rfl (g := fun _ => P1 n k) (fun r hr => by
        obtain ⟨hSk, hx0S, hrS, -⟩ := mem_triple hS hx0 hr
        rw [s055_ex_ind, pr_Dev hx0S hrS, card_insert_compl hrS, hSk, P1]),
        Finset.sum_const, card_erase_of_mem hx0, nsmul_eq_mul]
      have : 1 ≤ Q.card := card_pos.2 ⟨x0, hx0⟩
      push_cast [this]; ring
    rw [Finset.sum_congr rfl hx, Finset.sum_const, nsmul_eq_mul]; ring
  rw [Finset.sum_congr rfl hS, Finset.sum_const, card_powersetCard, nsmul_eq_mul]
  ring

/-- `E[Z²] ≤ C(a,k) q (q-1) ∑_i C(k,i) C(a-k,k-i) H(i)`. -/
theorem ex_Z2_le (k : ℕ) (hq : 1 ≤ Q.card) :
    ex (1 / 2) (fun x => Zc Q k x ^ 2) ≤
      Qᶜ.card.choose k * Q.card * ((Q.card : ℝ) - 1) * ∑ i ∈ range (k + 1),
        (k.choose i : ℝ) * ((Qᶜ.card - k).choose (k - i) : ℝ) * Hh n k Q.card i := by
  classical
  set 𝒮 := Qᶜ.powersetCard k
  have hsq : ∀ x, Zc Q k x ^ 2 = ∑ S ∈ 𝒮, ∑ x0 ∈ Q, ∑ r ∈ Q.erase x0,
      ∑ S' ∈ 𝒮, ∑ x0' ∈ Q, ∑ r' ∈ Q.erase x0',
        if (Dev S x0 r x ∧ Dev S' x0' r' x) then (1 : ℝ) else 0 := by
    intro x
    unfold Zc
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x0 _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x0' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r' _ => ?_
    by_cases h1 : Dev S x0 r x <;> by_cases h2 : Dev S' x0' r' x <;> simp [h1, h2]
  simp only [hsq]
  set Sig := ∑ i ∈ range (k + 1),
    (k.choose i : ℝ) * ((Qᶜ.card - k).choose (k - i) : ℝ) * Hh n k Q.card i
  -- one triple
  have hone : ∀ S ∈ 𝒮, ∀ x0 ∈ Q, ∀ r ∈ Q.erase x0,
      ex (1 / 2) (fun x => ∑ S' ∈ 𝒮, ∑ x0' ∈ Q, ∑ r' ∈ Q.erase x0',
        if (Dev S x0 r x ∧ Dev S' x0' r' x) then (1 : ℝ) else 0) ≤ Sig := by
    intro S hS x0 hx0 r hr
    obtain ⟨hSk, hx0S, hrS, hxr⟩ := mem_triple hS hx0 hr
    have hSQ : S ⊆ Qᶜ := (mem_powersetCard.1 hS).1
    rw [s055_ex_sum]
    have h1 : ∀ S' ∈ 𝒮, ex (1 / 2) (fun x => ∑ x0' ∈ Q, ∑ r' ∈ Q.erase x0',
        if (Dev S x0 r x ∧ Dev S' x0' r' x) then (1 : ℝ) else 0) ≤
        Hh n k Q.card (S ∩ S').card := by
      intro S' hS'
      have hS'Q : S' ⊆ Qᶜ := (mem_powersetCard.1 hS').1
      have hnot : ∀ y ∈ Q, y ∉ S ∪ S' := fun y hy h => by
        rcases mem_union.1 h with h | h
        · exact mem_compl.1 (hSQ h) hy
        · exact mem_compl.1 (hS'Q h) hy
      rw [s055_ex_sum]
      calc ∑ x0' ∈ Q, ex (1 / 2) (fun x => ∑ r' ∈ Q.erase x0',
            if (Dev S x0 r x ∧ Dev S' x0' r' x) then (1 : ℝ) else 0)
          ≤ ∑ x0' ∈ Q, ∑ r' ∈ Q, Bd n k (S ∩ S').card (decide (x0 = x0'))
              (decide (r = r')) := by
            refine Finset.sum_le_sum fun x0' hx0' => ?_
            rw [s055_ex_sum]
            refine (Finset.sum_le_sum fun r' hr' => ?_).trans
              (Finset.sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
                fun _ _ _ => Bd_nonneg _ _ _ _ _)
            obtain ⟨hS'k, -, -, hxr'⟩ := mem_triple hS' hx0' hr'
            rw [s055_ex_ind, ← hSk]
            exact pr_pair_le (hnot x0 hx0) (hnot r (mem_erase.1 hr).2) (hnot x0' hx0')
              (hnot r' (mem_erase.1 hr').2) hxr hxr' (by rw [hS'k, hSk])
        _ = Hh n k Q.card (S ∩ S').card := by
            rw [Finset.sum_comm' (t' := Q) (s' := fun _ => Q) (by tauto)]
            rw [Finset.sum_congr rfl fun r' _ => sum_decide hx0
              (fun e => Bd n k (S ∩ S').card e (decide (r = r')))]
            rw [Finset.sum_add_distrib, ← Finset.mul_sum,
              sum_decide (mem_erase.1 hr).2 (fun f => Bd n k (S ∩ S').card true f),
              sum_decide (mem_erase.1 hr).2 (fun f => Bd n k (S ∩ S').card false f), Hh]
            ring
    refine (Finset.sum_le_sum h1).trans ?_
    have := sum_inter_le' Qᶜ S hSQ (fun i => Hh n k Q.card i) (fun i => Hh_nonneg n k i hq)
    rw [hSk] at this
    exact this
  rw [s055_ex_sum]
  calc ∑ S ∈ 𝒮, ex (1 / 2) (fun x => ∑ x0 ∈ Q, ∑ r ∈ Q.erase x0, ∑ S' ∈ 𝒮, ∑ x0' ∈ Q,
        ∑ r' ∈ Q.erase x0', if (Dev S x0 r x ∧ Dev S' x0' r' x) then (1 : ℝ) else 0)
      ≤ ∑ _S ∈ 𝒮, ∑ _x0 ∈ Q, ∑ _r ∈ Q.erase _x0, Sig := by
        refine Finset.sum_le_sum fun S hS => ?_
        rw [s055_ex_sum]
        refine Finset.sum_le_sum fun x0 hx0 => ?_
        rw [s055_ex_sum]
        exact Finset.sum_le_sum fun r hr => hone S hS x0 hx0 r hr
    _ = _ := by
        rw [Finset.sum_const, card_powersetCard, nsmul_eq_mul]
        rw [Finset.sum_congr rfl (g := fun _ => ((Q.card : ℝ) - 1) * Sig) (fun x0 hx0 => by
          rw [Finset.sum_const, card_erase_of_mem hx0, nsmul_eq_mul]
          push_cast [hq]; ring), Finset.sum_const, nsmul_eq_mul]
        ring

end counts

/-! ## The second-moment inequality -/

/-- Realising `T₃` and `T₄` at one point (of the frame of a state). -/
def RealisesT34 (x : St n) : Prop :=
  ∃ w, (∃ V : ℕ → Set (Fin n), tp3 (Rx x) V w = typeT3) ∧
    ∃ V : ℕ → Set (Fin n), tp3 (Rx x) V w = typeT4

/-- `ε` of `pr_bad_le`, with `|S| = k`. -/
noncomputable def epsB2 (n k m M : ℕ) : ℝ :=
  ((n - k - 2 : ℕ) * piB k) / ((n - k - 2 : ℕ) * piB k - m) ^ 2 + n * (1 / 2) ^ m +
    n * (1 / 2) ^ ((n - k - 1) - M) + k * (1 / 2) ^ (n - k - 1) +
    (1 / (2 * beta k)) ^ (n - k - 1) + piB k

/-- The bound for `E[Z²]/E[Z]²`. -/
noncomputable def ratio2 (n k q a : ℕ) : ℝ :=
  (∑ i ∈ range (k + 1), (k.choose i : ℝ) * ((a - k).choose (k - i) : ℝ) * Hh n k q i) /
    (a.choose k * q * ((q : ℝ) - 1) * P1 n k ^ 2)

open Classical in
/-- **The second moment for a fixed `n`.** -/
theorem s211_fixed (Q : Finset (Fin n)) (k m M : ℕ) (hq : 2 ≤ Q.card) (hka : k ≤ Qᶜ.card)
    (hkn : k + 2 ≤ n)
    (hm : (m : ℝ) < (n - k - 2 : ℕ) * piB k) (hM : 2 * ((n - k - 2 : ℕ) * piB k) - m ≤ M)
    (hε : epsB2 n k m M < 1) :
    pr (1 / 2) (fun x : St n => ¬ RealisesT34 x) ≤
      ratio2 n k Q.card Qᶜ.card / (1 - epsB2 n k m M) ^ 2 - 1 := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set ε := epsB2 n k m M with hεdef
  set 𝒮 := Qᶜ.powersetCard k
  have hPpos := P1_pos n k
  have hch : (0 : ℝ) < Qᶜ.card.choose k := by exact_mod_cast Nat.choose_pos hka
  have hq2 : (2 : ℝ) ≤ Q.card := by exact_mod_cast hq
  -- the good count `W ≤ Z`
  let W : St n → ℝ := fun x => ∑ S ∈ 𝒮, ∑ x0 ∈ Q, ∑ r ∈ Q.erase x0,
    if (Dev S x0 r x ∧ Gev S x0 r x) then (1 : ℝ) else 0
  have hW0 : ∀ x, 0 ≤ W x := fun x => Finset.sum_nonneg fun S _ => Finset.sum_nonneg
    fun x0 _ => Finset.sum_nonneg fun r _ => by split_ifs <;> norm_num
  have hWZ : ∀ x, W x ≤ Zc Q k x := fun x => Finset.sum_le_sum fun S _ =>
    Finset.sum_le_sum fun x0 _ => Finset.sum_le_sum fun r _ => by
      by_cases h1 : Dev S x0 r x <;> by_cases h2 : Gev S x0 r x <;> simp [h1, h2]
  -- `E[W] ≥ (1 - ε) E[Z]`
  have hbad : ∀ S ∈ 𝒮, ∀ x0 ∈ Q, ∀ r ∈ Q.erase x0,
      (1 - ε) * pr (1 / 2) (Dev S x0 r) ≤
        pr (1 / 2) (fun x => Dev S x0 r x ∧ Gev S x0 r x) := by
    intro S hS x0 hx0 r hr
    obtain ⟨hSk, hx0S, hrS, hxr⟩ := mem_triple hS hx0 hr
    have hc2 : (insert x0 (insert r S))ᶜ.card = n - k - 2 := by
      rw [card_compl, Fintype.card_fin, card_insert_of_notMem (by simp [hxr, hx0S]),
        card_insert_of_notMem hrS, hSk]; omega
    have hc1 : (insert r S)ᶜ.card = n - k - 1 := by rw [card_insert_compl hrS, hSk]
    have hb := pr_bad_le hx0S hrS hxr m M (by rw [hc2, hSk]; exact hm)
      (by rw [hc2, hSk]; exact hM)
    rw [hc2, hc1, hSk] at hb
    have h1 := pr_and_add_or (p := (1 / 2 : ℝ)) (fun x => Dev S x0 r x ∧ Gev S x0 r x)
      (fun x => Dev S x0 r x ∧ ¬ Gev S x0 r x)
    have h2 : pr (1 / 2) (fun x => (Dev S x0 r x ∧ Gev S x0 r x) ∧
        Dev S x0 r x ∧ ¬ Gev S x0 r x) = 0 := (pr_congr fun x => by tauto).trans pr_false
    have h3 : pr (1 / 2) (fun x => (Dev S x0 r x ∧ Gev S x0 r x) ∨
        Dev S x0 r x ∧ ¬ Gev S x0 r x) = pr (1 / 2) (Dev S x0 r) := pr_congr fun x => by tauto
    have : ε = ((n - k - 2 : ℕ) * piB k) / ((n - k - 2 : ℕ) * piB k - m) ^ 2 +
        n * (1 / 2) ^ m + n * (1 / 2) ^ ((n - k - 1) - M) + k * (1 / 2) ^ (n - k - 1) +
        (1 / (2 * beta k)) ^ (n - k - 1) + piB k := rfl
    rw [← this] at hb
    nlinarith
  have hEZ := ex_Z_eq (Q := Q) k (by omega)
  have hEW : (1 - ε) * ex (1 / 2) (Zc Q k) ≤ ex (1 / 2) W := by
    have e1 : ex (1 / 2) W = ∑ S ∈ 𝒮, ∑ x0 ∈ Q, ∑ r ∈ Q.erase x0,
        pr (1 / 2) (fun x => Dev S x0 r x ∧ Gev S x0 r x) := by
      simp only [W]
      rw [s055_ex_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [s055_ex_sum]
      refine Finset.sum_congr rfl fun x0 _ => ?_
      rw [s055_ex_sum]
      exact Finset.sum_congr rfl fun r _ => s055_ex_ind _
    have e2 : ex (1 / 2) (Zc Q k) = ∑ S ∈ 𝒮, ∑ x0 ∈ Q, ∑ r ∈ Q.erase x0,
        pr (1 / 2) (Dev S x0 r) := by
      unfold Zc
      rw [s055_ex_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [s055_ex_sum]
      refine Finset.sum_congr rfl fun x0 _ => ?_
      rw [s055_ex_sum]
      exact Finset.sum_congr rfl fun r _ => s055_ex_ind _
    rw [e1, e2, Finset.mul_sum]
    refine Finset.sum_le_sum fun S hS => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x0 hx0 => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun r hr => hbad S hS x0 hx0 r hr
  have h1ε : 0 < 1 - ε := by linarith
  have hEZpos : 0 < ex (1 / 2) (Zc Q k) := by
    rw [hEZ]
    have : (0 : ℝ) < (Q.card : ℝ) - 1 := by linarith
    positivity
  have hEWpos : 0 < ex (1 / 2) W := lt_of_lt_of_le (mul_pos h1ε hEZpos) hEW
  have hmain := pr_eq_zero_le hp hp1 W hEWpos
  have hsub : pr (1 / 2) (fun x : St n => ¬ RealisesT34 x) ≤ pr (1 / 2) (fun x => W x = 0) := by
    refine pr_mono hp hp1 fun x hx => ?_
    refine le_antisymm ?_ (hW0 x)
    refine Finset.sum_nonpos fun S hS => Finset.sum_nonpos fun x0 hx0 =>
      Finset.sum_nonpos fun r hr => ?_
    split_ifs with h
    · obtain ⟨-, hx0S, hrS, hxr⟩ := mem_triple hS hx0 hr
      have := lemma1 hx0S hrS hxr h.1 h.2
      exact absurd ⟨x0, ⟨_, this.1⟩, ⟨_, this.2⟩⟩ hx
    · exact le_refl 0
  have hW2 : ex (1 / 2) (fun x => W x ^ 2) ≤ ex (1 / 2) (fun x => Zc Q k x ^ 2) :=
    s055_ex_mono hp hp1 fun x => pow_le_pow_left₀ (hW0 x) (hWZ x) 2
  have hZ2 := ex_Z2_le (Q := Q) k (by omega)
  have hnum0 : 0 ≤ ex (1 / 2) (fun x => W x ^ 2) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (wt_nonneg hp hp1 x) (sq_nonneg _)
  have hden : ((1 - ε) * ex (1 / 2) (Zc Q k)) ^ 2 ≤ ex (1 / 2) W ^ 2 :=
    pow_le_pow_left₀ (by positivity) hEW 2
  have hq1 : (0 : ℝ) < (Q.card : ℝ) - 1 := by linarith
  have hratio : ex (1 / 2) (fun x => W x ^ 2) / ex (1 / 2) W ^ 2 ≤
      ratio2 n k Q.card Qᶜ.card / (1 - ε) ^ 2 := by
    calc ex (1 / 2) (fun x => W x ^ 2) / ex (1 / 2) W ^ 2
        ≤ ex (1 / 2) (fun x => Zc Q k x ^ 2) / ((1 - ε) * ex (1 / 2) (Zc Q k)) ^ 2 :=
          div_le_div₀ (hnum0.trans hW2) hW2 (by positivity) hden
      _ ≤ (Qᶜ.card.choose k * Q.card * ((Q.card : ℝ) - 1) * ∑ i ∈ range (k + 1),
            (k.choose i : ℝ) * ((Qᶜ.card - k).choose (k - i) : ℝ) * Hh n k Q.card i) /
            ((1 - ε) * ex (1 / 2) (Zc Q k)) ^ 2 :=
          div_le_div_of_nonneg_right hZ2 (by positivity)
      _ = ratio2 n k Q.card Qᶜ.card / (1 - ε) ^ 2 := by
          rw [hEZ, ratio2]
          field_simp
  linarith [hsub, hmain, hratio]

end Modal.S211
