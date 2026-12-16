import Maths.Random.S093Moment

/-!
# S93, part 11: the second moment at a fixed size

`s093_second_moment`: `E[W²] ≤ E[W] (1 + ε₃ + ε_d) + Φ E[W]²`, with
`ε₃ = n 2^{-(2q+1)} h₀^{-(2q+1)}` (the pairs with `R' = R`),
`ε_d = 2 (4q + 3 + n 2^{-(2q+1)}) (2 M W_q) (2 M) h₀^{-(4q+2)}` (near and swapped pairs),
`Φ = s093Phi n q M z` (far pairs).
-/

namespace Modal.Random

open Finset

variable {n : ℕ}

section Ex

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma s093_sum_ind (A : (ι → Bool) → Prop) [DecidablePred A] :
    ∑ x, wt (1 / 2 : ℝ) x * (if A x then (1 : ℝ) else 0) = pr (1 / 2 : ℝ) A := by
  classical
  unfold pr
  exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp_all

omit [DecidableEq ι] in
lemma s093_wt_nonneg (x : ι → Bool) : 0 ≤ wt (1 / 2 : ℝ) x :=
  wt_nonneg (by norm_num) (by norm_num) x

end Ex

open Classical in
lemma s093_ex_W (β : Fin 4 → Bool) (q : ℕ) (I : Finset ℕ) :
    ex (1 / 2 : ℝ) (s093W (n := n) β q I) = ∑ ω ∈ s093Cs n q I, pr (1 / 2 : ℝ) (s093H β ω) := by
  unfold ex s093W
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun ω _ => s093_sum_ind _

/-- The sum over the configurations of all sizes in `I`. -/
lemma s093_sum_Cs (q : ℕ) (I : Finset ℕ) (f : (Fin 4 → Finset (Fin n)) → ℝ) :
    ∑ ω ∈ s093Cs n q I, f ω = ∑ t ∈ I, ∑ ω ∈ s062Cfg n (s093sz q t), f ω := by
  unfold s093Cs
  rw [Finset.sum_biUnion]
  intro t _ t' _ htt
  refine Finset.disjoint_left.2 fun ω h1 h2 => htt ?_
  have a := s093_card h1 3; have b := s093_card h2 3
  simp only [s093sz_three] at a b
  rw [← a, ← b]
where s093sz_three : ∀ q t, s093sz q t 3 = t := fun _ _ => rfl

/-- `E[W] = ∑_{t ∈ I} |Cfg_t| π_t`. -/
lemma s093_ex_W_eq (β : Fin 4 → Bool) (q : ℕ) (I : Finset ℕ) :
    ex (1 / 2 : ℝ) (s093W (n := n) β q I) =
      ∑ t ∈ I, ((s062Cfg n (s093sz q t)).card : ℝ) * s093pi n q t := by
  rw [s093_ex_W, s093_sum_Cs]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_congr rfl fun ω hω => s093_pr_H_eq β hω, Finset.sum_const, nsmul_eq_mul]

section Second

variable (β : Fin 4 → Bool)

/-- **The second moment at a fixed size.** -/
theorem s093_second_moment {q M m₁ : ℕ} {I : Finset ℕ} (hq : 4 ≤ q)
    (hI : ∀ t ∈ I, q ≤ t ∧ t ≤ M) (hqM : q + 1 ≤ M)
    (hm₁ : ∀ c : ℕ, 3 * M < 4 * c → q + 1 - c ≤ m₁)
    (hBn : ((2 * q + 2 + M : ℕ) : ℝ) ^ 2 < n) {z : ℝ} (hz : 1 ≤ z)
    (hWq : (M : ℝ) * (n * (1 / 4 : ℝ) ^ q + (M + 1) * (1 / 2 : ℝ) ^ q) ≤ 1 / 2)
    (hWr : (M : ℝ) * (16 ^ m₁ * (n * (1 / 4 : ℝ) ^ (q + 1) + (M + 1) * (1 / 2 : ℝ) ^ (q + 1)))
      ≤ 1 / 2) :
    ex (1 / 2 : ℝ) (fun x => s093W (n := n) β q I x ^ 2) ≤
      ex (1 / 2 : ℝ) (s093W (n := n) β q I) *
          (1 + n * (1 / 2 : ℝ) ^ (2 * q + 1) / ((1 - (1 / 2 : ℝ) ^ q) ^ 3) ^ (2 * q + 1) +
            2 * ((4 * q + 3 + n * (1 / 2 : ℝ) ^ (2 * q + 1)) *
              ((2 * M * (n * (1 / 4 : ℝ) ^ q + (M + 1) * (1 / 2 : ℝ) ^ q)) * (2 * M))) /
              ((1 - (1 / 2 : ℝ) ^ q) ^ 3) ^ (4 * q + 2)) +
        s093Phi n q M z * ex (1 / 2 : ℝ) (s093W (n := n) β q I) ^ 2 := by
  classical
  set h₀ := (1 - (1 / 2 : ℝ) ^ q) ^ 3 with hh₀
  set EW := ex (1 / 2 : ℝ) (s093W (n := n) β q I) with hEW
  set Wq := n * (1 / 4 : ℝ) ^ q + (M + 1) * (1 / 2 : ℝ) ^ q
  set ε₃ := n * (1 / 2 : ℝ) ^ (2 * q + 1) / h₀ ^ (2 * q + 1)
  set εd := 2 * ((4 * q + 3 + n * (1 / 2 : ℝ) ^ (2 * q + 1)) * ((2 * M * Wq) * (2 * M))) /
    h₀ ^ (4 * q + 2)
  have hq16 : (1 / 2 : ℝ) ^ q ≤ 1 / 16 := by
    calc (1 / 2 : ℝ) ^ q ≤ (1 / 2) ^ 4 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hq
      _ = 1 / 16 := by norm_num
  have hh0 : 0 < h₀ := by
    rw [hh₀]; have : (0 : ℝ) < 1 - (1 / 2) ^ q := by linarith
    positivity
  have hh1 : h₀ ≤ 1 := by
    rw [hh₀]; refine pow_le_one₀ (by linarith) ?_
    have : (0 : ℝ) ≤ (1 / 2) ^ q := by positivity
    linarith
  have hhω : ∀ {t} {ω : Fin 4 → Finset (Fin n)}, ω ∈ s062Cfg n (s093sz q t) → q ≤ t →
      ∀ u, h₀ ≤ s093h ω u := fun hω ht u => s093_h_ge (s093_X_card_ge hω ht) u
  -- the per-configuration bound
  have hper : ∀ t ∈ I, ∀ ω ∈ s062Cfg n (s093sz q t),
      ∑ x, wt (1 / 2 : ℝ) x * ((if s093H β ω x then (1 : ℝ) else 0) * s093W β q I x) ≤
        s093pi n q t * (1 + ε₃ + εd) + s093Phi n q M z * s093pi n q t * EW := by
    intro t ht ω hω
    obtain ⟨htq, htM⟩ := hI t ht
    have hπ := s093pi_nonneg n q t
    -- pointwise
    have hpt : ∀ x, (if s093H β ω x then (1 : ℝ) else 0) * s093W β q I x ≤
        (if s093H β ω x then (1 : ℝ) else 0) +
        ∑ v' ∈ univ.filter (fun v' => v' ∉ s062U ω),
          (if s093H β ω x ∧ s093Anc β v' (ω 1) (ω 2) x then (1 : ℝ) else 0) +
        ∑ ω' ∈ (s093Cs n q I).filter (s093Far M ω),
          (if s093H β ω x ∧ s093H β ω' x then (1 : ℝ) else 0) +
        ((if s093H β ω x then (1 : ℝ) else 0) * s093D β ω q m₁ 1 x +
          (if s093H β ω x then (1 : ℝ) else 0) * s093D β ω q m₁ 2 x) := by
      intro x
      by_cases hH : s093H β ω x
      · have := s093_pointwise β hω I M m₁ hm₁ hH
        simpa [hH] using this
      · have h1 : 0 ≤ s093D β ω q m₁ 1 x := by
          unfold s093D; positivity
        have h2 : 0 ≤ s093D β ω q m₁ 2 x := by
          unfold s093D; positivity
        simp only [hH, false_and, ite_false, zero_mul, Finset.sum_const_zero, add_zero]
        rfl
    have hsum := Finset.sum_le_sum fun x (_ : x ∈ univ) =>
      mul_le_mul_of_nonneg_left (hpt x) (s093_wt_nonneg x)
    refine hsum.trans ?_
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    -- identify the terms
    have t1 : ∑ x, wt (1 / 2 : ℝ) x * (if s093H β ω x then (1 : ℝ) else 0) = s093pi n q t := by
      rw [s093_sum_ind, s093_pr_H_eq β hω]
    have t2 : ∑ x, ∑ v' ∈ univ.filter (fun v' => v' ∉ s062U ω), wt (1 / 2 : ℝ) x *
        (if s093H β ω x ∧ s093Anc β v' (ω 1) (ω 2) x then (1 : ℝ) else 0) ≤ s093pi n q t * ε₃ := by
      rw [Finset.sum_comm]
      simp_rw [s093_sum_ind]
      have hone : ∀ v' ∈ univ.filter (fun v' => v' ∉ s062U ω),
          pr (1 / 2 : ℝ) (fun x => s093H β ω x ∧ s093Anc β v' (ω 1) (ω 2) x) ≤
            s093pi n q t * (1 / 2 : ℝ) ^ (2 * q + 1) / h₀ ^ (2 * q + 1) := by
        intro v' hv'
        have hvS := (mem_filter.1 hv').2
        set AS := (ω 1 ∪ ω 2) ×ˢ ({v'} : Finset (Fin n))
        set c : Fin n × Fin n → Bool := fun i => if i.1 ∈ ω 1 then β 1 else β 2
        have hK : ∀ i ∈ AS, i.1 ∈ ω 1 ∪ ω 2 ∧ i.2 ∉ s093C ω i.1 := by
          intro i hi
          simp only [AS, mem_product, mem_singleton] at hi
          refine ⟨hi.1, fun hC => hvS ?_⟩
          have := s093_C_sub (ω := ω) i.1 hC
          rw [hi.2] at this
          simp only [mem_union] at this
          rcases this with (h | h) | h <;> exact s093_mem_S h
        have hdev := s093_device β hω (ω 1 ∪ ω 2) AS c hK hh0 (hhω hω htq)
        have hcU : (ω 1 ∪ ω 2).card = 2 * q + 1 := by
          rw [card_union_of_disjoint (s093_disj hω (by decide)), s093_card hω, s093_card hω]
          simp [s093sz]; ring
        have hcA : AS.card = 2 * q + 1 := by
          simp only [AS, card_product, card_singleton, mul_one, hcU]
        rw [hcU, hcA] at hdev
        have hmono : pr (1 / 2 : ℝ) (fun x => s093H β ω x ∧ s093Anc β v' (ω 1) (ω 2) x) ≤
            pr (1 / 2 : ℝ) (fun x => s093H β ω x ∧ ∀ i ∈ AS, x i = c i) := by
          refine pr_mono (by norm_num) (by norm_num) fun x ⟨hH, hA1, hA2⟩ => ⟨hH, ?_⟩
          intro i hi
          simp only [AS, mem_product, mem_singleton] at hi
          have e : i = (i.1, v') := Prod.ext rfl hi.2
          rw [e]
          simp only [c]
          by_cases h1 : i.1 ∈ ω 1
          · rw [if_pos h1]; exact hA1 _ h1
          · rw [if_neg h1]; exact hA2 _ ((mem_union.1 hi.1).resolve_left h1)
        rw [le_div_iff₀ (by positivity)]
        exact (mul_le_mul_of_nonneg_right hmono (by positivity)).trans hdev
      calc ∑ v' ∈ univ.filter (fun v' => v' ∉ s062U ω),
            pr (1 / 2 : ℝ) (fun x => s093H β ω x ∧ s093Anc β v' (ω 1) (ω 2) x)
          ≤ ∑ v' ∈ univ.filter (fun v' => v' ∉ s062U ω),
            s093pi n q t * (1 / 2 : ℝ) ^ (2 * q + 1) / h₀ ^ (2 * q + 1) := Finset.sum_le_sum hone
        _ ≤ ∑ _v' : Fin n, s093pi n q t * (1 / 2 : ℝ) ^ (2 * q + 1) / h₀ ^ (2 * q + 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
        _ = s093pi n q t * ε₃ := by
          simp only [ε₃, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have t3 : ∑ x, ∑ ω' ∈ (s093Cs n q I).filter (s093Far M ω), wt (1 / 2 : ℝ) x *
        (if s093H β ω x ∧ s093H β ω' x then (1 : ℝ) else 0) ≤
          s093Phi n q M z * s093pi n q t * EW := by
      rw [Finset.sum_comm]
      simp_rw [s093_sum_ind]
      have e : (s093Cs n q I).filter (s093Far M ω) =
          I.biUnion fun t' => (s062Cfg n (s093sz q t')).filter (s093Far M ω) := by
        unfold s093Cs; rw [Finset.filter_biUnion]
      rw [e, Finset.sum_biUnion]
      · rw [hEW, s093_ex_W_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun t' ht' => ?_
        obtain ⟨ht'q, ht'M⟩ := hI t' ht'
        have := s093_far_sum β hω hq htq ht'q htM ht'M hqM hBn hz
        calc _ ≤ _ := this
          _ = _ := by ring
      · intro t₁ _ t₂ _ htt
        refine Finset.disjoint_left.2 fun ω' h1 h2 => htt ?_
        have a : (ω' 3).card = t₁ := s093_card (mem_filter.1 h1).1 3
        have b : (ω' 3).card = t₂ := s093_card (mem_filter.1 h2).1 3
        rw [← a, ← b]
    -- the device terms
    have hWqt : (M : ℝ) * (n * (1 / 4 : ℝ) ^ q + (t + 1) * (1 / 2 : ℝ) ^ q) ≤ 1 / 2 := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hWq
      have : (t : ℝ) ≤ M := by exact_mod_cast htM
      have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ q := by positivity
      simp only [Wq]; nlinarith
    have hWrt : (M : ℝ) * (16 ^ m₁ * (n * (1 / 4 : ℝ) ^ (q + 1) + (t + 1) *
        (1 / 2 : ℝ) ^ (q + 1))) ≤ 1 / 2 := by
      refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
        (by positivity)) hWr
      have : (t : ℝ) ≤ M := by exact_mod_cast htM
      have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (q + 1) := by positivity
      nlinarith
    have tD : ∀ a b : Fin 4, ((a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)) →
        ∑ x, wt (1 / 2 : ℝ) x * ((if s093H β ω x then (1 : ℝ) else 0) * s093D β ω q m₁ a x) ≤
          s093pi n q t * (εd / 2) := by
      intro a b hab
      have hd := s093_dev_sum β hω hab hqM hh0 hh1 (hhω hω htq) hWqt hWrt (m₁ := m₁)
      have e : ∑ x, wt (1 / 2 : ℝ) x * ((if s093H β ω x then (1 : ℝ) else 0) *
          s093D β ω q m₁ a x) = ∑ R' ∈ s093FR ω q m₁ a,
          ∑ Q' ∈ (powersetCard q (univ : Finset (Fin n))).filter (fun Q' => Disjoint R' Q'),
            ∑ v' ∈ univ.filter (fun v' => v' ∉ R' ∪ Q'),
              pr (1 / 2 : ℝ) (fun x => s093H β ω x ∧ s093N R' Q' x ∧ s093Anc β v' R' Q' x) := by
        unfold s093D
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun R' _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun Q' _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v' _ => ?_
        rw [← s093_sum_ind]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases h1 : s093H β ω x <;> by_cases h2 : s093N R' Q' x ∧ s093Anc β v' R' Q' x <;>
          simp [h1, h2]
      rw [e]
      unfold s093FR at *
      have hpow : 0 < h₀ ^ (4 * q + 2) := by positivity
      rw [← le_div_iff₀ hpow] at hd
      refine hd.trans ?_
      have hWW : (n : ℝ) * (1 / 4 : ℝ) ^ q + (t + 1) * (1 / 2 : ℝ) ^ q ≤ Wq := by
        have : (t : ℝ) ≤ M := by exact_mod_cast htM
        have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ q := by positivity
        simp only [Wq]; nlinarith
      calc s093pi n q t * (4 * q + 3 + n * (1 / 2 : ℝ) ^ (2 * q + 1)) *
            ((2 * M * (n * (1 / 4 : ℝ) ^ q + (t + 1) * (1 / 2 : ℝ) ^ q)) * (2 * M)) /
              h₀ ^ (4 * q + 2)
          ≤ s093pi n q t * (4 * q + 3 + n * (1 / 2 : ℝ) ^ (2 * q + 1)) *
            ((2 * M * Wq) * (2 * M)) / h₀ ^ (4 * q + 2) := by gcongr
        _ = s093pi n q t * (εd / 2) := by simp only [εd]; ring
    have tD1 := tD 1 2 (Or.inl ⟨rfl, rfl⟩)
    have tD2 := tD 2 1 (Or.inr ⟨rfl, rfl⟩)
    rw [t1]
    have : s093pi n q t * (1 + ε₃ + εd) = s093pi n q t + s093pi n q t * ε₃ +
      s093pi n q t * (εd / 2) + s093pi n q t * (εd / 2) := by ring
    linarith
  -- sum over the configurations
  have hsq : ex (1 / 2 : ℝ) (fun x => s093W (n := n) β q I x ^ 2) =
      ∑ ω ∈ s093Cs n q I, ∑ x, wt (1 / 2 : ℝ) x *
        ((if s093H β ω x then (1 : ℝ) else 0) * s093W β q I x) := by
    unfold ex
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.mul_sum, ← Finset.sum_mul]
    simp only [sq]
    rfl
  rw [hsq, s093_sum_Cs]
  have hEWe := s093_ex_W_eq (n := n) β q I
  rw [← hEW] at hEWe
  calc ∑ t ∈ I, ∑ ω ∈ s062Cfg n (s093sz q t), ∑ x, wt (1 / 2 : ℝ) x *
        ((if s093H β ω x then (1 : ℝ) else 0) * s093W β q I x)
      ≤ ∑ t ∈ I, ∑ _ω ∈ s062Cfg n (s093sz q t),
          (s093pi n q t * (1 + ε₃ + εd) + s093Phi n q M z * s093pi n q t * EW) :=
        Finset.sum_le_sum fun t ht => Finset.sum_le_sum fun ω hω => hper t ht ω hω
    _ = EW * (1 + ε₃ + εd) + s093Phi n q M z * EW ^ 2 := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        have e : ∑ t ∈ I, ((s062Cfg n (s093sz q t)).card : ℝ) *
            (s093pi n q t * (1 + ε₃ + εd) + s093Phi n q M z * s093pi n q t * EW) =
            (∑ t ∈ I, ((s062Cfg n (s093sz q t)).card : ℝ) * s093pi n q t) * (1 + ε₃ + εd) +
              s093Phi n q M z * (∑ t ∈ I, ((s062Cfg n (s093sz q t)).card : ℝ) *
                s093pi n q t) * EW := by
          rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun t _ => by ring
        rw [e, ← hEWe]; ring

end Second

end Modal.Random
