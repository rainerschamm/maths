import Maths.Random.S059F62

/-!
# S062, part 1: determined configurations, the combinatorial tools

A *configuration* is a tuple `ω : Fin m → Finset (Fin n)` of pairwise disjoint sets of given
sizes `s a` (`s062Cfg n s`); `U ω` is their union. The requirements of a point `v` outside the
configuration are given by `rq : Fin R → Fin m × Bool`: requirement `r` asks for an arrow from
`v` into `ω (rq r).1` (if `(rq r).2`) or from `ω (rq r).1` to `v` (otherwise).

Here: the sums over configurations by the elementary symmetric bound (`s062_sum_cfg_le`), a
lower bound for the number of configurations (`s062_card_cfg_ge`), and the count of `k`-sets
meeting a given one in `i` points with weights (`s062_sum_meet_le`).
-/

namespace Modal.Random

open Finset Modal.S045

variable {n m R : ℕ}

/-- The configurations with sizes `s`: pairwise disjoint tuples of sets. -/
def s062Cfg (n : ℕ) {m : ℕ} (s : Fin m → ℕ) : Finset (Fin m → Finset (Fin n)) :=
  (Fintype.piFinset fun a => powersetCard (s a) (univ : Finset (Fin n))).filter
    fun ω => ∀ a b, a ≠ b → Disjoint (ω a) (ω b)

/-- The union of a configuration. -/
def s062U (ω : Fin m → Finset (Fin n)) : Finset (Fin n) := univ.biUnion ω

lemma s062_mem_cfg {s : Fin m → ℕ} {ω : Fin m → Finset (Fin n)} :
    ω ∈ s062Cfg n s ↔ (∀ a, (ω a).card = s a) ∧ ∀ a b, a ≠ b → Disjoint (ω a) (ω b) := by
  simp [s062Cfg, Fintype.mem_piFinset, mem_powersetCard]

lemma s062_mem_U {ω : Fin m → Finset (Fin n)} {u : Fin n} : u ∈ s062U ω ↔ ∃ a, u ∈ ω a := by
  simp [s062U]

lemma s062_sub_U (ω : Fin m → Finset (Fin n)) (a : Fin m) : ω a ⊆ s062U ω :=
  fun v hv => s062_mem_U.2 ⟨a, hv⟩

lemma s062_card_U {s : Fin m → ℕ} {ω : Fin m → Finset (Fin n)} (hω : ω ∈ s062Cfg n s) :
    (s062U ω).card = ∑ a, s a := by
  obtain ⟨hc, hd⟩ := s062_mem_cfg.1 hω
  rw [s062U, card_biUnion fun a _ b _ hab => hd a b hab]
  exact Finset.sum_congr rfl fun a _ => hc a

/-- `|V ∩ U(ω)| = ∑_a |V ∩ ω a|`. -/
lemma s062_card_inter_U {s : Fin m → ℕ} {ω : Fin m → Finset (Fin n)} (hω : ω ∈ s062Cfg n s)
    (V : Finset (Fin n)) : (V ∩ s062U ω).card = ∑ a, (V ∩ ω a).card := by
  obtain ⟨-, hd⟩ := s062_mem_cfg.1 hω
  have e : V ∩ s062U ω = univ.biUnion fun a => V ∩ ω a := by
    ext v; simp [s062U]
  rw [e, card_biUnion fun a _ b _ hab =>
    (hd a b hab).mono inter_subset_right inter_subset_right]

/-- `θ^{|V ∩ U(ω)|}` as a product over the points of `ω`. -/
lemma s062_pow_inter {s : Fin m → ℕ} {ω : Fin m → Finset (Fin n)} (hω : ω ∈ s062Cfg n s)
    (V : Finset (Fin n)) (θ : ℝ) :
    θ ^ (V ∩ s062U ω).card = ∏ a, ∏ v ∈ ω a, (if v ∈ V then θ else 1) := by
  rw [s062_card_inter_U hω, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
    Finset.filter_mem_eq_inter, Finset.inter_comm]

/-- **The sum over configurations** by the elementary symmetric bound. -/
theorem s062_sum_cfg_le (s : Fin m → ℕ) (z : Fin n → ℝ) (hz : ∀ v, 0 ≤ z v) :
    ∑ ω ∈ s062Cfg n s, ∏ a, ∏ v ∈ ω a, z v ≤
      ∏ a, (∑ v, z v) ^ s a / (s a).factorial := by
  classical
  calc ∑ ω ∈ s062Cfg n s, ∏ a, ∏ v ∈ ω a, z v
      ≤ ∑ ω ∈ Fintype.piFinset (fun a => powersetCard (s a) (univ : Finset (Fin n))),
          ∏ a, ∏ v ∈ ω a, z v :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun ω _ _ =>
          Finset.prod_nonneg fun a _ => Finset.prod_nonneg fun v _ => hz v
    _ = ∏ a, ∑ X ∈ powersetCard (s a) (univ : Finset (Fin n)), ∏ v ∈ X, z v :=
        (Finset.prod_univ_sum (fun a => powersetCard (s a) (univ : Finset (Fin n)))
          (fun _ X => ∏ v ∈ X, z v)).symm
    _ ≤ ∏ a, (∑ v, z v) ^ s a / (s a).factorial :=
        Finset.prod_le_prod₀ (fun a _ => Finset.sum_nonneg fun X _ =>
          Finset.prod_nonneg fun v _ => hz v) fun a _ => esymm_le z hz univ (s a)

/-- The number of `s`-sets containing a given point. -/
lemma s062_card_mem (v : Fin n) {s : ℕ} (hs : 1 ≤ s) :
    (((powersetCard s (univ : Finset (Fin n))).filter fun X => v ∈ X).card : ℝ) * n =
      s * (n.choose s : ℝ) := by
  classical
  have e : ((powersetCard s (univ : Finset (Fin n))).filter fun X => v ∈ X) =
      (powersetCard s (univ : Finset (Fin n))).filter fun X => {v} ⊆ X := by
    simp
  rw [e, card_filter_powersetCard_subset {v} univ s (subset_univ _) (by simpa using hs)]
  simp only [card_singleton, card_univ, Fintype.card_fin]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; exact v.elim0
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  have := Nat.add_one_mul_choose_eq n' s'
  simp only [Nat.add_sub_cancel]
  push_cast
  have h : ((n' + 1 : ℕ) : ℝ) * (n'.choose s' : ℝ) = ((n' + 1).choose (s' + 1) : ℝ) * (s' + 1) := by
    exact_mod_cast this
  push_cast at h
  linarith

/-- **The number of configurations** is at least `∏ C(n, s_a) (1 - t²/n)`. -/
theorem s062_card_cfg_ge (s : Fin m → ℕ) (hn : 1 ≤ n) :
    (∏ a, (n.choose (s a) : ℝ)) * (1 - (∑ a, (s a : ℝ)) ^ 2 / n) ≤ ((s062Cfg n s).card : ℝ) := by
  set P := Fintype.piFinset fun a => powersetCard (s a) (univ : Finset (Fin n)) with hP
  have hPc : (P.card : ℝ) = ∏ a, (n.choose (s a) : ℝ) := by
    rw [hP, Fintype.card_piFinset]; push_cast
    exact Finset.prod_congr rfl fun a _ => by rw [card_powersetCard, card_univ, Fintype.card_fin]
  -- the bad tuples
  have hbad : ∀ ω ∈ P, ω ∉ s062Cfg n s →
      (1 : ℝ) ≤ ∑ ab ∈ (univ : Finset (Fin m × Fin m)).filter (fun ab => ab.1 ≠ ab.2),
        ∑ v : Fin n, (if v ∈ ω ab.1 ∧ v ∈ ω ab.2 then (1 : ℝ) else 0) := by
    intro ω hω hn'
    have hc : ∀ a, (ω a).card = s a := fun a => by
      have := Fintype.mem_piFinset.1 hω a
      exact (mem_powersetCard.1 this).2
    have hnd : ¬ ∀ a b, a ≠ b → Disjoint (ω a) (ω b) := fun h => hn' (s062_mem_cfg.2 ⟨hc, h⟩)
    push Not at hnd
    obtain ⟨a, b, hab, hd⟩ := hnd
    rw [Finset.not_disjoint_iff] at hd
    obtain ⟨v, hva, hvb⟩ := hd
    have h1 : (1 : ℝ) ≤ ∑ v : Fin n, (if v ∈ ω a ∧ v ∈ ω b then (1 : ℝ) else 0) := by
      calc (1 : ℝ) = if v ∈ ω a ∧ v ∈ ω b then (1 : ℝ) else 0 := by simp [hva, hvb]
        _ ≤ _ := Finset.single_le_sum (f := fun v : Fin n =>
              if v ∈ ω a ∧ v ∈ ω b then (1 : ℝ) else 0) (fun _ _ => by positivity) (mem_univ v)
    have hmem : (a, b) ∈ (univ : Finset (Fin m × Fin m)).filter (fun ab => ab.1 ≠ ab.2) := by
      simp [hab]
    have h2 := Finset.single_le_sum (f := fun ab : Fin m × Fin m =>
      ∑ v : Fin n, (if v ∈ ω ab.1 ∧ v ∈ ω ab.2 then (1 : ℝ) else 0))
      (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) hmem
    exact h1.trans h2
  -- the count of tuples with `v ∈ ω a ∩ ω b`
  have hcount : ∀ a b : Fin m, a ≠ b → ∀ v : Fin n,
      ∑ ω ∈ P, (if v ∈ ω a ∧ v ∈ ω b then (1 : ℝ) else 0) =
        (∏ c, (n.choose (s c) : ℝ)) * ((s a : ℝ) / n) * ((s b : ℝ) / n) := by
    intro a b hab v
    have e : ∀ ω : Fin m → Finset (Fin n), (if v ∈ ω a ∧ v ∈ ω b then (1 : ℝ) else 0) =
        ∏ c, (if c = a ∨ c = b then (if v ∈ ω c then (1 : ℝ) else 0) else 1) := by
      intro ω
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
      have hf : (univ.filter fun c : Fin m => c = a ∨ c = b) = {a, b} := by
        ext c; simp
      rw [hf, Finset.prod_pair hab]
      by_cases h1 : v ∈ ω a <;> by_cases h2 : v ∈ ω b <;> simp [h1, h2]
    simp_rw [e]
    rw [hP, ← Finset.prod_univ_sum (fun c => powersetCard (s c) (univ : Finset (Fin n)))
      (fun c X => if c = a ∨ c = b then (if v ∈ X then (1 : ℝ) else 0) else 1)]
    have hval : ∀ c, ∑ X ∈ powersetCard (s c) (univ : Finset (Fin n)),
        (if c = a ∨ c = b then (if v ∈ X then (1 : ℝ) else 0) else 1) =
          (n.choose (s c) : ℝ) * (if c = a ∨ c = b then (s c : ℝ) / n else 1) := by
      intro c
      by_cases hc : c = a ∨ c = b
      · simp only [hc, ite_true]
        rw [Finset.sum_boole]
        rcases Nat.eq_zero_or_pos (s c) with h0 | h0
        · rw [h0]; simp
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        have := s062_card_mem v (s := s c) h0
        field_simp
        linarith
      · simp only [hc, ite_false, Finset.sum_const, card_powersetCard, card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [Finset.prod_congr rfl fun c _ => hval c, Finset.prod_mul_distrib, Finset.prod_ite,
      Finset.prod_const_one, mul_one]
    have hf : (univ.filter fun c : Fin m => c = a ∨ c = b) = {a, b} := by ext c; simp
    rw [hf, Finset.prod_pair hab]; ring
  -- assemble
  have hsplit : (P.card : ℝ) =
      ((s062Cfg n s).card : ℝ) + ((P.filter fun ω => ω ∉ s062Cfg n s).card : ℝ) := by
    have h := Finset.card_filter_add_card_filter_not (s := P) (fun ω => ω ∈ s062Cfg n s)
    have e : P.filter (fun ω => ω ∈ s062Cfg n s) = s062Cfg n s := by
      ext ω; simp only [mem_filter, s062Cfg, hP]; tauto
    rw [e] at h; exact_mod_cast h.symm
  have hbadsum : ((P.filter fun ω => ω ∉ s062Cfg n s).card : ℝ) ≤
      (∏ a, (n.choose (s a) : ℝ)) * ((∑ a, (s a : ℝ)) ^ 2 / n) := by
    calc ((P.filter fun ω => ω ∉ s062Cfg n s).card : ℝ)
        = ∑ ω ∈ P.filter (fun ω => ω ∉ s062Cfg n s), (1 : ℝ) := by simp
      _ ≤ ∑ ω ∈ P.filter (fun ω => ω ∉ s062Cfg n s),
            ∑ ab ∈ (univ : Finset (Fin m × Fin m)).filter (fun ab => ab.1 ≠ ab.2),
              ∑ v : Fin n, (if v ∈ ω ab.1 ∧ v ∈ ω ab.2 then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun ω hω => hbad ω (mem_filter.1 hω).1 (mem_filter.1 hω).2
      _ ≤ ∑ ω ∈ P, ∑ ab ∈ (univ : Finset (Fin m × Fin m)).filter (fun ab => ab.1 ≠ ab.2),
              ∑ v : Fin n, (if v ∈ ω ab.1 ∧ v ∈ ω ab.2 then (1 : ℝ) else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
      _ = ∑ ab ∈ (univ : Finset (Fin m × Fin m)).filter (fun ab => ab.1 ≠ ab.2), ∑ v : Fin n,
            ∑ ω ∈ P, (if v ∈ ω ab.1 ∧ v ∈ ω ab.2 then (1 : ℝ) else 0) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun ab _ => Finset.sum_comm
      _ = ∑ ab ∈ (univ : Finset (Fin m × Fin m)).filter (fun ab => ab.1 ≠ ab.2),
            (n : ℝ) * ((∏ c, (n.choose (s c) : ℝ)) * ((s ab.1 : ℝ) / n) * ((s ab.2 : ℝ) / n)) := by
          refine Finset.sum_congr rfl fun ab hab => ?_
          rw [Finset.sum_congr rfl fun v _ => hcount ab.1 ab.2 (mem_filter.1 hab).2 v]
          simp
      _ ≤ ∑ ab : Fin m × Fin m,
            (n : ℝ) * ((∏ c, (n.choose (s c) : ℝ)) * ((s ab.1 : ℝ) / n) * ((s ab.2 : ℝ) / n)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by
            positivity
      _ = (∏ a, (n.choose (s a) : ℝ)) * ((∑ a, (s a : ℝ)) ^ 2 / n) := by
          have hn0 : (n : ℝ) ≠ 0 := by positivity
          have e1 : ∀ ab : Fin m × Fin m, (n : ℝ) * ((∏ c, (n.choose (s c) : ℝ)) *
              ((s ab.1 : ℝ) / n) * ((s ab.2 : ℝ) / n)) =
              ((∏ c, (n.choose (s c) : ℝ)) / n) * ((s ab.1 : ℝ) * s ab.2) := by
            intro ab; field_simp
          rw [Finset.sum_congr rfl fun ab _ => e1 ab, ← Finset.mul_sum, Fintype.sum_prod_type]
          dsimp only
          rw [sq, Finset.sum_mul_sum]
          ring
  rw [← hPc] at hbadsum ⊢
  linarith

/-- **`k`-sets meeting `S` in `i` points, with weights on the new points.** -/
theorem s062_sum_meet_le {k i : ℕ} (S : Finset (Fin n)) (hS : S.card = k) (w : Fin n → ℝ)
    (hw : ∀ v, 0 ≤ w v) :
    ∑ S' ∈ (powersetCard k (univ : Finset (Fin n))).filter (fun S' => (S ∩ S').card = i),
        ∏ v ∈ S' \ S, w v ≤
      (k.choose i : ℝ) * ((∑ v ∈ univ \ S, w v) ^ (k - i) / (k - i).factorial) := by
  classical
  set T := (powersetCard k (univ : Finset (Fin n))).filter (fun S' => (S ∩ S').card = i)
  have hmaps : ∀ S' ∈ T,
      (S ∩ S', S' \ S) ∈ powersetCard i S ×ˢ powersetCard (k - i) (univ \ S) := by
    intro S' hS'
    simp only [T, mem_filter, mem_powersetCard] at hS'
    simp only [mem_product, mem_powersetCard]
    refine ⟨⟨inter_subset_left, hS'.2⟩, ⟨sdiff_subset_sdiff (subset_univ _) le_rfl, ?_⟩⟩
    have := card_sdiff_add_card_inter S' S
    rw [inter_comm] at this; omega
  have hinj : Set.InjOn (fun S' : Finset (Fin n) => (S ∩ S', S' \ S)) ↑T := by
    intro A _ B _ h
    simp only [Prod.mk.injEq] at h
    rw [← sdiff_union_inter A S, ← sdiff_union_inter B S, inter_comm A, inter_comm B, h.1, h.2]
  calc ∑ S' ∈ T, ∏ v ∈ S' \ S, w v
      = ∑ x ∈ T.image (fun S' => (S ∩ S', S' \ S)), ∏ v ∈ x.2, w v := by
        rw [Finset.sum_image hinj]
    _ ≤ ∑ x ∈ powersetCard i S ×ˢ powersetCard (k - i) (univ \ S), ∏ v ∈ x.2, w v := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ =>
          Finset.prod_nonneg fun v _ => hw v
        intro x hx
        obtain ⟨S', hS', rfl⟩ := mem_image.1 hx
        exact hmaps S' hS'
    _ = (k.choose i : ℝ) * ∑ X ∈ powersetCard (k - i) (univ \ S), ∏ v ∈ X, w v := by
        rw [Finset.sum_product]
        simp only [Finset.sum_const, card_powersetCard, hS, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (esymm_le w hw _ _) (by positivity)

end Modal.Random
