import Maths.Random.S064Close
import Maths.Statements.S017

/-!
# S64, part 4: a configuration gives a partition

The hypotheses (I1)–(I3) of Theorem 64 (`S064Hyp`), for a frame with a central point `x` and the
non-central points `y, h, s, c`. With `b₁ = [s → y]`, `b₂ = [c → y]`, `ℓ = [y → y]`: if `G_ω`
holds for `ω = (S, C, {v})` and every pair of points `(w, v)` has at least `k + c + 1` points
`z ≠ v` with `w → z → v`, and as many with `w → z ↛ v` (`s064Ev`), then

  `P_y = {v}`, `P_s = S`, `P_c = C`, `P_x` = the other points with an arrow to `v`,
  `P_h` = the other points without

is an `ℱ`-partition (Lemma 38, `s059_mapsOnto`): `s064_partition`.

The event `s064Ev` fails with probability at most `2 n² n^M (3/4)^{n-2-M}` (`s064_pr_not_Ev`),
which tends to `0` for `M ≤ 4 log₂ n` (`s064_notEv_tendsto`).
-/

namespace Modal.Random

open Finset Filter Topology

/-- The hypotheses (I1)–(I3) of Theorem 64, for a frame whose points are a central point `x` and
the non-central points `y, h, s, c`. -/
structure S064Hyp {X : Type*} (RF : X → X → Prop) (x y h s c : X) : Prop where
  points : ∀ t, t = x ∨ t = y ∨ t = h ∨ t = s ∨ t = c
  central : IsCentral RF x
  distinct : y ≠ h ∧ y ≠ s ∧ y ≠ c ∧ h ≠ s ∧ h ≠ c ∧ s ≠ c ∧ x ≠ y ∧ x ≠ h ∧ x ≠ s ∧ x ≠ c
  /-- (I1) `h` is a host for `y`. -/
  i1 : s017IsHost RF x h y
  /-- (I2) among `h, s, c` the only absent arrows are `c → s` and the loop at `s`. -/
  i2 : ∀ u v, (u = h ∨ u = s ∨ u = c) → (v = h ∨ v = s ∨ v = c) →
    (¬ RF u v ↔ (u = c ∧ v = s) ∨ (u = s ∧ v = s))
  /-- (I3) `y → s` and `y → c`. -/
  i3 : RF y s ∧ RF y c

section Frame

variable {X : Type*} {RF : X → X → Prop} {x y h s c : X}

/-- The absent arrows of the frame. -/
lemma s064_noArrow (H : S064Hyp RF x y h s c) {a b : X} (hab : ¬ RF a b) :
    (a = h ∧ b = y) ∨ (a = c ∧ b = s) ∨ (a = s ∧ b = s) ∨ (a = s ∧ b = y) ∨
      (a = c ∧ b = y) ∨ (a = y ∧ b = y) := by
  obtain ⟨hyh, hys, hyc, hhs, hhc, hsc, hxy, hxh, hxs, hxc⟩ := H.distinct
  have cen := H.central
  obtain ⟨-, -, -, -, hhi, hih⟩ := H.i1
  have o2 := H.i2
  obtain ⟨hys', hyc'⟩ := H.i3
  have hx1 : a ≠ x := fun e => hab (e ▸ (cen.2 b).1)
  have hx2 : b ≠ x := fun e => hab (e ▸ (cen.2 a).2)
  have hsc' : RF s c := by
    by_contra h'
    rcases (o2 s c (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))).1 h' with ⟨h1, -⟩ | ⟨-, h1⟩
    · first | exact hsc h1 | exact hsc h1.symm
    · first | exact hsc h1 | exact hsc h1.symm
  have hcc : RF c c := by
    by_contra h'
    rcases (o2 c c (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl))).1 h' with ⟨-, h1⟩ | ⟨h1, -⟩
    · first | exact hsc h1 | exact hsc h1.symm
    · first | exact hsc h1 | exact hsc h1.symm
  rcases H.points b with hb | hb | hb | hb | hb
  · exact absurd hb hx2
  · rcases H.points a with ha | ha | ha | ha | ha
    · exact absurd ha hx1
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ha, hb⟩))))
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, hb⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, hb⟩))))
  · exact absurd (hb ▸ hih a hx1) hab
  · rcases H.points a with ha | ha | ha | ha | ha
    · exact absurd ha hx1
    · exact absurd (ha ▸ hb ▸ hys') hab
    · exact absurd (ha ▸ hb ▸ hhi s hxs.symm hys.symm) hab
    · exact Or.inr (Or.inr (Or.inl ⟨ha, hb⟩))
    · exact Or.inr (Or.inl ⟨ha, hb⟩)
  · rcases H.points a with ha | ha | ha | ha | ha
    · exact absurd ha hx1
    · exact absurd (ha ▸ hb ▸ hyc') hab
    · exact absurd (ha ▸ hb ▸ hhi c hxc.symm hyc.symm) hab
    · exact absurd (ha ▸ hb ▸ hsc') hab
    · exact absurd (ha ▸ hb ▸ hcc) hab

end Frame

/-! ## The event `Ev` -/

section Ev

variable {n : ℕ}

/-- Every pair `(w, v)` has at least `M` points `z ≠ v` with `w → z → v` and at least `M` with
`w → z ↛ v`. -/
def s064Ev (M : ℕ) (x : Fin n × Fin n → Bool) : Prop :=
  ∀ v w : Fin n,
    M ≤ (univ.filter fun z => z ≠ v ∧ x (w, z) = true ∧ x (z, v) = true).card ∧
    M ≤ (univ.filter fun z => z ≠ v ∧ x (w, z) = true ∧ x (z, v) = false).card

/-- A point outside a set of fewer than `M` points. -/
lemma s064_exists_out {M : ℕ} {Z T : Finset (Fin n)} (hZ : M ≤ Z.card) (hT : T.card < M) :
    ∃ z ∈ Z, z ∉ T := Finset.exists_mem_notMem_of_card_lt_card (by omega)

/-- One pair `(w, v)` and one value of the arrow `z → v`. -/
lemma s064_pr_few (hn : 1 ≤ n) (v w : Fin n) (β : Bool) (M : ℕ) :
    pr (1 / 2 : ℝ) (fun x : Fin n × Fin n → Bool =>
      (univ.filter fun z => z ≠ v ∧ x (w, z) = true ∧ x (z, v) = β).card < M) ≤
      (n : ℝ) ^ M * (3 / 4 : ℝ) ^ (n - 2 - M) := by
  classical
  set V := (univ : Finset (Fin n)) \ {v, w} with hV
  have hVc : n - 2 ≤ V.card := by
    have := card_le_two (a := v) (b := w)
    rw [hV, card_sdiff, card_univ, Fintype.card_fin, inter_univ]
    omega
  set B : Fin n → (Fin n × Fin n → Bool) → Prop := fun z x => x (w, z) = true ∧ x (z, v) = β
  have hdep : ∀ z ∈ V, DependsOn (B z) ({(w, z), (z, v)} : Set (Fin n × Fin n)) :=
    fun z _ x y hxy => by
      simp only [B]
      rw [hxy (w, z) (by simp), hxy (z, v) (by simp)]
  have hdisj : ∀ z ∈ V, ∀ z' ∈ V, z ≠ z' →
      Disjoint ({(w, z), (z, v)} : Set (Fin n × Fin n)) {(w, z'), (z', v)} := by
    intro z hz z' hz' hne
    simp only [hV, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      true_and, not_or] at hz hz'
    rw [Set.disjoint_left]
    intro i hi hi'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hi'
    rcases hi with rfl | rfl <;> rcases hi' with h' | h' <;>
      simp only [Prod.mk.injEq] at h' <;> tauto
  have hρ : ∀ z ∈ V, pr (1 / 2 : ℝ) (fun x => ¬ B z x) ≤ 3 / 4 := by
    intro z hz
    simp only [hV, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      true_and, not_or] at hz
    have hne : (w, z) ≠ (z, v) := fun e => hz.1 (Prod.ext_iff.1 e).2
    have h := pr_allEq (p := (1 / 2 : ℝ)) {(w, z), (z, v)} (fun i => if i = (w, z) then true
      else β)
    rw [Finset.prod_pair hne] at h
    have h1 : pr (1 / 2 : ℝ) (B z) = 1 / 4 := by
      rw [show (1 / 4 : ℝ) = af (1 / 2) true * af (1 / 2) β by cases β <;> norm_num [af]]
      rw [show af (1 / 2 : ℝ) true * af (1 / 2) β =
        af (1 / 2 : ℝ) (if ((w, z) : Fin n × Fin n) = (w, z) then true else β) *
          af (1 / 2) (if ((z, v) : Fin n × Fin n) = (w, z) then true else β) by
        simp [hne.symm]]
      rw [← h]
      refine pr_congr fun x => ?_
      simp only [B, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, ↓reduceIte,
        hne.symm]
    have := pr_add_not (p := (1 / 2 : ℝ)) (B z)
    linarith
  have hfew := s062_pr_few_le (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num) V B
    (fun z => ({(w, z), (z, v)} : Set (Fin n × Fin n))) hdep hdisj (by norm_num) hρ M
  calc pr (1 / 2 : ℝ) (fun x : Fin n × Fin n → Bool =>
        (univ.filter fun z => z ≠ v ∧ x (w, z) = true ∧ x (z, v) = β).card < M)
      ≤ pr (1 / 2 : ℝ) (fun x => (V.filter fun z => B z x).card ≤ M) := by
        refine pr_mono (by norm_num) (by norm_num) fun x hx => ?_
        have : (V.filter fun z => B z x) ⊆
            univ.filter fun z => z ≠ v ∧ x (w, z) = true ∧ x (z, v) = β := by
          intro z hz
          simp only [hV, mem_filter, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
            Finset.mem_singleton, true_and,
            not_or, B] at hz ⊢
          exact ⟨hz.1.1, hz.2⟩
        have := card_le_card this
        omega
    _ ≤ (V.card.choose (V.card - M) : ℝ) * (3 / 4 : ℝ) ^ (V.card - M) := by convert hfew
    _ ≤ (n : ℝ) ^ M * (3 / 4 : ℝ) ^ (n - 2 - M) := by
        by_cases hM : M ≤ V.card
        · rw [Nat.choose_symm hM]
          have h1 : (V.card.choose M : ℝ) ≤ (n : ℝ) ^ M := by
            have : V.card ≤ n := by
              calc V.card ≤ (univ : Finset (Fin n)).card := card_le_card (sdiff_subset)
                _ = n := by simp
            calc (V.card.choose M : ℝ) ≤ (V.card : ℝ) ^ M := by
                  exact_mod_cast Nat.choose_le_pow _ _
              _ ≤ (n : ℝ) ^ M := pow_le_pow_left₀ (by positivity) (by exact_mod_cast this) M
          have h2 : (3 / 4 : ℝ) ^ (V.card - M) ≤ (3 / 4 : ℝ) ^ (n - 2 - M) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          exact mul_le_mul h1 h2 (by positivity) (by positivity)
        · simp only [show V.card - M = 0 by omega, Nat.choose_zero_right, pow_zero,
            Nat.cast_one]
          have : (1 : ℝ) ≤ (n : ℝ) ^ M := by
            exact one_le_pow₀ (by exact_mod_cast hn)
          have : (1 : ℝ) ≤ (3 / 4 : ℝ) ^ (n - 2 - M) := by
            rw [show n - 2 - M = 0 by omega]; simp
          nlinarith

/-- `Pr(¬ Ev) ≤ 2 n² n^M (3/4)^{n-2-M}`. -/
theorem s064_pr_not_Ev (hn : 1 ≤ n) (M : ℕ) :
    pr (1 / 2 : ℝ) (fun x : Fin n × Fin n → Bool => ¬ s064Ev M x) ≤
      2 * (n : ℝ) ^ 2 * ((n : ℝ) ^ M * (3 / 4 : ℝ) ^ (n - 2 - M)) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set q := (n : ℝ) ^ M * (3 / 4 : ℝ) ^ (n - 2 - M)
  calc pr (1 / 2 : ℝ) (fun x : Fin n × Fin n → Bool => ¬ s064Ev M x)
      ≤ pr (1 / 2 : ℝ) (fun x => ∃ v ∈ (univ : Finset (Fin n)), ∃ w ∈ (univ : Finset (Fin n)),
          (univ.filter fun z => z ≠ v ∧ x (w, z) = true ∧ x (z, v) = true).card < M ∨
          (univ.filter fun z => z ≠ v ∧ x (w, z) = true ∧ x (z, v) = false).card < M) := by
        refine pr_mono hp hp1 fun x hx => ?_
        simp only [s064Ev, not_forall, not_and_or, not_le] at hx
        obtain ⟨v, w, hvw⟩ := hx
        exact ⟨v, mem_univ _, w, mem_univ _, hvw⟩
    _ ≤ ∑ v : Fin n, pr (1 / 2 : ℝ) (fun x => ∃ w ∈ (univ : Finset (Fin n)),
          (univ.filter fun z => z ≠ v ∧ x (w, z) = true ∧ x (z, v) = true).card < M ∨
          (univ.filter fun z => z ≠ v ∧ x (w, z) = true ∧ x (z, v) = false).card < M) :=
        pr_exists_le hp hp1 _ _
    _ ≤ ∑ _v : Fin n, ∑ _w : Fin n, (q + q) := by
        refine Finset.sum_le_sum fun v _ => (pr_exists_le hp hp1 _ _).trans
          (Finset.sum_le_sum fun w _ => (pr_or_le hp hp1 _ _).trans ?_)
        exact add_le_add (s064_pr_few hn v w true M) (s064_pr_few hn v w false M)
    _ = 2 * (n : ℝ) ^ 2 * q := by
        simp only [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- `2 n² n^M (3/4)^{n-2-M} → 0` when `M ≤ 4 log₂ n`. -/
theorem s064_notEv_tendsto (M : ℕ → ℕ) (hM : ∀ᶠ n : ℕ in atTop, (M n : ℝ) ≤ 4 * s059L n) :
    Tendsto (fun n : ℕ => 2 * (n : ℝ) ^ 2 * ((n : ℝ) ^ M n * (3 / 4 : ℝ) ^ (n - 2 - M n)))
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => 2 * Real.exp (-((n : ℝ) / 8))) atTop (𝓝 0) := by
    have : Tendsto (fun n : ℕ => -((n : ℝ) / 8)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp
        ((tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num))
    simpa using (Real.tendsto_exp_atBot.comp this).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => by positivity) ?_
  have e1 := s062_ev_small 2 (b := 1) one_pos 64 (c := 1 / 2) (by norm_num)
  filter_upwards [hM, e1, s059_tendsto_L.eventually_ge_atTop 8, eventually_ge_atTop 1]
    with n hMn h1 hL hn
  set L := s059L n with hL'
  have hnL : (n : ℝ) = (2 : ℝ) ^ L := (s059_two_pow_L hn).symm
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  -- `64 L² ≤ n / 2`
  have h64 : 64 * L ^ 2 ≤ (n : ℝ) / 2 := by
    have hinv : (2 : ℝ) ^ (-L) = (n : ℝ)⁻¹ := by rw [hL']; exact (s062_inv_n hn).symm
    simp only [one_mul] at h1
    rw [hinv] at h1
    have : 64 * (L ^ 2 * (n : ℝ)⁻¹) * n ≤ 1 / 2 * n := mul_le_mul_of_nonneg_right h1 hn0.le
    rw [mul_assoc, mul_assoc, inv_mul_cancel₀ hn0.ne', mul_one] at this
    linarith
  -- `n^{M+2} ≤ e^{(M+2) L}`
  have hpow : (n : ℝ) ^ 2 * (n : ℝ) ^ M n ≤ Real.exp ((M n + 2) * L) := by
    rw [← pow_add, hnL, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      Real.rpow_def_of_pos (by norm_num)]
    refine Real.exp_le_exp.2 ?_
    have hl2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have hl0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have : (0 : ℝ) ≤ L * ((2 + M n : ℕ) : ℝ) := by positivity
    have h' := mul_le_mul_of_nonneg_right hl2 this
    push_cast at h' ⊢
    linarith
  -- `(3/4)^j ≤ e^{-j/4}`
  have h34 : (3 / 4 : ℝ) ^ (n - 2 - M n) ≤ Real.exp (-(((n - 2 - M n : ℕ) : ℝ) / 4)) := by
    have : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4)) := by
      have := Real.add_one_le_exp (-(1 / 4 : ℝ)); linarith
    calc (3 / 4 : ℝ) ^ (n - 2 - M n) ≤ Real.exp (-(1 / 4)) ^ (n - 2 - M n) :=
          pow_le_pow_left₀ (by norm_num) this _
      _ = _ := by rw [← Real.exp_natCast_mul]; ring_nf
  have hj : (n : ℝ) - 2 - M n ≤ ((n - 2 - M n : ℕ) : ℝ) := by
    have : ((n - 2 - M n : ℕ) : ℝ) ≥ (n : ℝ) - 2 - M n := by
      rcases le_or_gt (2 + M n) n with h | h
      · rw [show n - 2 - M n = n - (2 + M n) by omega, Nat.cast_sub h]; push_cast; linarith
      · have : ((2 + M n : ℕ) : ℝ) > n := by exact_mod_cast h
        push_cast at this
        have : (0 : ℝ) ≤ ((n - 2 - M n : ℕ) : ℝ) := by positivity
        linarith
    linarith
  calc 2 * (n : ℝ) ^ 2 * ((n : ℝ) ^ M n * (3 / 4 : ℝ) ^ (n - 2 - M n))
      = 2 * ((n : ℝ) ^ 2 * (n : ℝ) ^ M n) * (3 / 4 : ℝ) ^ (n - 2 - M n) := by ring
    _ ≤ 2 * Real.exp ((M n + 2) * L) * Real.exp (-(((n - 2 - M n : ℕ) : ℝ) / 4)) := by
        gcongr
    _ = 2 * Real.exp ((M n + 2) * L - ((n - 2 - M n : ℕ) : ℝ) / 4) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ 2 * Real.exp (-((n : ℝ) / 8)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
        have hL0 : 0 ≤ L := by linarith
        nlinarith

end Ev

/-! ## The partition -/

section Partition

variable {X : Type*} {RF : X → X → Prop} {x y h s c : X} {n : ℕ}

open Classical in
/-- The map of the partition. -/
noncomputable def s064map (x y h s c : X) (S C : Finset (Fin n)) (v : Fin n)
    (xs : Fin n × Fin n → Bool) (u : Fin n) : X :=
  if u = v then y else if u ∈ S then s else if u ∈ C then c else if xs (u, v) = true then x
    else h

/-- **A configuration gives a partition.** -/
theorem s064_partition (H : S064Hyp RF x y h s c) {b₁ b₂ ℓ : Bool} (hb₁ : RF s y ↔ b₁ = true)
    (hb₂ : RF c y ↔ b₂ = true) (hℓ : RF y y ↔ ℓ = true) {k c' : ℕ} (hk : 1 ≤ k) (hc : 1 ≤ c')
    {ω : Fin 3 → Finset (Fin n)} (hω : ω ∈ s062Cfg n (s064s k c')) {xs : Fin n × Fin n → Bool}
    (hG : s064Good b₁ b₂ ℓ ω xs) (hE : s064Ev (k + c' + 1) xs) :
    MapsOnto (fun u w : Fin n => xs (u, w) = true) RF := by
  classical
  obtain ⟨hyh, hys, hyc, hhs, hhc, hsc, hxy, hxh, hxs, hxc⟩ := H.distinct
  obtain ⟨h0, h1, h2, d01, d02, d12⟩ := s064_cfg hω
  obtain ⟨v, hv⟩ := card_eq_one.1 h2
  set S := ω 0
  set C := ω 1
  have hvS : v ∉ S := fun e => Finset.disjoint_left.1 d02 e (by rw [hv]; exact mem_singleton_self _)
  have hvC : v ∉ C := fun e => Finset.disjoint_left.1 d12 e (by rw [hv]; exact mem_singleton_self _)
  have hTc : (S ∪ C).card < k + c' + 1 := by rw [card_union_of_disjoint d01, h0, h1]; omega
  set f := s064map x y h s c S C v xs with hfdef
  have key : ∀ u, (u = v ∧ f u = y) ∨ (u ≠ v ∧ u ∈ S ∧ f u = s) ∨
      (u ≠ v ∧ u ∉ S ∧ u ∈ C ∧ f u = c) ∨
      (u ≠ v ∧ u ∉ S ∪ C ∧ xs (u, v) = true ∧ f u = x) ∨
      (u ≠ v ∧ u ∉ S ∪ C ∧ xs (u, v) = false ∧ f u = h) := by
    intro u
    simp only [f, s064map]
    by_cases h1' : u = v
    · simp [h1']
    · by_cases h2' : u ∈ S
      · simp [h1', h2']
      · by_cases h3 : u ∈ C
        · simp [h1', h2', h3]
        · cases h4 : xs (u, v) <;> simp [h1', h2', h3]
  have fy : ∀ u, f u = y ↔ u = v := fun u => by
    rcases key u with ⟨h1', h2'⟩ | ⟨h1', -, h2'⟩ | ⟨h1', -, -, h2'⟩ | ⟨h1', -, -, h2'⟩ |
      ⟨h1', -, -, h2'⟩ <;> rw [h2']
    · exact ⟨fun _ => h1', fun _ => rfl⟩
    · exact ⟨fun e => absurd e.symm hys, fun e => absurd e h1'⟩
    · exact ⟨fun e => absurd e.symm hyc, fun e => absurd e h1'⟩
    · exact ⟨fun e => absurd e hxy, fun e => absurd e h1'⟩
    · exact ⟨fun e => absurd e.symm hyh, fun e => absurd e h1'⟩
  have fs : ∀ u, f u = s ↔ u ∈ S := fun u => by
    rcases key u with ⟨h1', h2'⟩ | ⟨-, h1', h2'⟩ | ⟨-, h1', -, h2'⟩ | ⟨-, h1', -, h2'⟩ |
      ⟨-, h1', -, h2'⟩ <;> rw [h2']
    · subst h1'; exact ⟨fun e => absurd e hys, fun e => absurd e hvS⟩
    · exact ⟨fun _ => h1', fun _ => rfl⟩
    · exact ⟨fun e => absurd e.symm hsc, fun e => absurd e h1'⟩
    · exact ⟨fun e => absurd e hxs, fun e => absurd (Finset.mem_union_left _ e) h1'⟩
    · exact ⟨fun e => absurd e hhs, fun e => absurd (Finset.mem_union_left _ e) h1'⟩
  have fc : ∀ u, f u = c ↔ u ∈ C := fun u => by
    rcases key u with ⟨h1', h2'⟩ | ⟨-, h1', h2'⟩ | ⟨-, -, h1', h2'⟩ | ⟨-, h1', -, h2'⟩ |
      ⟨-, h1', -, h2'⟩ <;> rw [h2']
    · subst h1'; exact ⟨fun e => absurd e hyc, fun e => absurd e hvC⟩
    · exact ⟨fun e => absurd e hsc, fun e => absurd h1' (fun h' =>
        Finset.disjoint_left.1 d01 h' e)⟩
    · exact ⟨fun _ => h1', fun _ => rfl⟩
    · exact ⟨fun e => absurd e hxc, fun e => absurd (Finset.mem_union_right _ e) h1'⟩
    · exact ⟨fun e => absurd e hhc, fun e => absurd (Finset.mem_union_right _ e) h1'⟩
  have fx : ∀ u, f u = x ↔ u ≠ v ∧ u ∉ S ∪ C ∧ xs (u, v) = true := fun u => by
    rcases key u with ⟨h1', h2'⟩ | ⟨h0', h1', h2'⟩ | ⟨h0', -, h1', h2'⟩ | ⟨h0', h1', h3, h2'⟩ |
      ⟨h0', h1', h3, h2'⟩ <;> rw [h2']
    · exact ⟨fun e => absurd e.symm hxy, fun e => absurd h1' e.1⟩
    · exact ⟨fun e => absurd e.symm hxs, fun e => absurd (Finset.mem_union_left _ h1') e.2.1⟩
    · exact ⟨fun e => absurd e.symm hxc, fun e => absurd (Finset.mem_union_right _ h1') e.2.1⟩
    · exact ⟨fun _ => ⟨h0', h1', h3⟩, fun _ => rfl⟩
    · exact ⟨fun e => absurd e.symm hxh, fun e => by rw [h3] at e; exact absurd e.2.2 (by simp)⟩
  have fh : ∀ u, f u = h ↔ u ≠ v ∧ u ∉ S ∪ C ∧ xs (u, v) = false := fun u => by
    rcases key u with ⟨h1', h2'⟩ | ⟨h0', h1', h2'⟩ | ⟨h0', -, h1', h2'⟩ | ⟨h0', h1', h3, h2'⟩ |
      ⟨h0', h1', h3, h2'⟩ <;> rw [h2']
    · exact ⟨fun e => absurd e hyh, fun e => absurd h1' e.1⟩
    · exact ⟨fun e => absurd e.symm hhs, fun e => absurd (Finset.mem_union_left _ h1') e.2.1⟩
    · exact ⟨fun e => absurd e.symm hhc, fun e => absurd (Finset.mem_union_right _ h1') e.2.1⟩
    · exact ⟨fun e => absurd e hxh, fun e => by rw [h3] at e; exact absurd e.2.2 (by simp)⟩
    · exact ⟨fun _ => ⟨h0', h1', h3⟩, fun _ => rfl⟩
  -- the prescribed arrows
  have hvV : v ∈ ω 2 := by rw [hv]; exact mem_singleton_self _
  have hpatS : ∀ u ∈ S ∪ C, ∀ w ∈ S, xs (u, w) = false := by
    intro u hu w hw
    have hA : (u, w) ∈ s064A ω := by
      simp only [s064A, mem_union, mem_product]; exact Or.inl ⟨mem_union.1 hu, Or.inl hw⟩
    rw [hG.1 _ hA]; simp [s064val, S, hw]
  have hpatv : ∀ u ∈ S ∪ C, xs (u, v) = if u ∈ S then b₁ else b₂ := by
    intro u hu
    have hA : (u, v) ∈ s064A ω := by
      simp only [s064A, mem_union, mem_product]; exact Or.inl ⟨mem_union.1 hu, Or.inr hvV⟩
    rw [hG.1 _ hA]
    have hu' : u ∈ S ∨ u ∈ C := mem_union.1 hu
    by_cases huS : u ∈ S
    · simp [s064val, S, hvS, huS]
    · have huC : u ∈ C := hu'.resolve_left huS
      simp [s064val, S, C, hvS, huS, huC]
  have hloop : xs (v, v) = ℓ := by
    have hA : (v, v) ∈ s064A ω := by
      simp only [s064A, mem_union, mem_product]; exact Or.inr ⟨hvV, hvV⟩
    rw [hG.1 _ hA]; simp [s064val, S, C, hvS, hvC]
  -- successors in the two big clusters
  have hsuccx : ∀ w, ∃ z, f z = x ∧ xs (w, z) = true := by
    intro w
    obtain ⟨z, hz, hzT⟩ := s064_exists_out (hE v w).1 hTc
    simp only [mem_filter, mem_univ, true_and] at hz
    exact ⟨z, (fx z).2 ⟨hz.1, hzT, hz.2.2⟩, hz.2.1⟩
  have hsucch : ∀ w, ∃ z, f z = h ∧ xs (w, z) = true := by
    intro w
    obtain ⟨z, hz, hzT⟩ := s064_exists_out (hE v w).2 hTc
    simp only [mem_filter, mem_univ, true_and] at hz
    exact ⟨z, (fh z).2 ⟨hz.1, hzT, hz.2.2⟩, hz.2.1⟩
  refine s059_mapsOnto RF xs f (fun t => univ.filter fun u => f u = t)
    (fun u t => by simp) ?_ ?_ ?_
  · -- nonempty clusters
    intro t
    rcases H.points t with ht | ht | ht | ht | ht <;> rw [ht]
    · obtain ⟨z, hz, -⟩ := hsuccx v
      exact ⟨z, by simp [hz]⟩
    · exact ⟨v, by simp [(fy v).2 rfl]⟩
    · obtain ⟨z, hz, -⟩ := hsucch v
      exact ⟨z, by simp [hz]⟩
    · obtain ⟨u, hu⟩ := card_pos.1 (by rw [h0]; omega : 0 < S.card)
      exact ⟨u, by simp [(fs u).2 hu]⟩
    · obtain ⟨u, hu⟩ := card_pos.1 (by rw [h1]; omega : 0 < C.card)
      exact ⟨u, by simp [(fc u).2 hu]⟩
  · -- no arrows where the frame has none
    intro a b' hab u hu w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hw
    subst hu hw
    rcases s064_noArrow H hab with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ |
      ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · rw [(fy w).1 h2']; exact ((fh u).1 h1').2.2
    · exact hpatS u (Finset.mem_union_right _ ((fc u).1 h1')) w ((fs w).1 h2')
    · exact hpatS u (Finset.mem_union_left _ ((fs u).1 h1')) w ((fs w).1 h2')
    · have hu := (fs u).1 h1'
      rw [(fy w).1 h2', hpatv u (Finset.mem_union_left _ hu)]
      have : b₁ = false := by
        cases hb : b₁
        · rfl
        · exact absurd (hb₁.2 hb) (by rw [h1', h2'] at hab; exact hab)
      simp [hu, this]
    · have hu := (fc u).1 h1'
      have huS : u ∉ S := fun e => Finset.disjoint_left.1 d01 e hu
      rw [(fy w).1 h2', hpatv u (Finset.mem_union_right _ hu)]
      have : b₂ = false := by
        cases hb : b₂
        · rfl
        · exact absurd (hb₂.2 hb) (by rw [h1', h2'] at hab; exact hab)
      simp [huS, this]
    · rw [(fy u).1 h1', (fy w).1 h2', hloop]
      cases hl : ℓ
      · rfl
      · exact absurd (hℓ.2 hl) (by rw [h1', h2'] at hab; exact hab)
  · -- arrows where the frame has them
    intro a t hat u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    subst hu
    rcases H.points t with ht | ht | ht | ht | ht <;> rw [ht] at hat ⊢
    · obtain ⟨z, hz, hx⟩ := hsuccx u
      exact ⟨z, hz, hx⟩
    · -- `t = y`
      refine ⟨v, (fy v).2 rfl, ?_⟩
      rcases key u with ⟨h1', h2'⟩ | ⟨-, h1', h2'⟩ | ⟨-, h1', h3, h2'⟩ | ⟨-, -, h3, -⟩ |
        ⟨-, -, -, h2'⟩
      · rw [h2'] at hat; rw [h1', hloop]; exact hℓ.1 hat
      · rw [h2'] at hat; rw [hpatv u (Finset.mem_union_left _ h1')]; simp [h1', hb₁.1 hat]
      · rw [h2'] at hat; rw [hpatv u (Finset.mem_union_right _ h3)]; simp [h1', hb₂.1 hat]
      · exact h3
      · rw [h2'] at hat; exact absurd hat H.i1.2.2.2.1
    · obtain ⟨z, hz, hx⟩ := hsucch u
      exact ⟨z, hz, hx⟩
    · -- `t = s`: only `x`, `h`, `y` see `s`
      have huT : u ∉ S ∪ C := by
        intro huT
        rcases mem_union.1 huT with hS | hC
        · rw [(fs u).2 hS] at hat
          exact ((H.i2 s s (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))).2
            (Or.inr ⟨rfl, rfl⟩)) hat
        · rw [(fc u).2 hC] at hat
          exact ((H.i2 c s (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl))).2
            (Or.inl ⟨rfl, rfl⟩)) hat
      obtain ⟨w, hw, hx⟩ := hG.2.1 u huT
      exact ⟨w, (fs w).2 hw, hx⟩
    · obtain ⟨w, hw, hx⟩ := hG.2.2 u
      exact ⟨w, (fc w).2 hw, hx⟩

end Partition

end Modal.Random
