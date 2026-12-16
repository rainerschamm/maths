import Maths.Random.S186Size

/-!
# S186 (general), part 9: the first moment at a fixed `n` (the book's (2))

For sizes `k` with `k_c + k_rem = b` (and `Q` empty when `u ≠ none`), with
`G_t = C(n, k_t) q^{k_{Y_t} k_t}`:
* `s186g_Al_eq`: `α = ∑_t k_t k_{Y_t} + [u = none] k_Y k_Q`;
* `s186g_prod_split`: a product over the frame points splits into the points outside the
  subtree, the children of `c`, `c` and the remainder;
* `s186g_main_ge`: `∏_a C(n, k_a) q^α ≥ Gd · Gs · C(n, b) q^{k_Y b} · C(b, k_c)` with
  `Gd = ∏_{t ∉ subtree} G_t`, `Gs = ∏_{t child of c} G_t` (the book's `E[W] = 𝓔 C(b,k_c) ϑ`);
* `s186g_same_ge`: `q^{α - α_c} ∏_a C(n, k_a) ≥ Gd · C(n, b) q^{k_Y b} · C(b, k_c) ·
  ∏_{t child of c} C(n, k_t)` (for the pairs with the same seed).
-/

namespace Modal.GenSM

open Finset Modal.Random

variable {m : ℕ}
variable {RF : Option (Fin m) → Option (Fin m) → Prop} [DecidableRel RF] {ch : S186gScheme m}

/-- The pairs of absent arrows of the frame, by the child (as in `s184_card_A`). -/
lemma s186g_sum_F (hsc : S186gIs RF ch) (f : Fin m → Fin m → ℝ) :
    ∑ ab ∈ s184F RF, f ab.1 ab.2 = ∑ t, f (if t = ch.sc.s then ch.sc.s else
      if ch.sc.zk t then t else ch.sc.par t) (if t = ch.sc.s then ch.sc.s else
      if ch.sc.zk t then ch.sc.par t else t) := by
  classical
  have hpp : ∀ {t : Fin m}, t ≠ ch.sc.s → ch.sc.par t ≠ ch.sc.s →
      ch.sc.par (ch.sc.par t) ≠ t := fun {t} ht hp h => by
    have h1 := hsc.dep_lt ht
    have h2 := hsc.dep_lt hp
    rw [h] at h2; omega
  let i : Fin m × Fin m → Fin m := fun ab =>
    if ab.1 = ch.sc.s ∧ ab.2 = ch.sc.s then ch.sc.s
    else if ab.2 ≠ ch.sc.s ∧ ch.sc.zk ab.2 = false ∧ ch.sc.par ab.2 = ab.1 then ab.2 else ab.1
  let j : Fin m → Fin m × Fin m := fun t =>
    if t = ch.sc.s then (ch.sc.s, ch.sc.s) else if ch.sc.zk t then (t, ch.sc.par t)
    else (ch.sc.par t, t)
  have hjF : ∀ t, j t ∈ s184F RF := by
    intro t
    simp only [s184F, mem_filter, mem_univ, true_and, j]
    split_ifs with h1 h2
    · exact hsc.seed
    · exact hsc.ownZ h1 h2
    · exact hsc.ownD h1 (by simpa using h2)
  have hleft : ∀ ab ∈ s184F RF, j (i ab) = ab := by
    intro ab hab
    have hab' : ¬ RF (some ab.1) (some ab.2) := by simpa [s184F] using hab
    rcases hsc.absent hab' with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · simp only [i, j, h1, h2, and_self, ↓reduceIte]; exact Prod.ext h1.symm h2.symm
    · have hn : ¬ (ab.1 = ch.sc.s ∧ ab.2 = ch.sc.s) := fun h => h1 h.2
      have hi : i ab = ab.2 := by
        simp only [i]; rw [if_neg hn, if_pos ⟨h1, h2, h3⟩]
      rw [hi]
      simp only [j, h1, h2, ↓reduceIte, Bool.false_eq_true]
      exact Prod.ext h3 rfl
    · have hn : ¬ (ab.1 = ch.sc.s ∧ ab.2 = ch.sc.s) := fun h => h1 h.1
      have hn2 : ¬ (ab.2 ≠ ch.sc.s ∧ ch.sc.zk ab.2 = false ∧ ch.sc.par ab.2 = ab.1) := by
        rintro ⟨h4, -, h6⟩
        exact hpp h4 (by rw [h6]; exact h1) (by rw [h6, h3])
      have hi : i ab = ab.1 := by
        simp only [i]; rw [if_neg hn, if_neg hn2]
      rw [hi]
      simp only [j, h1, h2, ↓reduceIte]
      exact Prod.ext rfl h3
  have hright : ∀ t, i (j t) = t := by
    intro t
    by_cases ht : t = ch.sc.s
    · simp [i, j, ht]
    · by_cases hz : ch.sc.zk t = true
      · have hn2 : ¬ (ch.sc.par t ≠ ch.sc.s ∧ ch.sc.zk (ch.sc.par t) = false ∧
            ch.sc.par (ch.sc.par t) = t) := by
          rintro ⟨h4, -, h6⟩; exact hpp ht h4 h6
        simp [i, j, ht, hz, hn2]
      · have hz' : ch.sc.zk t = false := by simpa using hz
        simp [i, j, ht, hz']
  refine Finset.sum_nbij' i j (fun _ _ => mem_univ _) (fun t _ => hjF t) hleft
    (fun t _ => hright t) fun ab hab => ?_
  have := hleft ab hab
  conv_lhs => rw [← this]
  simp only [j]
  split_ifs <;> rfl

/-- **`α = ∑_t k_t k_{Y_t} + [u = none] k_Y k_Q`.** -/
lemma s186g_Al_eq (hsc : S186gIs RF ch) (k : Fin (m + 1) → ℕ) :
    (s186gAl RF ch k : ℝ) = ∑ t, (k t.castSucc : ℝ) * k (ch.sc.Y t).castSucc +
      (if ch.u = none then (k ch.Y.castSucc : ℝ) * k (Fin.last m) else 0) := by
  classical
  unfold s186gAl
  push_cast
  rw [s184F, Finset.sum_filter, Fintype.sum_prod_type, Fin.sum_univ_castSucc]
  simp only [Fin.sum_univ_castSucc, s186g_rf_cs, s186g_rf_csQ, s186g_rf_Q, not_true_eq_false,
    if_false, ite_false, Finset.sum_const_zero, add_zero, not_not]
  rw [Finset.sum_add_distrib]
  congr 1
  · have := s186g_sum_F hsc (fun a b => (k a.castSucc : ℝ) * k b.castSucc)
    rw [s184F, Finset.sum_filter, Fintype.sum_prod_type] at this
    rw [this]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : t = ch.sc.s
    · simp [ht, S184Scheme.Y]
    · by_cases hz : ch.sc.zk t = true
      · simp [ht, hz, S184Scheme.Y]
      · simp [ht, hz, S184Scheme.Y, mul_comm]
  · by_cases hu : ch.u = none
    · simp only [hu, true_and, if_true]
      rw [Finset.sum_ite_eq']
      simp
    · simp [hu]

/-- A product over the frame points, split by the role in the choice. -/
lemma s186g_prod_split (hsc : S186gIs RF ch) (f : Fin m → ℝ) :
    ∏ t, f t = (∏ t, (if ¬ ch.InSub t then f t else 1)) *
      (∏ t, (if ch.ChildC t then f t else 1)) * f ch.c *
      (match ch.u with | some u₀ => f u₀ | none => 1) := by
  classical
  have hpt : ∀ t, f t = (if ¬ ch.InSub t then f t else 1) * (if ch.ChildC t then f t else 1) *
      (if t = ch.c then f t else 1) * (if ch.u = some t then f t else 1) := by
    intro t
    by_cases h1 : t = ch.c
    · subst h1
      have hc1 : ¬ ch.ChildC ch.c := fun h => s186g_par_ne_self hsc hsc.c_ne h.2
      have hc2 : ¬ ch.u = some ch.c := fun h => (hsc.rem_some h).2.1 rfl
      simp [S186gScheme.InSub, hc1, hc2]
    · by_cases h2 : ch.ChildC t
      · have hu : ¬ ch.u = some t := fun h => by
          obtain ⟨-, -, h3, -, -⟩ := hsc.rem_some h
          rw [h2.2] at h3; exact s186g_par_ne_self hsc hsc.c_ne h3.symm
        simp [S186gScheme.InSub, h1, h2, hu]
      · by_cases h3 : ch.u = some t
        · simp [S186gScheme.InSub, h1, h2, h3]
        · simp [S186gScheme.InSub, h1, h2, h3]
  rw [Finset.prod_congr rfl fun t _ => hpt t, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, Finset.prod_ite_eq' univ ch.c, if_pos (mem_univ _)]
  congr 1
  cases hu : ch.u with
  | none => simp
  | some u₀ =>
    rw [Finset.prod_congr rfl fun t _ => (by simp only [Option.some_inj] :
      (if some u₀ = some t then f t else 1) = if u₀ = t then f t else 1),
      Finset.prod_ite_eq univ u₀, if_pos (mem_univ _)]

/-- `C(n,b) C(b,m) ≤ C(n,m) C(n,b-m)`. -/
lemma s186g_choose_split {n m b : ℕ} (hmb : m ≤ b) :
    (n.choose b : ℝ) * (b.choose m : ℝ) ≤ (n.choose m : ℝ) * (n.choose (b - m) : ℝ) := by
  have h := Nat.choose_mul (n := n) (k := b) (s := m) hmb
  have : n.choose b * b.choose m ≤ n.choose m * n.choose (b - m) := by
    rw [h]; exact Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (Nat.sub_le n m))
  exact_mod_cast this

lemma s186g_Al_eq_nat (hsc : S186gIs RF ch) (k : Fin (m + 1) → ℕ) :
    s186gAl RF ch k = ∑ t, k t.castSucc * k (ch.sc.Y t).castSucc +
      (if ch.u = none then k ch.Y.castSucc * k (Fin.last m) else 0) := by
  have h := s186g_Al_eq hsc k
  have : ((∑ t, k t.castSucc * k (ch.sc.Y t).castSucc +
      (if ch.u = none then k ch.Y.castSucc * k (Fin.last m) else 0) : ℕ) : ℝ) =
      ∑ t, (k t.castSucc : ℝ) * k (ch.sc.Y t).castSucc +
      (if ch.u = none then (k ch.Y.castSucc : ℝ) * k (Fin.last m) else 0) := by
    push_cast; split_ifs <;> simp
  exact_mod_cast h.trans this.symm

lemma s186g_Y_c (hsc : S186gIs RF ch) : ch.sc.Y ch.c = ch.Y := by
  simp [S184Scheme.Y, hsc.c_ne, S186gScheme.Y]

/-- The cluster factor `G_t = C(n, k_t) q^{k_{Y_t} k_t}`. -/
noncomputable def s186gG1 (ch : S186gScheme m) (n : ℕ) (k : Fin (m + 1) → ℕ) (t : Fin m) : ℝ :=
  (n.choose (k t.castSucc) : ℝ) * ((1 - 1 / 2 : ℝ) ^ k (ch.sc.Y t).castSucc) ^ k t.castSucc

/-- **`∏_a C(n, k_a) q^α ≥ Gd Gs C(n,b) q^{k_Y b} C(b, k_c)`.** -/
theorem s186g_main_ge (hsc : S186gIs RF ch) (n : ℕ) {k : Fin (m + 1) → ℕ} {b : ℕ}
    (hb : k ch.c.castSucc + k (s186gRi ch) = b) (hQ : ch.u = none ∨ k (Fin.last m) = 0) :
    (∏ t, (if ¬ ch.InSub t then s186gG1 ch n k t else 1)) *
      (∏ t, (if ch.ChildC t then s186gG1 ch n k t else 1)) *
      ((n.choose b : ℝ) * ((1 - 1 / 2 : ℝ) ^ k ch.Y.castSucc) ^ b) *
      (b.choose (k ch.c.castSucc) : ℝ) ≤
      (∏ a, (n.choose (k a) : ℝ)) * (1 - 1 / 2 : ℝ) ^ s186gAl RF ch k := by
  classical
  set q : ℝ := 1 - 1 / 2
  set Gd := ∏ t, (if ¬ ch.InSub t then s186gG1 ch n k t else 1)
  set Gs := ∏ t, (if ch.ChildC t then s186gG1 ch n k t else 1)
  have hGd : 0 ≤ Gd := Finset.prod_nonneg fun t _ => by
    unfold s186gG1; split_ifs <;> positivity
  have hGs : 0 ≤ Gs := Finset.prod_nonneg fun t _ => by
    unfold s186gG1; split_ifs <;> positivity
  have hα : q ^ s186gAl RF ch k = (∏ t, (q ^ k (ch.sc.Y t).castSucc) ^ k t.castSucc) *
      (if ch.u = none then (q ^ k ch.Y.castSucc) ^ k (Fin.last m) else 1) := by
    rw [s186g_Al_eq_nat hsc, pow_add, ← Finset.prod_pow_eq_pow_sum]
    congr 1
    · exact Finset.prod_congr rfl fun t _ => by rw [← pow_mul, mul_comm]
    · split_ifs <;> simp [← pow_mul, mul_comm]
  have hC : ∏ a, (n.choose (k a) : ℝ) =
      (∏ t : Fin m, (n.choose (k t.castSucc) : ℝ)) * (n.choose (k (Fin.last m)) : ℝ) :=
    Fin.prod_univ_castSucc _
  have hG : (∏ t : Fin m, (n.choose (k t.castSucc) : ℝ)) *
      ∏ t, (q ^ k (ch.sc.Y t).castSucc) ^ k t.castSucc = ∏ t, s186gG1 ch n k t := by
    rw [← Finset.prod_mul_distrib]; rfl
  have hsplit := s186g_prod_split hsc (s186gG1 ch n k)
  have hkc : k ch.c.castSucc ≤ b := by omega
  have hcs := s186g_choose_split (n := n) hkc
  have hYc := s186g_Y_c hsc
  rw [hα, hC]
  calc Gd * Gs * ((n.choose b : ℝ) * (q ^ k ch.Y.castSucc) ^ b) *
        (b.choose (k ch.c.castSucc) : ℝ)
      = Gd * Gs * (((n.choose b : ℝ) * (b.choose (k ch.c.castSucc) : ℝ)) *
          (q ^ k ch.Y.castSucc) ^ b) := by ring
    _ ≤ Gd * Gs * (((n.choose (k ch.c.castSucc) : ℝ) *
          (n.choose (b - k ch.c.castSucc) : ℝ)) * (q ^ k ch.Y.castSucc) ^ b) := by gcongr
    _ = (∏ t : Fin m, (n.choose (k t.castSucc) : ℝ)) * (n.choose (k (Fin.last m)) : ℝ) *
          ((∏ t, (q ^ k (ch.sc.Y t).castSucc) ^ k t.castSucc) *
            (if ch.u = none then (q ^ k ch.Y.castSucc) ^ k (Fin.last m) else 1)) := by
        rw [show (∏ t : Fin m, (n.choose (k t.castSucc) : ℝ)) * (n.choose (k (Fin.last m)) : ℝ) *
          ((∏ t, (q ^ k (ch.sc.Y t).castSucc) ^ k t.castSucc) *
            (if ch.u = none then (q ^ k ch.Y.castSucc) ^ k (Fin.last m) else 1)) =
          (∏ t, s186gG1 ch n k t) * ((n.choose (k (Fin.last m)) : ℝ) *
            (if ch.u = none then (q ^ k ch.Y.castSucc) ^ k (Fin.last m) else 1)) by
          rw [← hG]; ring, hsplit]
        have hbR : b - k ch.c.castSucc = k (s186gRi ch) := by omega
        rw [hbR]
        have e1 : s186gG1 ch n k ch.c = (n.choose (k ch.c.castSucc) : ℝ) *
            (q ^ k ch.Y.castSucc) ^ k ch.c.castSucc := by unfold s186gG1; rw [hYc]
        rw [e1]
        cases hu : ch.u with
        | none =>
          rw [s186g_Ri_none hu] at hb ⊢
          simp only [if_true]
          rw [← hb, pow_add]
          ring
        | some u₀ =>
          rw [s186g_Ri_some hu] at hb ⊢
          have hk0 : k (Fin.last m) = 0 := by
            rcases hQ with h | h
            · rw [hu] at h; exact absurd h (by simp)
            · exact h
          obtain ⟨hu1, -, hu3, -, -⟩ := hsc.rem_some hu
          have hYu : ch.sc.Y u₀ = ch.Y := by
            simp [S184Scheme.Y, hu1, hu3, S186gScheme.Y]
          simp only [hk0, Nat.choose_zero_right, Nat.cast_one, reduceCtorEq, if_false, mul_one]
          have e2 : s186gG1 ch n k u₀ = (n.choose (k u₀.castSucc) : ℝ) *
              (q ^ k ch.Y.castSucc) ^ k u₀.castSucc := by unfold s186gG1; rw [hYu]
          rw [e2, ← hb, pow_add]
          ring

lemma s186g_Alc_le (hsc : S186gIs RF ch) (k : Fin (m + 1) → ℕ) :
    s186gAlc ch k ≤ s186gAl RF ch k := by
  classical
  rw [s186g_Al_eq_nat hsc]
  refine le_trans ?_ (Nat.le_add_right _ _)
  unfold s186gAlc s186gCh
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun t _ => ?_
  split_ifs with h
  · have : ch.sc.Y t = ch.c := by simp [S184Scheme.Y, h.1, h.2]
    rw [this, mul_comm]
  · exact Nat.zero_le _

/-- `Gs = ∏_{children} C(n, k_t) · q^{α_c}`. -/
lemma s186g_Gs_eq (k : Fin (m + 1) → ℕ) (n : ℕ) :
    ∏ t, (if ch.ChildC t then s186gG1 ch n k t else 1) =
      (∏ t ∈ s186gCh ch, (n.choose (k t.castSucc) : ℝ)) * (1 - 1 / 2 : ℝ) ^ s186gAlc ch k := by
  classical
  unfold s186gAlc s186gCh
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, Finset.prod_filter]
  refine Finset.prod_congr rfl fun t _ => ?_
  split_ifs with h
  · have : ch.sc.Y t = ch.c := by simp [S184Scheme.Y, h.1, h.2]
    unfold s186gG1; rw [this, ← pow_mul, mul_comm (k ch.c.castSucc)]
  · rfl

/-- **For the same seed**: `∏_a C(n, k_a) q^{α - α_c} ≥ Gd C(n,b) q^{k_Y b} C(b, k_c)
∏_{children} C(n, k_t)`. -/
theorem s186g_same_ge (hsc : S186gIs RF ch) (n : ℕ) {k : Fin (m + 1) → ℕ} {b : ℕ}
    (hb : k ch.c.castSucc + k (s186gRi ch) = b) (hQ : ch.u = none ∨ k (Fin.last m) = 0) :
    (∏ t, (if ¬ ch.InSub t then s186gG1 ch n k t else 1)) *
      ((n.choose b : ℝ) * ((1 - 1 / 2 : ℝ) ^ k ch.Y.castSucc) ^ b) *
      (b.choose (k ch.c.castSucc) : ℝ) * ∏ t ∈ s186gCh ch, (n.choose (k t.castSucc) : ℝ) ≤
      (∏ a, (n.choose (k a) : ℝ)) * (1 - 1 / 2 : ℝ) ^ (s186gAl RF ch k - s186gAlc ch k) := by
  have h := s186g_main_ge hsc n hb hQ
  rw [s186g_Gs_eq] at h
  have hle := s186g_Alc_le hsc k
  have hq : (1 - 1 / 2 : ℝ) ^ s186gAl RF ch k = (1 - 1 / 2 : ℝ) ^ (s186gAl RF ch k -
      s186gAlc ch k) * (1 - 1 / 2 : ℝ) ^ s186gAlc ch k := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [hq] at h
  have hpos : (0 : ℝ) < (1 - 1 / 2 : ℝ) ^ s186gAlc ch k := by positivity
  set A := ∏ t, (if ¬ ch.InSub t then s186gG1 ch n k t else 1)
  set B := ∏ t ∈ s186gCh ch, (n.choose (k t.castSucc) : ℝ)
  set Q := (1 - 1 / 2 : ℝ) ^ s186gAlc ch k
  set X := (n.choose b : ℝ) * ((1 - 1 / 2 : ℝ) ^ k ch.Y.castSucc) ^ b
  set Cb := (b.choose (k ch.c.castSucc) : ℝ)
  set P := ∏ a, (n.choose (k a) : ℝ)
  set R := (1 - 1 / 2 : ℝ) ^ (s186gAl RF ch k - s186gAlc ch k)
  have h2 : (A * X * Cb * B) * Q ≤ (P * R) * Q := by
    calc (A * X * Cb * B) * Q = A * (B * Q) * X * Cb := by ring
      _ ≤ P * (R * Q) := h
      _ = (P * R) * Q := by ring
  have this := le_of_mul_le_mul_right h2 hpos
  exact this

end Modal.GenSM
