import Maths.Random.S229SEPlan
import Maths.Random.S229SAsym

/-!
# S229SE: the assembly of Stage E (the book's Lemma 3 of Theorem 14.29)

The implications between the pieces of `S229SEPlan.lean` and Stage E of `S229SPlan.lean`:

* `s229se_ex_sq`: `E[Y₀²] = ∑_{t,t'} P(ℰ_t ∧ ℰ_{t'})` (fixed size);
* `s229se_split`: this sum is the diagonal + case (i) + case (ii) + case (iii) generic +
  case (iii) coincidences (fixed size); `s229se_diag`: the diagonal is `E[Y₀]`;
* `s229se_ex_Y0`: `E[Y₀] = N q` (fixed size, `2 ≤ m₀`, `4k ≤ n`; from Stage A's lemmas);
* `s229se_pair_of`: `Piece3Cond ∧ Piece3F ∧ Piece3Ratio → Piece3Pair`;
* `s229se_gen_of`: `Piece3Pair ∧ Piece3Count → Piece3G`;
* `s229se_stageE_of` (**the assembly**):
  `Piece1 ∧ Piece2 ∧ Piece3G ∧ Piece3C → s229s_StageE`;
* `s229se_stageE_of'`: the same with `Piece3G` replaced by `Cond`, `F`, `Ratio`, `Count`.

## Not formalised

Nothing in this file is left out; the pieces themselves are hypotheses here.
-/

namespace Modal.S229S

open Finset Real Filter Topology Modal.Random Modal.S228

variable {n : ℕ}

/-! ## Fixed size -/

/-- The event of a non-admissible triple is empty. -/
lemma s229se_not_Ev {k m0 : ℕ} {t : s229se_T n} (h : ¬ s229se_Adm t) (x : Fin n × Fin n → Bool) :
    ¬ s229se_Ev k m0 t x := fun hE => h ⟨hE.1.1, hE.1.2.1, hE.1.2.2.1⟩

lemma s229se_pp_zero {k m0 : ℕ} {t t' : s229se_T n} (h : ¬ (s229se_Adm t ∧ s229se_Adm t')) :
    s229se_pp k m0 t t' = 0 := by
  unfold s229se_pp pr
  refine Finset.sum_eq_zero fun x _ => if_neg fun hE => h ⟨?_, ?_⟩
  · by_contra h'; exact s229se_not_Ev h' x hE.1
  · by_contra h'; exact s229se_not_Ev h' x hE.2

lemma s229se_pp_nonneg (k m0 : ℕ) (t t' : s229se_T n) : 0 ≤ s229se_pp k m0 t t' := by
  unfold s229se_pp pr
  exact Finset.sum_nonneg fun x _ => by
    split_ifs
    · exact wt_nonneg (by norm_num) (by norm_num) x
    · exact le_refl 0

/-- `s229se_S` with any decidability instance. -/
lemma s229se_S_eq (n k m0 : ℕ) (P : s229se_T n → s229se_T n → Prop) [∀ t t', Decidable (P t t')] :
    s229se_S n k m0 P = ∑ t ∈ s229s_Trip n k, ∑ t' ∈ s229s_Trip n k,
      if P t t' then s229se_pp k m0 t t' else 0 := by
  unfold s229se_S
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
  split_ifs <;> rfl

/-- `E[Y₀²]` is the sum over all ordered pairs. -/
lemma s229se_ex_sq (n k m0 : ℕ) :
    ex (1 / 2) (fun x => s229s_Y0 n k m0 x ^ 2) = s229se_S n k m0 (fun _ _ => True) := by
  classical
  unfold ex s229se_S s229se_pp s229s_Y0 pr
  simp only [if_true]
  simp_rw [Finset.card_filter]
  push_cast
  simp_rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t' _ => Finset.sum_congr rfl fun x _ => ?_
  unfold s229se_Ev
  split_ifs <;> simp_all

/-- The split into the five classes. -/
lemma s229se_split (n k m0 i0 : ℕ) : s229se_S n k m0 (fun _ _ => True) =
    s229se_S n k m0 (fun t t' => t' = t) + s229se_S n k m0 s229se_Case1 +
      s229se_S n k m0 (s229se_Case2 i0) +
      s229se_S n k m0 (fun t t' => s229se_Case3 i0 t t' ∧ s229se_Gen t t') +
      s229se_S n k m0 (fun t t' => s229se_Case3 i0 t t' ∧ ¬ s229se_Gen t t') := by
  classical
  unfold s229se_S
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
  unfold s229se_Case1 s229se_Case2 s229se_Case3
  by_cases h1 : t' = t
  · subst h1; simp
  by_cases h2 : t'.1 = t.1
  · simp [h1, h2]
  by_cases h3 : i0 < (t.1 ∩ t'.1).card
  · have h3' : ¬ (t.1 ∩ t'.1).card ≤ i0 := by omega
    simp [h1, h2, h3, h3']
  have h3' : (t.1 ∩ t'.1).card ≤ i0 := by omega
  by_cases h4 : s229se_Gen t t'
  · simp [h1, h2, h3, h3', h4]
  · simp [h1, h2, h3, h3', h4]

/-- The diagonal is `E[Y₀]`. -/
lemma s229se_diag (n k m0 : ℕ) :
    s229se_S n k m0 (fun t t' => t' = t) = ex (1 / 2) (s229s_Y0 n k m0) := by
  classical
  unfold s229se_S s229s_Y0
  rw [s229sa_ex_card]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.sum_eq_single_of_mem t ht]
  swap
  · intro b _ hb; exact if_neg hb
  rw [if_pos rfl]
  unfold s229se_pp
  exact pr_congr fun x => and_self_iff

/-- `E[Y₀] = N q`. -/
lemma s229se_ex_Y0 {n k m0 : ℕ} (hm0 : 2 ≤ m0) (hn : 4 * k ≤ n) :
    ex (1 / 2) (s229s_Y0 n k m0) = s229se_N n k * s229se_q n k m0 := by
  classical
  unfold s229s_Y0
  rw [s229sa_ex_card, s229sa_trip_sum n k (s229se_q n k m0)]
  · rfl
  · rintro ⟨D, r, y⟩ ht
    have hk : D.card = k := (Finset.mem_filter.1 ht).2
    dsimp only
    split_ifs with h
    · exact s229sa_triple_Y hk h.1 h.2.1 h.2.2 hm0 hn
    · exact s229sa_pr_zero h _

lemma s229se_ex_nonneg (n k m0 : ℕ) : 0 ≤ ex (1 / 2) (s229s_Y0 n k m0) := by
  unfold ex
  exact Finset.sum_nonneg fun x _ => mul_nonneg (wt_nonneg (by norm_num) (by norm_num) x)
    (by unfold s229s_Y0; positivity)

lemma s229se_ex_mono {f g : (Fin n × Fin n → Bool) → ℝ} (h : ∀ x, f x ≤ g x) :
    ex (1 / 2) f ≤ ex (1 / 2) g := by
  unfold ex
  exact Finset.sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left (h x) (wt_nonneg (by norm_num) (by norm_num) x)

/-! ## Facts along `n*_k` -/

lemma s229se_m0_ge {k : ℕ} (hk : 1 ≤ k) : 2 ≤ s229s_m0 k := by
  rw [s229s_m0_eq hk]; omega

lemma s229se_four_k {k : ℕ} (hk : 1 ≤ k) : 4 * k ≤ s229s_n k := by
  show 4 * k ≤ k * 2 ^ (k + 1)
  have : 4 ≤ 2 ^ (k + 1) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  nlinarith

lemma s229se_k_le_pow {k : ℕ} (hk : 1 ≤ k) : k ≤ 2 ^ s229s_m0 k := by
  rw [s229s_m0_eq hk]
  calc k ≤ 2 ^ k := Nat.lt_two_pow_self.le
    _ ≤ 2 ^ (k + Nat.log 2 k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- `k 2^{-m₀} ≤ 2^{-k}`. -/
lemma s229se_k_half_m0 {k : ℕ} (hk : 1 ≤ k) : (k : ℝ) * (1 / 2) ^ s229s_m0 k ≤ (1 / 2) ^ k := by
  rw [s229s_m0_eq hk]
  have h1 : (k : ℝ) ≤ 2 ^ (Nat.log 2 k + 1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num) k).le
  have e : ((1 : ℝ) / 2) ^ (k + Nat.log 2 k + 1) =
      (1 / 2) ^ k * (1 / 2) ^ (Nat.log 2 k + 1) := by rw [← pow_add]; ring_nf
  rw [e]
  have h2 : (2 : ℝ) ^ (Nat.log 2 k + 1) * (1 / 2) ^ (Nat.log 2 k + 1) = 1 := by
    rw [← mul_pow]; norm_num
  have h3 : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
  have h4 : (0 : ℝ) ≤ (1 / 2) ^ (Nat.log 2 k + 1) := by positivity
  calc (k : ℝ) * ((1 / 2) ^ k * (1 / 2) ^ (Nat.log 2 k + 1))
      ≤ 2 ^ (Nat.log 2 k + 1) * ((1 / 2) ^ k * (1 / 2) ^ (Nat.log 2 k + 1)) := by gcongr
    _ = (1 / 2) ^ k := by rw [mul_comm ((1 / 2 : ℝ) ^ k), ← mul_assoc, h2, one_mul]

lemma s229se_half_pow_tendsto : Tendsto (fun k : ℕ => ((1 : ℝ) / 2) ^ k) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-! ## The implications -/

/-- Case (i) along `n*_k`. -/
lemma s229se_case1_of (h1 : s229se_Piece1) : ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
    ∀ᶠ k in atTop, s229se_Sk k s229se_Case1 ≤ δ k * s229se_EY k := by
  classical
  obtain ⟨C, hC⟩ := h1
  refine ⟨fun k => |C| * (1 / 2) ^ k, by simpa using s229se_half_pow_tendsto.const_mul |C|, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hrow := hC (s229s_n k) k (s229s_m0 k) (s229se_m0_ge hk) (s229se_k_le_pow hk)
    (s229se_four_k hk)
  unfold s229se_Sk s229se_S s229se_EY s229s_Y0
  rw [s229sa_ex_card, Finset.mul_sum]
  refine Finset.sum_le_sum fun t ht => (hrow t ht).trans ?_
  have hpr : 0 ≤ pr (1 / 2) (s229se_Ev k (s229s_m0 k) t) := by
    unfold pr
    exact Finset.sum_nonneg fun x _ => by
      split_ifs
      · exact wt_nonneg (by norm_num) (by norm_num) x
      · exact le_refl 0
  have hkm := s229se_k_half_m0 hk
  have e : C * k * (1 / 2 : ℝ) ^ s229s_m0 k = C * (k * (1 / 2) ^ s229s_m0 k) := by ring
  rw [e]
  refine mul_le_mul_of_nonneg_right ?_ hpr
  calc C * (k * (1 / 2 : ℝ) ^ s229s_m0 k) ≤ |C| * (k * (1 / 2) ^ s229s_m0 k) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    _ ≤ |C| * (1 / 2) ^ k := mul_le_mul_of_nonneg_left hkm (abs_nonneg C)

/-- `Cond`, `F` and `Ratio` give the pair bound. -/
theorem s229se_pair_of (hc : s229se_Piece3Cond) (hf : s229se_Piece3F)
    (hr : s229se_Piece3Ratio) : s229se_Piece3Pair := by
  obtain ⟨δ, hδ, hev⟩ := hr
  refine ⟨δ, hδ, ?_⟩
  have hpos : ∀ᶠ k in atTop, -1 < δ k :=
    hδ.eventually (lt_mem_nhds (by norm_num : (-1 : ℝ) < 0))
  filter_upwards [hev, hpos] with k hk hk1 t ht t' ht' hg h3
  by_cases hA : s229se_Adm t ∧ s229se_Adm t'
  · refine (hc _ k _ t t' hA.1 hA.2 hg).trans ((s229se_ex_mono fun x => ?_).trans
      (hk t ht t' ht' hA.1 hA.2 hg h3))
    unfold s229se_wH s229se_wX
    split_ifs with hx
    · exact hf _ t t' hA.1 hA.2 hg x hx.1 hx.2.1
    · exact le_refl 0
  · rw [s229se_pp_zero hA]
    have : 0 ≤ 1 + δ k := by linarith
    positivity

open Classical in
/-- One term of the generic sum. -/
lemma s229se_gen_term {k m0 i0 : ℕ} {c q : ℝ} (hc : 0 ≤ c) (t t' : s229se_T n)
    (h : s229se_Adm t → s229se_Adm t' → s229se_Gen t t' → s229se_Case3 i0 t t' →
      s229se_pp k m0 t t' ≤ c * 2 ^ ((t.1 ∩ t'.1).card ^ 2) * q ^ 2) :
    (if s229se_Case3 i0 t t' ∧ s229se_Gen t t' then s229se_pp k m0 t t' else 0) ≤
      c * q ^ 2 * (if s229se_Adm t ∧ s229se_Adm t' ∧ s229se_Case3 i0 t t' then
        (2 : ℝ) ^ ((t.1 ∩ t'.1).card ^ 2) else 0) := by
  by_cases hA : s229se_Adm t ∧ s229se_Adm t'
  · by_cases h3 : s229se_Case3 i0 t t'
    · rw [if_pos (show s229se_Adm t ∧ s229se_Adm t' ∧ s229se_Case3 i0 t t' from
        ⟨hA.1, hA.2, h3⟩)]
      split_ifs with hg
      · exact (h hA.1 hA.2 hg.2 h3).trans (le_of_eq (by ring))
      · have : (0 : ℝ) ≤ c * q ^ 2 * 2 ^ ((t.1 ∩ t'.1).card ^ 2) := by positivity
        exact this
    · rw [if_neg (show ¬ (s229se_Case3 i0 t t' ∧ s229se_Gen t t') from fun h => h3 h.1),
        if_neg (show ¬ (s229se_Adm t ∧ s229se_Adm t' ∧ s229se_Case3 i0 t t') from
          fun h => h3 h.2.2), mul_zero]
  · rw [if_neg (show ¬ (s229se_Adm t ∧ s229se_Adm t' ∧ s229se_Case3 i0 t t') from
      fun h => hA ⟨h.1, h.2.1⟩), mul_zero]
    split_ifs
    · exact (s229se_pp_zero hA).le
    · exact le_refl 0

open Classical in
/-- The generic sum at a fixed size. -/
lemma s229se_gen_fixed {k m0 i0 : ℕ} {c c' q : ℝ} (hc : 0 ≤ c)
    (h : ∀ t ∈ s229s_Trip n k, ∀ t' ∈ s229s_Trip n k, s229se_Adm t → s229se_Adm t' →
      s229se_Gen t t' → s229se_Case3 i0 t t' →
        s229se_pp k m0 t t' ≤ c * 2 ^ ((t.1 ∩ t'.1).card ^ 2) * q ^ 2)
    (hcount : (∑ t ∈ s229s_Trip n k, ∑ t' ∈ s229s_Trip n k,
      if s229se_Adm t ∧ s229se_Adm t' ∧ s229se_Case3 i0 t t' then
        (2 : ℝ) ^ ((t.1 ∩ t'.1).card ^ 2) else 0) ≤ c' * s229se_N n k ^ 2) :
    s229se_S n k m0 (fun t t' => s229se_Case3 i0 t t' ∧ s229se_Gen t t') ≤
      c * c' * (s229se_N n k * q) ^ 2 := by
  rw [s229se_S_eq]
  calc (∑ t ∈ s229s_Trip n k, ∑ t' ∈ s229s_Trip n k,
        if s229se_Case3 i0 t t' ∧ s229se_Gen t t' then s229se_pp k m0 t t' else 0)
      ≤ ∑ t ∈ s229s_Trip n k, ∑ t' ∈ s229s_Trip n k,
        c * q ^ 2 * (if s229se_Adm t ∧ s229se_Adm t' ∧ s229se_Case3 i0 t t' then
          (2 : ℝ) ^ ((t.1 ∩ t'.1).card ^ 2) else 0) :=
        Finset.sum_le_sum fun t ht => Finset.sum_le_sum fun t' ht' =>
          s229se_gen_term hc t t' (h t ht t' ht')
    _ = c * q ^ 2 * (∑ t ∈ s229s_Trip n k, ∑ t' ∈ s229s_Trip n k,
        if s229se_Adm t ∧ s229se_Adm t' ∧ s229se_Case3 i0 t t' then
          (2 : ℝ) ^ ((t.1 ∩ t'.1).card ^ 2) else 0) := by
        rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]
    _ ≤ c * q ^ 2 * (c' * s229se_N n k ^ 2) :=
        mul_le_mul_of_nonneg_left hcount (by positivity)
    _ = c * c' * (s229se_N n k * q) ^ 2 := by ring

/-- `Pair` and `Count` give the generic pairs of case (iii). -/
theorem s229se_gen_of (hp : s229se_Piece3Pair) (hc : s229se_Piece3Count) :
    s229se_Piece3G := by
  obtain ⟨δ, hδ, hev⟩ := hp
  obtain ⟨δ', hδ', hev'⟩ := hc
  refine ⟨fun k => δ k + δ' k + δ k * δ' k, by
    simpa using (hδ.add hδ').add (hδ.mul hδ'), ?_⟩
  have hpos : ∀ᶠ k in atTop, -1 < δ k :=
    hδ.eventually (lt_mem_nhds (by norm_num : (-1 : ℝ) < 0))
  filter_upwards [hev, hev', hpos, eventually_ge_atTop 1] with k hk hk' hk1 hk2
  have hEY : s229se_EY k = s229se_N (s229s_n k) k * s229se_q (s229s_n k) k (s229s_m0 k) :=
    s229se_ex_Y0 (s229se_m0_ge hk2) (s229se_four_k hk2)
  have h1 : 0 ≤ 1 + δ k := by linarith
  have := s229se_gen_fixed h1 (fun t ht t' ht' _ _ hg h3 => hk t ht t' ht' hg h3) hk'
  unfold s229se_Sk
  rw [hEY]
  exact this.trans (le_of_eq (by ring))

/-- **The assembly**: the four pieces give Stage E. -/
theorem s229se_stageE_of (h1 : s229se_Piece1) (h2 : s229se_Piece2) (h3 : s229se_Piece3G)
    (h4 : s229se_Piece3C) : s229s_StageE := by
  obtain ⟨δ1, hδ1, hev1⟩ := s229se_case1_of h1
  obtain ⟨δ2, hδ2, hev2⟩ := h2
  obtain ⟨δ3, hδ3, hev3⟩ := h3
  obtain ⟨δ4, hδ4, hev4⟩ := h4
  refine ⟨fun k => |δ1 k| + |δ2 k| + |δ3 k| + |δ4 k|, by
    simpa using ((hδ1.abs.add hδ2.abs).add hδ3.abs).add hδ4.abs, ?_⟩
  filter_upwards [hev1, hev2, hev3, hev4] with k e1 e2 e3 e4
  have hsq := s229se_ex_sq (s229s_n k) k (s229s_m0 k)
  rw [s229se_split _ _ _ (s229se_i0 k), s229se_diag] at hsq
  rw [hsq]
  unfold s229se_Sk at e1 e2 e3 e4
  unfold s229se_EY at e1 e3 e4
  set E := ex (1 / 2) (s229s_Y0 (s229s_n k) k (s229s_m0 k))
  have hE : 0 ≤ E := s229se_ex_nonneg _ _ _
  have hE2 : E ≤ 1 + E ^ 2 := by nlinarith [sq_nonneg (E - 1)]
  have a1 : δ1 k * E ≤ |δ1 k| * (1 + E ^ 2) :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) hE).trans
      (mul_le_mul_of_nonneg_left hE2 (abs_nonneg _))
  have a2 : δ2 k ≤ |δ2 k| := le_abs_self _
  have a3 : (1 + δ3 k) * E ^ 2 ≤ (1 + |δ3 k|) * E ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self (δ3 k)]) (sq_nonneg E)
  have a4 : δ4 k * E ^ 2 + δ4 k ≤ |δ4 k| * E ^ 2 + |δ4 k| := by
    have := mul_le_mul_of_nonneg_right (le_abs_self (δ4 k)) (sq_nonneg E)
    linarith [le_abs_self (δ4 k)]
  have hb : 0 ≤ |δ2 k| * E ^ 2 := by positivity
  nlinarith [abs_nonneg (δ1 k), abs_nonneg (δ2 k), abs_nonneg (δ3 k), abs_nonneg (δ4 k)]

/-- **The assembly**, with case (iii) generic split into its four parts. -/
theorem s229se_stageE_of' (h1 : s229se_Piece1) (h2 : s229se_Piece2)
    (hc : s229se_Piece3Cond) (hf : s229se_Piece3F) (hr : s229se_Piece3Ratio)
    (hn : s229se_Piece3Count) (h4 : s229se_Piece3C) : s229s_StageE :=
  s229se_stageE_of h1 h2 (s229se_gen_of (s229se_pair_of hc hf hr) hn) h4

end Modal.S229S
