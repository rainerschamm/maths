import Maths.Random.S230SigmaCond
import Maths.Random.S230Lim

/-!
# S230σ, part 3: a strengthened good configuration exists with probability `≥ e^{-36}/64`

Source: the monograph, chapter 14, proof of Theorem 14.37(b), (c) (`\stno{230}`). This file
repeats `Maths/Random/S230Moment.lean` and `S230Lim.lean` with the strengthened shape conditions
`s230sg_ShapeP` (Shape, KG, Bal with `sb = k/24`, N5, N6):

* `s230sg_Good s₀ s₁ sb ω`: the prescriptions of Theorem 229's configuration `ω`, (S3), and
  `s230sg_ShapeP`;
* `s230sg_good_maps`: **on the strengthened good event (with `s₀ = k - 15`, `s₁ = k + l + 17`,
  `sb = k/24`, `m = k + l + 1`, `1 ≤ l`, `6l + 120 ≤ k`) the frame maps onto the book's
  `𝓕_σ` for a sign pattern `σ`** (Lemma 1, `s230_partition`, with `s230sg_labs_eq`);
* `s230sg_pr_good`: `P(Good ω) ≥ π (1 - 2^{-(m-2)})^{n-k-m}/2` when the error terms are at
  most `1/4` each (the key error now includes `(k + m - 2)/sb²`);
* `s230sg_epsK_le`: with `w = 8192 (l + 32)` (instead of `4096 (l + 32)`) and `k ≥ 27648`
  the key error is at most `1/4` (`1/8 + 1/16` from the old terms, `1/16` from (Bal));
* `s230sg_W_pos`: `P(W ≠ 0) ≥ e^{-36}/64` for the number `W` of strengthened good
  configurations, for `l ≥ 64` (as `s230_W_pos`, which has `l ≥ 60`).
-/

namespace Modal.S230

open Finset Modal.Random Modal.S045 Modal.GenSM Modal.S229B Real

local notation "Dep" => Modal.Random.DependsOn

variable {n : ℕ}

/-- The strengthened good event of a configuration. -/
def s230sg_Good (s0 s1 : ℕ) (sb : ℝ) (ω : Fin 4 → Finset (Fin n)) (x : s230_St n) : Prop :=
  ∃ r y, ω 2 = {r} ∧ ω 3 = {y} ∧
    ((s229b_spec ω).Pre x ∧ ∀ v ∈ s230_T (ω 0) (ω 1) r y, s230_Gd (ω 0) (ω 1) v x) ∧
      s230sg_ShapeP (D := ω 0) (E0 := ω 1) (r := r) (y := y) s0 s1 sb x

section good

variable {k m : ℕ} {ω : Fin 4 → Finset (Fin n)}

/-- **On the strengthened good event the frame maps onto `𝓕_σ` for a sign pattern `σ`.** -/
theorem s230sg_good_maps {l : ℕ} (hω : ω ∈ s062Cfg n (s229b_sz k (k + l + 1))) (hl : 1 ≤ l)
    (hkl : 6 * l + 120 ≤ k) {x : s230_St n}
    (h : s230sg_Good (k - 15) (k + l + 17) ((k : ℝ) / 24) ω x) :
    ∃ σ, s230sg_IsSign σ ∧
      MapsOnto (fun u v : Fin n => x (u, v) = true) (s230_RF (s230_bookS σ)) := by
  obtain ⟨r, y, hr, hy, ⟨hP, hG⟩, hS, hK, hBal, h5, h6⟩ := h
  have hc := s230_cf hω hr hy
  have hB := s230_base hr hy hP hG
  have hD := s229b_card0 hω
  have hE : (ω 1).card = k + l - 1 := by rw [s229b_card1 hω]; omega
  obtain ⟨hσ, heq⟩ := s230sg_labs_eq hl hkl hD hE hB hK hBal h5 h6
  refine ⟨_, hσ, ?_⟩
  rw [← heq]
  exact (s230_partition hc hB hS).2

/-- The strengthened good event implies the event `F_ω` of Theorem 229. -/
lemma s230sg_good_holds {s0 s1 : ℕ} {sb : ℝ} {x : s230_St n} (h : s230sg_Good s0 s1 sb ω x) :
    (s229b_spec ω).Holds x := by
  obtain ⟨r, y, hr, hy, ⟨hP, hG⟩, -⟩ := h
  rw [s229b_holds_iff]
  refine ⟨hP, fun v hv ρ _ => ?_⟩
  have hvU : v ∉ s062U ω := (mem_sdiff.1 hv).2
  have hvT : v ∈ s230_T (ω 0) (ω 1) r y := by
    unfold s230_T; rw [← s230_U_eq hr hy]; exact mem_compl.2 hvU
  obtain ⟨d, hd, hx⟩ := (hG v hvT).1
  exact ⟨(v, d), by
    change (v, d) ∈ ({v} : Finset (Fin n)) ×ˢ ω 0
    exact mem_product.2 ⟨mem_singleton_self _, hd⟩, hx⟩

/-- **The probability of the strengthened good event.** -/
theorem s230sg_pr_good (hω : ω ∈ s062Cfg n (s229b_sz k m)) (hm : 2 ≤ m) {w : ℕ} (hw : 0 < w)
    (hkw : 16 * w ^ 2 ≤ k) (hmw : 16 * w ^ 2 ≤ m - 2) (s0 s1 : ℕ) {sb : ℝ} (hsb : 0 < sb)
    (hεK : 4 * (3 / 4 : ℝ) ^ k + 4 * (3 / 4 : ℝ) ^ (m - 2) +
      256 * ((s1 - s0 : ℕ) : ℝ) * (2 / w) + ((k : ℝ) + ((m - 2 : ℕ) : ℝ)) / sb ^ 2 +
      4 * ((k + (m - 2) : ℕ) : ℝ) * (7 / 8 : ℝ) ^ (m - 2) ≤ 1 / 4)
    (hε3 : 2048 * (((n - (k + m) : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ s1 *
        ((1 - (1 / 2 : ℝ) ^ k) * (1 - (1 / 2 : ℝ) ^ (m - 2))) ^ (n - (k + m) - 1)) +
      n * ((1 - (1 / 2 : ℝ) ^ k) * (1 - (1 / 2 : ℝ) ^ (m - 2)) - (1 / 2 : ℝ) ^ (s0 + 12)) ^
        (n - (k + m))) ≤
      ((1 - (1 / 2 : ℝ) ^ k) * (1 - (1 / 2 : ℝ) ^ (m - 2))) ^ (n - (k + m)) / 4) :
    s229b_pi n k m * (1 - (1 / 2 : ℝ) ^ (m - 2)) ^ (n - (k + m)) / 2 ≤
      pr (1 / 2) (s230sg_Good s0 s1 sb ω) := by
  obtain ⟨r, hr⟩ := card_eq_one.1 (s229b_card2 hω)
  obtain ⟨y, hy⟩ := card_eq_one.1 (s229b_card3 hω)
  have hc := s230_cf hω hr hy
  have hT := s230_card_T hω hm hr hy
  have hD := s229b_card0 hω
  have hE := s229b_card1 hω
  have hDE : (ω 0 ∪ ω 1).card = k + (m - 2) := by
    rw [card_union_of_disjoint hc.hDE, hD, hE]
  have hdepA := s230_dep_pre hω hr hy
  have hfail := s230sg_shape_fail hc (s229b_spec ω).Pre hdepA s0 s1 hw (by rw [hD]; exact hkw)
    (by rw [hE]; exact hmw) hsb
  have hbase := s230_pr_base hc (s229b_spec ω).Pre (hdepA.mono Set.sdiff_subset)
  unfold s230_eps3 at hfail
  have hg : s230_g (ω 0) (ω 1) = (1 - (1 / 2 : ℝ) ^ k) * (1 - (1 / 2 : ℝ) ^ (m - 2)) := by
    unfold s230_g; rw [hD, hE]
  rw [hT, hD, hE, hDE, hg] at hfail
  rw [hT] at hbase
  have hmul := s230_pr_pre_mul hω hm
  rw [hg] at hmul
  rw [hg] at hbase
  -- `P(Good) = P(B) - P(B ∧ ¬ Shape)`
  have hsum := s230_pr_or_disj
    (A := fun x : s230_St n => ((s229b_spec ω).Pre x ∧
      ∀ v ∈ s230_T (ω 0) (ω 1) r y, s230_Gd (ω 0) (ω 1) v x) ∧
        s230sg_ShapeP (D := ω 0) (E0 := ω 1) (r := r) (y := y) s0 s1 sb x)
    (B := fun x : s230_St n => ((s229b_spec ω).Pre x ∧
      ∀ v ∈ s230_T (ω 0) (ω 1) r y, s230_Gd (ω 0) (ω 1) v x) ∧
        ¬ s230sg_ShapeP (D := ω 0) (E0 := ω 1) (r := r) (y := y) s0 s1 sb x)
    (fun x ⟨h1, h2⟩ => h2.2 h1.2)
  rw [pr_congr (fun x : s230_St n => (by tauto :
    ((((s229b_spec ω).Pre x ∧ ∀ v ∈ s230_T (ω 0) (ω 1) r y, s230_Gd (ω 0) (ω 1) v x) ∧
        s230sg_ShapeP (D := ω 0) (E0 := ω 1) (r := r) (y := y) s0 s1 sb x) ∨
      (((s229b_spec ω).Pre x ∧ ∀ v ∈ s230_T (ω 0) (ω 1) r y, s230_Gd (ω 0) (ω 1) v x) ∧
        ¬ s230sg_ShapeP (D := ω 0) (E0 := ω 1) (r := r) (y := y) s0 s1 sb x)) ↔
    ((s229b_spec ω).Pre x ∧ ∀ v ∈ s230_T (ω 0) (ω 1) r y, s230_Gd (ω 0) (ω 1) v x))),
    hbase] at hsum
  have hgood : pr (1 / 2) (s230sg_Good s0 s1 sb ω) = pr (1 / 2) (fun x : s230_St n =>
      ((s229b_spec ω).Pre x ∧ ∀ v ∈ s230_T (ω 0) (ω 1) r y, s230_Gd (ω 0) (ω 1) v x) ∧
        s230sg_ShapeP (D := ω 0) (E0 := ω 1) (r := r) (y := y) s0 s1 sb x) := by
    refine pr_congr fun x => ⟨?_, fun h => ⟨r, y, hr, hy, h⟩⟩
    rintro ⟨r', y', hr', hy', h⟩
    have e1 : r' = r := by
      have := hr'.symm.trans hr; exact singleton_injective this
    have e2 : y' = y := by
      have := hy'.symm.trans hy; exact singleton_injective this
    rw [e1, e2] at h
    exact h
  rw [hgood]
  have hP0 : 0 ≤ pr (1 / 2) (s229b_spec ω).Pre := s230_pr_nonneg _
  -- arithmetic
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ, P = pr (1 / 2) (s229b_spec ω).Pre := ⟨_, rfl⟩
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ, G = ((1 - (1 / 2 : ℝ) ^ k) * (1 - (1 / 2 : ℝ) ^ (m - 2))) ^
    (n - (k + m)) := ⟨_, rfl⟩
  rw [← hPdef] at hsum hfail hmul hP0
  rw [← hGdef] at hsum hfail hmul hε3
  rw [← hmul]
  have hG0 : 0 ≤ G := by
    rw [hGdef]
    have h1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h2 : (1 / 2 : ℝ) ^ (m - 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact pow_nonneg (mul_nonneg (by linarith) (by linarith)) _
  have h1 := mul_le_mul_of_nonneg_left hεK (mul_nonneg hP0 hG0)
  have h2 := mul_le_mul_of_nonneg_left hε3 hP0
  linarith

end good

/-! ## The count -/

/-- `W`: the number of strengthened good configurations. -/
noncomputable def s230sg_W (n k m s0 s1 : ℕ) (sb : ℝ) (x : s230_St n) : ℝ :=
  gsm_W (s062Cfg n (s229b_sz k m)) (fun _ => (1 : ℝ)) (fun ω => s230sg_Good s0 s1 sb ω) x

lemma s230sg_W_nonneg (k m s0 s1 : ℕ) (sb : ℝ) (x : s230_St n) :
    0 ≤ s230sg_W n k m s0 s1 sb x :=
  gsm_W_nonneg (fun _ _ => zero_le_one) _ x

lemma s230sg_W_le_Y (k m s0 s1 : ℕ) (sb : ℝ) (x : s230_St n) :
    s230sg_W n k m s0 s1 sb x ≤ s229b_Y n k m x := by
  classical
  unfold s230sg_W s229b_Y gsm_W
  refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ zero_le_one
  unfold ind
  by_cases h : s230sg_Good s0 s1 sb ω x
  · simp only [h, s230sg_good_holds h, ↓reduceIte, le_refl]
  · simp only [h, ↓reduceIte]; split_ifs <;> norm_num

/-- **Paley–Zygmund** for `W`, with the second moment of `Y`. -/
theorem s230sg_pz (k m s0 s1 : ℕ) (sb : ℝ) :
    ex (1 / 2) (s230sg_W n k m s0 s1 sb) ^ 2 ≤
      ex (1 / 2) (fun x => s229b_Y n k m x ^ 2) *
        pr (1 / 2) (fun x => s230sg_W n k m s0 s1 sb x ≠ 0) := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  refine (gsm_pz hp hp1 (s230sg_W n k m s0 s1 sb)).trans ?_
  refine mul_le_mul_of_nonneg_right (ex_mono hp hp1 fun x => ?_) (pr_nonneg hp hp1 _)
  exact pow_le_pow_left₀ (s230sg_W_nonneg k m s0 s1 sb x) (s230sg_W_le_Y k m s0 s1 sb x) 2

/-- The first moment of `W`. -/
lemma s230sg_ex_W_ge {k m s0 s1 : ℕ} {sb c : ℝ}
    (h : ∀ ω ∈ s062Cfg n (s229b_sz k m), c ≤ pr (1 / 2) (s230sg_Good s0 s1 sb ω)) :
    ((s062Cfg n (s229b_sz k m)).card : ℝ) * c ≤ ex (1 / 2) (s230sg_W n k m s0 s1 sb) := by
  unfold s230sg_W
  rw [gsm_ex_W, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun ω hω => by rw [one_mul]; exact h ω hω

section lim

variable {k l j : ℕ}

/-- `2^30 (l + 32)² ≤ 2^l` for `l ≥ 64`. -/
lemma s230sg_log_big (l : ℕ) (hl : 64 ≤ l) : 2 ^ 30 * (l + 32) ^ 2 ≤ 2 ^ l := by
  induction l, hl using Nat.le_induction with
  | base => norm_num
  | succ l hl ih =>
    have h1 : (l + 1 + 32) ^ 2 ≤ 2 * (l + 32) ^ 2 := by nlinarith
    calc 2 ^ 30 * (l + 1 + 32) ^ 2 ≤ 2 ^ 30 * (2 * (l + 32) ^ 2) := Nat.mul_le_mul_left _ h1
      _ = 2 * (2 ^ 30 * (l + 32) ^ 2) := by ring
      _ ≤ 2 * 2 ^ l := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (l + 1) := by ring

/-- The key, (Bal) and N2, with `w = 8192 (l + 32)` and `sb = k/24`. -/
lemma s230sg_epsK_le (hk : 27648 ≤ k) (hl1 : 2 ^ l ≤ k) (hm : k + (l + 1) = j + 2)
    (h78 : (k : ℝ) * (7 / 8 : ℝ) ^ k ≤ 1 / 160) (hl0 : 1 ≤ l) :
    4 * (3 / 4 : ℝ) ^ k + 4 * (3 / 4 : ℝ) ^ (j + 2 - 2) +
      256 * ((k + l + 17 - (k - 15) : ℕ) : ℝ) * (2 / ((8192 * (l + 32) : ℕ) : ℝ)) +
      ((k : ℝ) + ((j + 2 - 2 : ℕ) : ℝ)) / ((k : ℝ) / 24) ^ 2 +
      4 * ((k + (j + 2 - 2) : ℕ) : ℝ) * (7 / 8 : ℝ) ^ (j + 2 - 2) ≤ 1 / 4 := by
  have hlk : l < k := lt_of_lt_of_le (Nat.lt_two_pow_self) hl1
  have hjk : k ≤ j := by omega
  have hj2 : j ≤ 2 * k := by omega
  simp only [Nat.add_sub_cancel]
  have e1 : k + l + 17 - (k - 15) = l + 32 := by omega
  rw [e1]
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hX0 : (0 : ℝ) < (7 / 8 : ℝ) ^ k := by positivity
  have h34 : (3 / 4 : ℝ) ^ k ≤ (7 / 8 : ℝ) ^ k :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) k
  have h34j : (3 / 4 : ℝ) ^ j ≤ (7 / 8 : ℝ) ^ k :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hjk).trans h34
  have h78j : (7 / 8 : ℝ) ^ j ≤ (7 / 8 : ℝ) ^ k :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hjk
  have hkj : (((k + j : ℕ)) : ℝ) ≤ 3 * k := by
    have : k + j ≤ 3 * k := by omega
    exact_mod_cast this
  have hmid : 256 * (((l + 32 : ℕ)) : ℝ) * (2 / ((8192 * (l + 32) : ℕ) : ℝ)) = 1 / 16 := by
    push_cast
    have : ((l : ℝ) + 32) ≠ 0 := by positivity
    field_simp
    norm_num
  rw [hmid]
  have hbal : ((k : ℝ) + (j : ℝ)) / ((k : ℝ) / 24) ^ 2 ≤ 1 / 16 := by
    have hk0 : (0 : ℝ) < k := by positivity
    have hkj' : (j : ℝ) ≤ 2 * k := by exact_mod_cast hj2
    have hkb : (27648 : ℝ) ≤ k := by exact_mod_cast hk
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have h4 : 4 * (((k + j : ℕ)) : ℝ) * (7 / 8 : ℝ) ^ j ≤ 12 * (k * (7 / 8 : ℝ) ^ k) := by
    have : (((k + j : ℕ)) : ℝ) * (7 / 8 : ℝ) ^ j ≤ 3 * k * (7 / 8 : ℝ) ^ k :=
      mul_le_mul hkj h78j (by positivity) (by positivity)
    linarith
  have h5 : (7 / 8 : ℝ) ^ k ≤ k * (7 / 8 : ℝ) ^ k := by nlinarith
  linarith

/-- **Some strengthened good configuration exists with probability at least `e^{-36}/64`.** -/
theorem s230sg_W_pos (hk : 27648 ≤ k) (hbig : 6144 * k ^ 6 ≤ 2 ^ k) (hl1 : 2 ^ l ≤ k)
    (hl2 : k < 2 ^ (l + 1)) (hl3 : (l + 1) ^ 2 ≤ k) (hl64 : 64 ≤ l)
    (h78 : (k : ℝ) * (7 / 8 : ℝ) ^ k ≤ 1 / 160) (hn : n = k * 2 ^ (k + 1)) :
    exp (-36) / 64 ≤ pr (1 / 2) (fun x =>
      s230sg_W n k (k + l + 1) (k - 15) (k + l + 17) ((k : ℝ) / 24) x ≠ 0) := by
  have hk64 : 64 ≤ k := le_trans (by norm_num) hk
  have hl : l + 1 ≤ k := le_trans (Nat.le_self_pow (by norm_num) _) hl3
  have hl8 : l + 8 ≤ k := by
    have : l + 8 ≤ (l + 1) ^ 2 := by nlinarith
    omega
  obtain ⟨j, hj⟩ : ∃ j, k + l + 1 = j + 2 := ⟨k + l - 1, by omega⟩
  obtain ⟨i0, hi0⟩ : ∃ i0, i0 + (l + 8) = k := ⟨k - (l + 8), by omega⟩
  rw [hj]
  have hm : k + (l + 1) = j + 2 := by omega
  have hjk : j + 2 ≤ 2 * k := by omega
  have hk1 : 1 ≤ k := by omega
  have hm2 : 2 ≤ j + 2 := by omega
  have hnn : 2 * k + (j + 2) ≤ n := by
    have : 4 ≤ 2 ^ (k + 1) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [hn]; nlinarith
  have hfirst := s229b_first (j := j) hk64 hbig hl1 hl3 hm hn
  have hc := s230_cprime (j := j) hk64 hl1 hl2 hm hn
  have hSA := s229b_SA_le (j := j) hk64 hbig hl1 hjk hn hi0
  have hKF := s229b_KF_le (j := j) hk64 hbig hl1 hl2 hjk hn hi0
  have hsec := s229b_second (n := n) hk1 hm2 hnn i0
  have hpz := s230sg_pz (n := n) k (j + 2) (k - 15) (k + l + 17) ((k : ℝ) / 24)
  -- every configuration is good with probability at least `π c'/2`
  have hw : 0 < 8192 * (l + 32) := by positivity
  have hkw : 16 * (8192 * (l + 32)) ^ 2 ≤ k := by
    calc 16 * (8192 * (l + 32)) ^ 2 = 2 ^ 30 * (l + 32) ^ 2 := by ring
      _ ≤ 2 ^ l := s230sg_log_big l hl64
      _ ≤ k := hl1
  have hmw : 16 * (8192 * (l + 32)) ^ 2 ≤ j + 2 - 2 := by omega
  have hgood : ∀ ω ∈ s062Cfg n (s229b_sz k (j + 2)),
      s229b_pi n k (j + 2) * (1 - (1 / 2 : ℝ) ^ (j + 2 - 2)) ^ (n - (k + (j + 2))) / 2 ≤
        pr (1 / 2) (s230sg_Good (k - 15) (k + l + 17) ((k : ℝ) / 24) ω) := fun ω hω =>
    s230sg_pr_good hω hm2 hw hkw hmw (k - 15) (k + l + 17) (by positivity)
      (s230sg_epsK_le hk hl1 hm h78 (by omega)) (s230_eps3_le hk64 hl1 hl2 hm hn)
  have hEW := s230sg_ex_W_ge hgood
  have hmm : (((j + 2) * (j + 2) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (j + 2 - 1) ≤ 1 := by
    have h1 : (j + 2) * (j + 2) ≤ 2 ^ (j + 2 - 1) := by
      have := s229b_sq_le_two_pow (j + 1) (by omega)
      calc (j + 2) * (j + 2) = (j + 1 + 1) ^ 2 := by ring
        _ ≤ 2 ^ (j + 1) := this
        _ = 2 ^ (j + 2 - 1) := by congr 1
    have h2 : (((j + 2) * (j + 2) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (j + 2 - 1) := by exact_mod_cast h1
    have h3 : (2 : ℝ) ^ (j + 2 - 1) * (1 / 2 : ℝ) ^ (j + 2 - 1) = 1 := by
      rw [← mul_pow]; norm_num
    have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ (j + 2 - 1) := by positivity
    nlinarith
  -- abbreviations
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = ((s062Cfg n (s229b_sz k (j + 2))).card : ℝ) := ⟨_, rfl⟩
  obtain ⟨pp, hπdef⟩ : ∃ pp : ℝ, pp = s229b_pi n k (j + 2) := ⟨_, rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = (1 - (1 / 2 : ℝ) ^ (j + 2 - 2)) ^ (n - (k + (j + 2))) :=
    ⟨_, rfl⟩
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ, P = pr (1 / 2) (fun x =>
    s230sg_W n k (j + 2) (k - 15) (k + l + 17) ((k : ℝ) / 24) x ≠ 0) := ⟨_, rfl⟩
  obtain ⟨S2, hS2def⟩ : ∃ S2 : ℝ, S2 = ex (1 / 2) (fun x => s229b_Y n k (j + 2) x ^ 2) :=
    ⟨_, rfl⟩
  obtain ⟨EW, hEWdef⟩ : ∃ EW : ℝ,
    EW = ex (1 / 2) (s230sg_W n k (j + 2) (k - 15) (k + l + 17) ((k : ℝ) / 24)) := ⟨_, rfl⟩
  obtain ⟨SA, hSAdef⟩ : ∃ SA : ℝ, SA = (((j + 2) * (j + 2) : ℕ) : ℝ) *
    s229b_SA n k (j + 2) i0 := ⟨_, rfl⟩
  obtain ⟨MM, hMMdef⟩ : ∃ MM : ℝ, MM = (((j + 2) * (j + 2) : ℕ) : ℝ) *
    (1 / 2 : ℝ) ^ (j + 2 - 1) := ⟨_, rfl⟩
  obtain ⟨KF, hKFdef⟩ : ∃ KF : ℝ, KF = s229b_KF n k (j + 2) i0 := ⟨_, rfl⟩
  rw [← hNdef, ← hπdef] at hfirst hsec hEW
  rw [← hcdef] at hc hEW
  rw [← hEWdef] at hEW hpz
  rw [← hPdef] at hpz ⊢
  rw [← hS2def] at hpz hsec
  rw [← hSAdef, ← hMMdef, ← hKFdef] at hsec
  rw [← hSAdef] at hSA
  rw [← hMMdef] at hmm
  rw [← hKFdef, ← hNdef] at hKF
  have hπ0 : 0 ≤ pp := by rw [hπdef]; exact s229b_pi_nonneg hk1
  have hN0 : 0 ≤ N := by rw [hNdef]; exact Nat.cast_nonneg _
  have hP0 : 0 ≤ P := by rw [hPdef]; exact pr_nonneg (by norm_num) (by norm_num) _
  have hc0 : 0 ≤ c := (exp_pos _).le.trans hc
  clear hNdef hπdef hcdef hPdef hS2def hSAdef hMMdef hKFdef hEWdef hgood
  have hS : S2 ≤ 3 * (N * pp) + 24 * (N * pp) ^ 2 := by
    have h1 : pp * (1 + MM + SA) ≤ 3 * pp := by nlinarith
    have h2 : pp ^ 2 * KF ≤ pp ^ 2 * (24 * N) := mul_le_mul_of_nonneg_left hKF (by positivity)
    calc S2 ≤ N * (pp * (1 + MM + SA) + pp ^ 2 * KF) := hsec
      _ ≤ N * (3 * pp + pp ^ 2 * (24 * N)) :=
          mul_le_mul_of_nonneg_left (by linarith) hN0
      _ = _ := by ring
  have hmain : (N * pp * (c / 2)) ^ 2 ≤ (3 * (N * pp) + 24 * (N * pp) ^ 2) * P := by
    calc (N * pp * (c / 2)) ^ 2 = (N * (pp * c / 2)) ^ 2 := by ring
      _ ≤ EW ^ 2 := pow_le_pow_left₀ (by positivity) hEW 2
      _ ≤ S2 * P := hpz
      _ ≤ _ := mul_le_mul_of_nonneg_right hS hP0
  have hfin := s229b_final (a := N * pp) (c := c / 2) (P := P) (e0 := exp (-4) / 4)
    (c0 := exp (-16) / 2) (by positivity) hfirst (by positivity) (by linarith) hmain
  refine le_trans ?_ hfin
  have he4 : exp (-4) ≤ 1 / 13 := by
    rw [exp_neg, one_div]
    refine inv_anti₀ (by norm_num) ?_
    have := Real.quadratic_le_exp_of_nonneg (x := 4) (by norm_num)
    linarith
  have he36 : exp (-36) = exp (-4) * exp (-16) ^ 2 := by
    rw [← exp_natCast_mul, ← exp_add]; norm_num
  have hpos : 0 < exp (-4) := exp_pos _
  have hpos16 : 0 < exp (-16) := exp_pos _
  rw [le_div_iff₀ (by positivity), he36]
  have : exp (-4) * exp (-16) ^ 2 / 64 * (3 + 24 * (exp (-4) / 4)) ≤
      exp (-4) * exp (-16) ^ 2 / 64 * 4 :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  nlinarith [this]
end lim

end Modal.S230
