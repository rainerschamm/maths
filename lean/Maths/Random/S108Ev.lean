import Maths.Random.S108Sharp
import Maths.Random.S108Thr

/-!
# S108: one set and one gap — the configurations that are not thin

The reduction of the bound `C(k) · 2 W'(k)` of `good_union'` (with the extra pairs `Dx`) to the
sum `sharp_total` over a sub-box: the reserved pairs and the pairs of the free points are bounded
on the configurations that are not thin, the free points are summed out (each hangs on its
partner), and the remaining sizes lie in the sub-box.
-/

-- closes a goal of `frPairs_sum`
set_option hygiene false in
macro "s108cl" : tactic => `(tactic| first
  | exact huu' rfl | exact hfu hu2 | exact hfu' hu1 | exact hfu hu1 | exact hfu' hu2
  | exact huu' (by assumption) | exact huu' (Eq.symm (by assumption)))

namespace Modal.Random

open Finset
open scoped Nat

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {V : Type*} [Fintype V] [DecidableEq V] {RF : V → V → Prop} [DecidableRel RF]

namespace S108V

variable {d : S108D V} {p : ℝ} {S : Finset V} (hd : S108V RF p S d)
include hd

lemma fr_nf {u : V} (hu : u ∈ d.Fr) : u ∉ s088Forced RF S :=
  hd.cap_nf (hd.fr u hu).2.2.1.2.2.1

lemma fp_nf {u : V} (hu : u ∈ d.Fr) : d.fp u ∉ s088Forced RF S :=
  hd.cap_nf (hd.fr u hu).2.2.1.2.1

lemma fp_ne {u : V} (hu : u ∈ d.Fr) : d.fp u ≠ u := (hd.fr u hu).2.2.1.1

/-- `W' = Wn · q^{∑_{Dx}}`. -/
lemma W'_eq (n : ℕ) (k : V → ℕ) :
    d.W' RF S p n k = d.Wn RF S p n k * (1 - p) ^ (∑ e ∈ d.Dx, k e.1 * k e.2) := by
  unfold S108D.W' S108D.Wn
  rw [Finset.sum_union hd.dp_dx_disj, pow_add]; ring

/-- The pairs of the free points, point by point. -/
lemma frPairs_sum (k : V → ℕ) :
    ∑ e ∈ d.frPairs, k e.1 * k e.2 =
      ∑ u ∈ d.Fr, (2 * k (d.fp u) * k u + k u * k u) := by
  unfold S108D.frPairs
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun u hu => ?_
    have hne := hd.fp_ne hu
    rw [Finset.sum_insert (by simp [hne, Ne.symm hne]), Finset.sum_insert (by simp [hne]),
      Finset.sum_singleton]
    ring
  · intro u hu u' hu' huu'
    have hu1 : u ∈ d.Fr := hu
    have hu2 : u' ∈ d.Fr := hu'
    rw [Function.onFun, Finset.disjoint_left]
    intro e h1 h2
    have hfu := (hd.fr u hu1).1
    have hfu' := (hd.fr u' hu2).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h <;>
      simp only [Prod.ext_iff] at h <;> obtain ⟨h1, h2⟩ := h
    all_goals subst_vars
    all_goals s108cl

/-- `Wn` does not decrease when the sizes of the free points are lowered (to at least `1`). -/
lemma Wn_mono {n : ℕ} {k k' : V → ℕ} (hk : ∀ v, v ∉ d.Fr → k v = k' v)
    (hk' : ∀ v ∈ d.Fr, k' v ≤ k v) (hp0 : 0 < p) (hp1 : p < 1) :
    d.Wn RF S p n k ≤ d.Wn RF S p n k' := by
  have hle : ∀ v, k' v ≤ k v := fun v => by
    by_cases h : v ∈ d.Fr
    · exact hk' v h
    · rw [hk v h]
  have hq0 : 0 ≤ 1 - p := by linarith
  have hq1 : 1 - p ≤ 1 := by linarith
  unfold S108D.Wn
  have h1 : (1 - p) ^ (∑ cu ∈ d.Dp RF, k cu.1 * k cu.2) ≤
      (1 - p) ^ (∑ cu ∈ d.Dp RF, k' cu.1 * k' cu.2) :=
    pow_le_pow_of_le_one hq0 hq1 (Finset.sum_le_sum fun e _ =>
      Nat.mul_le_mul (hle _) (hle _))
  have h2 : ∏ t ∈ d.Rp RF S, Real.exp (-(n * (1 - p) ^ k t)) =
      ∏ t ∈ d.Rp RF S, Real.exp (-(n * (1 - p) ^ k' t)) :=
    Finset.prod_congr rfl fun t ht => by
      rw [hk t fun h => hd.fr_nf h (Finset.mem_sdiff.1 ht).1]
  have h3 : ∏ tu ∈ d.PinsG RF S, (1 - (1 - p) ^ k tu.2) ^ k tu.1 =
      ∏ tu ∈ d.PinsG RF S, (1 - (1 - p) ^ k' tu.2) ^ k' tu.1 :=
    Finset.prod_congr rfl fun e he => by
      obtain ⟨hS1, hpd, -, -, hc⟩ := hd.pinsG_mem he
      have h2' : e.2 ∉ d.Fr := fun h => hd.fr_not_pd h hpd
      have h1' : e.1 ∉ d.Fr := by
        intro h
        rcases hc with ⟨-, hf | hc⟩ | ⟨t, ht, he1, -⟩
        · exact hd.fr_nf h hf
        · exact hd.fr_not_lf h (hd.coupled_leaf hc).1
        · rw [he1] at h
          exact hd.fr_not_lf h (hd.ML_lf (hd.leaves_ML ht (hd.rep_mem ht)))
      rw [hk _ h1', hk _ h2']
  rw [h2, h3]
  have h0 : 0 ≤ ∏ t ∈ d.Rp RF S, Real.exp (-(n * (1 - p) ^ k' t)) :=
    Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
  have h0' : 0 ≤ ∏ tu ∈ d.PinsG RF S, (1 - (1 - p) ^ k' tu.2) ^ k' tu.1 :=
    Finset.prod_nonneg fun tu _ => pow_nonneg (by
      have := pow_le_one₀ (n := k' tu.2) hq0 hq1; linarith) _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 h0) h0'

end S108V

section reduce

variable {V : Type*} [Fintype V] [DecidableEq V] {RF : V → V → Prop} [DecidableRel RF]

/-- The sizes with the free points set to `c`. -/
def s108setFr (Fr : Finset V) (c : ℕ) (k : V → ℕ) : V → ℕ := fun v => if v ∈ Fr then c else k v

/-- Reindexing: the sums over the boxes with the coordinates in `F` fixed to `0` and to `1`. -/
lemma s108_reindex (F : Finset V) (B : V → Finset ℕ) (G : (V → ℕ) → ℝ) :
    ∑ k ∈ Fintype.piFinset (fun v => if v ∈ F then {0} else B v), G (s108setFr F 1 k) =
      ∑ k ∈ Fintype.piFinset (fun v => if v ∈ F then {1} else B v), G k := by
  refine Finset.sum_nbij' (s108setFr F 1) (s108setFr F 0) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Fintype.mem_piFinset] at hk ⊢
    intro v
    by_cases hv : v ∈ F <;> simp [s108setFr, hv] <;> simpa [hv] using hk v
  · intro k hk
    simp only [Fintype.mem_piFinset] at hk ⊢
    intro v
    by_cases hv : v ∈ F <;> simp [s108setFr, hv] <;> simpa [hv] using hk v
  · intro k hk
    simp only [Fintype.mem_piFinset] at hk
    funext v
    by_cases hv : v ∈ F
    · have := hk v; simp [hv] at this; simp [s108setFr, hv, this]
    · simp [s108setFr, hv]
  · intro k hk
    simp only [Fintype.mem_piFinset] at hk
    funext v
    by_cases hv : v ∈ F
    · have := hk v; simp [hv] at this; simp [s108setFr, hv, this]
    · simp [s108setFr, hv]
  · intro k _
    congr 1

namespace S108V

variable {d : S108D V} {p : ℝ} {S : Finset V} (hd : S108V RF p S d)
include hd

set_option maxHeartbeats 1000000 in
open Classical in
/-- **The reduction to `sharp_total`.** For a predicate `𝒩` on the sizes ("not thin") that
forces the window `θ ≤ n q^k` at the leaves of `CB`, `k ≥ J + 1` at the jointly forced paid
points, bounds the reserved pairs by `εR` and the free points (summed on their partners) by
`gF`, the sum of `good_union'` is at most `εR gF^{|Fr|} n^{-|Fr|}` times the sum of `Wn` over
the sub-box. -/
theorem reduce (hp0 : 0 < p) (hp1 : p < 1) {n K1 b J : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ b)
    (hK1 : 1 ≤ K1) {θ Dj εR gF : ℝ}
    (𝒩 : (V → ℕ) → Prop) [DecidablePred 𝒩]
    (hεR : 0 ≤ εR) (hgF : 0 ≤ gF)
    (hNcb : ∀ k, 𝒩 k → ∀ v ∈ d.CBL, θ ≤ n * (1 - p) ^ k v)
    (hNjf : ∀ k, 𝒩 k → ∀ v ∈ d.JF, J + 1 ≤ k v)
    (hNfr : ∀ k, 𝒩 k → ∀ u ∈ d.Fr, θ ≤ n * (1 - p) ^ k (d.fp u) ∧ θ ≤ n * (1 - p) ^ k u ∧
      (n : ℝ) * (1 - p) ^ k (d.fp u) * (1 - p) ^ k u < Dj)
    (hNrs : ∀ k, 𝒩 k → (1 - p) ^ (∑ e ∈ d.Rs, k e.1 * k e.2) ≤ εR)
    (hF : ∀ u ∈ d.Fr, ∀ y, ∑ x ∈ d.box RF S K1 b u,
      (if θ ≤ n * (1 - p) ^ y ∧ θ ≤ n * (1 - p) ^ x ∧ (n : ℝ) * (1 - p) ^ y * (1 - p) ^ x < Dj
        then (n.choose x : ℝ) * (1 - p) ^ (2 * y * x + x * x) else 0) ≤ gF) :
    ∑ k ∈ Fintype.piFinset (d.box RF S K1 b),
        (∏ v, (n.choose (k v) : ℝ)) * (if 𝒩 k then 2 * d.W' RF S p n k else 0) ≤
      εR * (gF ^ d.Fr.card / (n : ℝ) ^ d.Fr.card) *
        ∑ k ∈ Fintype.piFinset (fun v => (d.box RF S K1 b v).filter fun x =>
          (v ∈ d.CBL → θ ≤ n * (1 - p) ^ x) ∧ (v ∈ d.JF → J + 1 ≤ x) ∧ (v ∈ d.Fr → x = 1)),
          (∏ v, (n.choose (k v) : ℝ)) * (2 * d.Wn RF S p n k) := by
  set q := 1 - p with hq
  have hq0 : 0 ≤ q := by linarith
  have hq1 : q ≤ 1 := by linarith
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  set box := d.box RF S K1 b with hbox
  set Bx' : V → Finset ℕ := fun v => (box v).filter fun x =>
    (v ∈ d.CBL → θ ≤ n * q ^ x) ∧ (v ∈ d.JF → J + 1 ≤ x) with hBx'
  set cond : ℕ → ℕ → Prop := fun y x =>
    θ ≤ n * q ^ y ∧ θ ≤ n * q ^ x ∧ (n : ℝ) * q ^ y * q ^ x < Dj with hcond
  set f : V → ℕ → ℕ → ℝ := fun _ x y =>
    if cond y x then (n.choose x : ℝ) * q ^ (2 * y * x + x * x) else 0 with hf
  have hf0 : ∀ u x y, 0 ≤ f u x y := fun u x y => by
    simp only [hf]; split_ifs <;> positivity
  have hWn0 : ∀ k, 0 ≤ d.Wn RF S p n k := fun k => by
    unfold S108D.Wn
    refine mul_nonneg (mul_nonneg (pow_nonneg hq0 _) (Finset.prod_nonneg fun _ _ =>
      (Real.exp_pos _).le)) (Finset.prod_nonneg fun e _ => pow_nonneg ?_ _)
    have := pow_le_one₀ (n := k e.2) hq0 hq1
    linarith
  set Cn : (V → ℕ) → ℝ := fun k => ∏ v ∈ univ.filter (fun v => v ∉ d.Fr), (n.choose (k v) : ℝ)
    with hCn
  set G : (V → ℕ) → ℝ := fun k => Cn k * (2 * d.Wn RF S p n (s108setFr d.Fr 1 k)) with hG
  have hCsplit : ∀ k : V → ℕ, (∏ v, (n.choose (k v) : ℝ)) =
      Cn k * ∏ u ∈ d.Fr, (n.choose (k u) : ℝ) := fun k => by
    rw [hCn, ← Finset.prod_filter_mul_prod_filter_not univ (fun v => v ∉ d.Fr)]
    congr 1
    refine Finset.prod_congr (by ext v; simp) fun _ _ => rfl
  have hCn0 : ∀ k, 0 ≤ Cn k := fun k => Finset.prod_nonneg fun _ _ => by positivity
  have hG0 : ∀ k, 0 ≤ G k := fun k => by
    have := hWn0 (s108setFr d.Fr 1 k)
    exact mul_nonneg (hCn0 k) (by positivity)
  -- the sizes in the box are positive at the free points
  have hpos : ∀ k ∈ Fintype.piFinset box, ∀ u ∈ d.Fr, 1 ≤ k u := fun k hk u hu =>
    hd.bx_pos hK1 (Bx := box) (fun v => le_rfl) (hd.fr_S hu)
      (hd.not_ML_of_nf (hd.fr_nf hu)) _ (Fintype.mem_piFinset.1 hk u)
  -- the sum over `Dx`
  have hDx : ∀ k : V → ℕ, ∑ e ∈ d.Dx, k e.1 * k e.2 =
      ∑ e ∈ d.Rs, k e.1 * k e.2 + ∑ u ∈ d.Fr, (2 * k (d.fp u) * k u + k u * k u) := by
    intro k
    rw [← hd.frPairs_sum k]
    unfold S108D.Dx
    rcases hd.res with h | ⟨h, -⟩
    · rw [h]; simp
    · have : d.frPairs = ∅ := by simp [S108D.frPairs, h]
      rw [this]; simp
  -- step 1: pointwise
  have hpt : ∀ k ∈ Fintype.piFinset box,
      (∏ v, (n.choose (k v) : ℝ)) * (if 𝒩 k then 2 * d.W' RF S p n k else 0) ≤
        εR * (if k ∈ Fintype.piFinset Bx' then G k * ∏ u ∈ d.Fr, f u (k u) (k (d.fp u))
          else 0) := by
    intro k hk
    by_cases hN : 𝒩 k
    · have hkB : k ∈ Fintype.piFinset Bx' := by
        rw [Fintype.mem_piFinset]
        intro v
        exact Finset.mem_filter.2 ⟨Fintype.mem_piFinset.1 hk v,
          fun h => hNcb k hN v h, fun h => hNjf k hN v h⟩
      rw [if_pos hN, if_pos hkB, hd.W'_eq, hDx, pow_add, hCsplit]
      have hf : ∀ u ∈ d.Fr, (n.choose (k u) : ℝ) * q ^ (2 * k (d.fp u) * k u + k u * k u) =
          f u (k u) (k (d.fp u)) := fun u hu => by
        simp only [hf, hcond, if_pos (hNfr k hN u hu)]
      have hfr : (∏ u ∈ d.Fr, (n.choose (k u) : ℝ)) *
          q ^ (∑ u ∈ d.Fr, (2 * k (d.fp u) * k u + k u * k u)) =
          ∏ u ∈ d.Fr, f u (k u) (k (d.fp u)) := by
        rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl hf
      have hW : d.Wn RF S p n k ≤ d.Wn RF S p n (s108setFr d.Fr 1 k) :=
        hd.Wn_mono (fun v hv => by simp [s108setFr, hv])
          (fun v hv => by simp only [s108setFr, hv, ↓reduceIte]; exact hpos k hk v hv) hp0 hp1
      have hR := hNrs k hN
      have hR0 : 0 ≤ q ^ (∑ e ∈ d.Rs, k e.1 * k e.2) := pow_nonneg hq0 _
      have hF0 : 0 ≤ ∏ u ∈ d.Fr, f u (k u) (k (d.fp u)) :=
        Finset.prod_nonneg fun u _ => hf0 u _ _
      calc Cn k * (∏ u ∈ d.Fr, (n.choose (k u) : ℝ)) * (2 * (d.Wn RF S p n k *
            (q ^ (∑ e ∈ d.Rs, k e.1 * k e.2) *
              q ^ (∑ u ∈ d.Fr, (2 * k (d.fp u) * k u + k u * k u)))))
          = q ^ (∑ e ∈ d.Rs, k e.1 * k e.2) * ((Cn k * (2 * d.Wn RF S p n k)) *
            ((∏ u ∈ d.Fr, (n.choose (k u) : ℝ)) *
              q ^ (∑ u ∈ d.Fr, (2 * k (d.fp u) * k u + k u * k u)))) := by ring
        _ ≤ εR * ((Cn k * (2 * d.Wn RF S p n (s108setFr d.Fr 1 k))) *
            ∏ u ∈ d.Fr, f u (k u) (k (d.fp u))) := by
          rw [hfr]
          refine mul_le_mul hR (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (by linarith) (hCn0 k)) hF0) (mul_nonneg (mul_nonneg (hCn0 k)
              (by have := hWn0 k; linarith)) hF0) hεR
    · rw [if_neg hN, mul_zero]
      refine mul_nonneg hεR ?_
      split_ifs
      · exact mul_nonneg (hG0 k) (Finset.prod_nonneg fun u _ => hf0 u _ _)
      · exact le_rfl
  have hBx'sub : ∀ v, Bx' v ⊆ box v := fun v => Finset.filter_subset _ _
  have hpiSub : Fintype.piFinset Bx' ⊆ Fintype.piFinset box := fun k hk =>
    Fintype.mem_piFinset.2 fun v => hBx'sub v (Fintype.mem_piFinset.1 hk v)
  -- step 2: the hang of the free points
  have hGD : ∀ k k' : V → ℕ, (∀ v, v ∉ d.Fr → k v = k' v) → G k = G k' := by
    intro k k' h
    have h1 : Cn k = Cn k' := Finset.prod_congr rfl fun v hv => by
      rw [h v (Finset.mem_filter.1 hv).2]
    have h2 : s108setFr d.Fr 1 k = s108setFr d.Fr 1 k' := by
      funext v; by_cases hv : v ∈ d.Fr <;> simp [s108setFr, hv, h v]
    simp only [hG, h1, h2]
  have hhang := s090_hang Bx' d.Fr d.fp (fun u hu h => (hd.fr u hu).1 h) f (fun _ _ => gF)
    hf0 (fun _ _ => hgF) (fun u hu y => le_trans (Finset.sum_le_sum_of_subset_of_nonneg
      (hBx'sub u) fun x _ _ => hf0 u x y) (hF u hu y)) G hG0 hGD
  -- step 3: the reindexing
  have hre := s108_reindex d.Fr Bx' (fun k => Cn k * (2 * d.Wn RF S p n k))
  have hGset : ∀ k, G k = Cn (s108setFr d.Fr 1 k) * (2 * d.Wn RF S p n (s108setFr d.Fr 1 k)) :=
    fun k => by
      simp only [hG]
      congr 1
      exact Finset.prod_congr rfl fun v hv => by
        simp [s108setFr, (Finset.mem_filter.1 hv).2]
  have hbox1 : (fun v => if v ∈ d.Fr then ({1} : Finset ℕ) else Bx' v) =
      (fun v => (d.box RF S K1 b v).filter fun x =>
        (v ∈ d.CBL → θ ≤ n * (1 - p) ^ x) ∧ (v ∈ d.JF → J + 1 ≤ x) ∧ (v ∈ d.Fr → x = 1)) := by
    funext v
    by_cases hv : v ∈ d.Fr
    · have hCBL : v ∉ d.CBL := fun h => hd.fr_not_lf hv (Finset.mem_filter.1 h).1
      have hJF : v ∉ d.JF := fun h => hd.fr_not_pd hv (hd.jf_sub h)
      have h1 : 1 ∈ d.box RF S K1 b v := by
        have hML := hd.not_ML_of_nf (hd.fr_nf hv)
        have hR : v ∉ d.Reps := fun h => hML (hd.reps_ML h)
        simp [S090Data.box, hR, hML, s088gBx, hd.fr_S hv, hd.fr_nf hv, hb]
      ext x
      simp only [hv, ↓reduceIte, Finset.mem_singleton, Finset.mem_filter, hCBL, hJF,
        false_imp_iff, true_and, forall_const]
      constructor
      · rintro rfl; exact ⟨h1, rfl⟩
      · exact fun h => h.2
    · ext x
      simp [hv, hBx', hq, hbox]
  have hCfin : ∀ k ∈ Fintype.piFinset (fun v => if v ∈ d.Fr then ({1} : Finset ℕ) else Bx' v),
      Cn k = (∏ v, (n.choose (k v) : ℝ)) / (n : ℝ) ^ d.Fr.card := fun k hk => by
    rw [hCsplit, eq_div_iff (by positivity)]
    have : ∏ u ∈ d.Fr, (n.choose (k u) : ℝ) = (n : ℝ) ^ d.Fr.card := by
      rw [← Finset.prod_const]
      refine Finset.prod_congr rfl fun u hu => ?_
      have := Fintype.mem_piFinset.1 hk u
      simp only [hu, ↓reduceIte, Finset.mem_singleton] at this
      rw [this]; simp
    rw [this]
  calc _ ≤ ∑ k ∈ Fintype.piFinset box, εR * (if k ∈ Fintype.piFinset Bx' then
          G k * ∏ u ∈ d.Fr, f u (k u) (k (d.fp u)) else 0) := Finset.sum_le_sum hpt
    _ = εR * ∑ k ∈ Fintype.piFinset Bx', G k * ∏ u ∈ d.Fr, f u (k u) (k (d.fp u)) := by
        rw [← Finset.mul_sum, ← Finset.sum_filter]
        congr 2
        ext k
        simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨hpiSub h, h⟩⟩
    _ ≤ εR * ∑ k ∈ Fintype.piFinset (fun v => if v ∈ d.Fr then {0} else Bx' v),
          G k * ∏ u ∈ d.Fr, gF := mul_le_mul_of_nonneg_left hhang hεR
    _ = εR * gF ^ d.Fr.card * ∑ k ∈ Fintype.piFinset (fun v => if v ∈ d.Fr then {0} else
          Bx' v), Cn (s108setFr d.Fr 1 k) * (2 * d.Wn RF S p n (s108setFr d.Fr 1 k)) := by
        rw [Finset.prod_const, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hGset]; ring
    _ = εR * gF ^ d.Fr.card * ∑ k ∈ Fintype.piFinset (fun v => if v ∈ d.Fr then
          ({1} : Finset ℕ) else Bx' v), Cn k * (2 * d.Wn RF S p n k) := by rw [hre]
    _ = εR * gF ^ d.Fr.card * ∑ k ∈ Fintype.piFinset (fun v => if v ∈ d.Fr then
          ({1} : Finset ℕ) else Bx' v),
          (∏ v, (n.choose (k v) : ℝ)) / (n : ℝ) ^ d.Fr.card * (2 * d.Wn RF S p n k) := by
        refine congrArg (fun x => εR * gF ^ d.Fr.card * x) ?_
        exact Finset.sum_congr rfl fun k hk => by rw [hCfin k hk]
    _ = _ := by
        rw [hbox1, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring

end S108V

end reduce

end Modal.Random

/-!
# S108: one set that is sharply bounded in the refined sense, one gap

`s108_j_gen`: the probability that the clusters of a refined set `S` (data `d`, `S108V`)
form a configuration satisfying (N1)–(N4) is at most `2/n` plus the bound of `sharp_total`
times `2 εR gF^{|Fr|} n^{-|Fr|}`: bad configurations (`s088_bad`), thin configurations
(`s108_thin_total`), and the good configurations that are not thin (`good_union'`, `reduce`,
`sharp_total`).
-/

namespace Modal.Random

open Finset Filter Topology
open scoped Nat

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {V : Type*} [Fintype V] [DecidableEq V] {RF : V → V → Prop} [DecidableRel RF]

namespace S108V

variable {d : S108D V} {p : ℝ} {S : Finset V} (hd : S108V RF p S d)
include hd

set_option maxHeartbeats 2000000 in
open Classical in
theorem j_gen (hp0 : 0 < p) (hp1 : p < 1) {n b B' K1 ks K A s J : ℕ}
    {τ μ c0 L Lc θ Dj εR gF : ℝ}
    (hn1 : 1 ≤ n) (hb : 1 ≤ b) (hK1 : 1 ≤ K1) (hn : (n : ℝ) = Real.exp (s088ω p * L))
    (hτK1 : (n : ℝ) * (1 - p) ^ K1 ≤ τ) (hτlow : ∀ k < K1, τ < n * (1 - p) ^ k) (hτ0 : 0 ≤ τ)
    (hMb : Fintype.card V * b ≤ n) (hMbr : (Fintype.card V : ℝ) * b ≤ n / 2)
    (hbM : 2 ≤ Fintype.card V * b) (hωL : 2 * Real.log 2 ≤ s088ω p * L)
    (hfac : (Fintype.card V : ℝ) * (Fintype.card V * b) * (τ / n) ≤ Real.log 2)
    (hT1 : (((n : ℝ) + 1) ^ b) ^ Fintype.card V *
      Real.exp (-(p ^ (2 * Fintype.card V) * τ * (((n : ℝ) - Fintype.card V * b) / n))) ≤ 1 / n)
    (Cs : Finset V) (hCs : ∀ l ∈ Cs, s108CapLarge RF S l)
    (JPs : Finset (V × V)) (hJPs : ∀ tu ∈ JPs, tu.1 ∈ S ∧ tu.2 ∈ S ∧ tu.1 ≠ tu.2 ∧
      ¬ s108Missed RF S tu.1 tu.2)
    (hJPnML : ∀ tu ∈ JPs, tu.1 ∉ d.ML ∧ tu.2 ∉ d.ML)
    (hθ : Real.exp 2 * θ ≤ (B' + 1 : ℕ))
    (hB : 2 * Fintype.card V * b * s088ω p * L ≤ B')
    (hD : 2 * Fintype.card V * b * s088ω p * L ≤ p ^ (2 * Fintype.card V) * Dj / 2)
    (hCBL : d.CBL ⊆ Cs)
    (hJF : ∀ u ∈ d.JF, ∃ t ∈ Cs, (t, u) ∈ JPs) (hθJ : Dj ≤ θ * (1 - p) ^ J) (hθ0 : 0 ≤ θ)
    (hFrC : ∀ u ∈ d.Fr, d.fp u ∈ Cs ∧ u ∈ Cs ∧ (d.fp u, u) ∈ JPs)
    (hεR : 0 ≤ εR) (hgF : 0 ≤ gF)
    (hNrs : ∀ k : V → ℕ, ((∀ l ∈ Cs, θ ≤ n * (1 - p) ^ k l) ∧
      (∀ tu ∈ JPs, (n : ℝ) * (1 - p) ^ k tu.1 * (1 - p) ^ k tu.2 < Dj)) →
      (1 - p) ^ (∑ e ∈ d.Rs, k e.1 * k e.2) ≤ εR)
    (hF : ∀ u ∈ d.Fr, ∀ y, ∑ x ∈ d.box RF S K1 b u,
      (if θ ≤ n * (1 - p) ^ y ∧ θ ≤ n * (1 - p) ^ x ∧ (n : ℝ) * (1 - p) ^ y * (1 - p) ^ x < Dj
        then (n.choose x : ℝ) * (1 - p) ^ (2 * y * x + x * x) else 0) ≤ gF)
    (hCB : ∀ x : ℕ, θ ≤ n * (1 - p) ^ x → x ≤ ks)
    (hK : 1 ≤ K) (hKA : K - A ≤ K1)
    (hks : (n : ℝ) * (1 - p) ^ ks ≤ K1 / Real.exp 2)
    (h4 : (n : ℝ) * (1 - p) ^ K1 * (1 - p) ^ K1 ≤ 1 / 4)
    (hμ : μ = n * Real.exp (-Real.log (1 / (1 - p)) * K) / K) (hμ1 : 1 ≤ μ)
    (hμ2 : μ ≤ 2 * Real.exp (Real.log (1 / (1 - p))))
    (hs : ∀ t ∈ d.R0 \ d.Cp, Real.exp (-Real.log (1 / (1 - p)) * s) ≤ d.ρc p t)
    (hL : 1 ≤ L) (hc0 : 0 ≤ c0) (hAL : Real.log (1 / (1 - p)) * A ≤ c0 * Real.log L)
    (hKbig : Real.log (2 * Real.exp (Real.log (1 / (1 - p)))) +
      2 * Real.log (1 / (1 - p)) * A + 1 ≤
        min (Real.log (1 / (1 - p)) ^ 2 / (2 * (s + 1))) (Real.log (1 / (1 - p)) / 2) * K)
    (hLc : 0 ≤ Lc) (hkL : ∀ k : ℕ, 1 ≤ (n : ℝ) * (1 - p) ^ k → (k : ℝ) ≤ Lc) :
    prob p (fun E : Config n => ∃ P ∈ s088Configs n b S,
        s088Ev RF S P B' E ∧ s090N4 RF S P E) ≤
      2 / n + 2 * εR * gF ^ d.Fr.card *
        ((∏ t ∈ d.R0 \ d.Cp, d.Xc RF S p K1 ks t * Real.exp (K * Real.log (1 / d.ρc p t)) *
          s090C87 (Real.log (1 / (1 - p))) s c0 L) *
        (∏ u ∈ d.Pd, ∑ x ∈ (d.box RF S K1 b u).filter (fun x =>
            (u ∈ d.CBL → θ ≤ n * (1 - p) ^ x) ∧ (u ∈ d.JF → J + 1 ≤ x) ∧ (u ∈ d.Fr → x = 1)),
          d.fP RF S p n K1 u x * ((Lc + 1) * (1 / (1 - p) ^ x) ^ Lc + Real.exp 1) ^ d.ccnt u)) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  set M := Fintype.card V with hMdef
  set q := 1 - p with hq
  have hq0 : 0 ≤ q := by linarith
  have hq1 : q ≤ 1 := by linarith
  set 𝒩 : (V → ℕ) → Prop := fun k => (∀ l ∈ Cs, θ ≤ n * q ^ k l) ∧
    (∀ tu ∈ JPs, (n : ℝ) * q ^ k tu.1 * q ^ k tu.2 < Dj) with h𝒩
  set cfg := s088Configs n b S with hcfg
  set bad := cfg.filter (fun P => ¬ ∀ t ∈ s088Forced RF S, K1 ≤ (P t).card) with hbad
  set good := cfg.filter (fun P => (∀ t ∈ s088Forced RF S, K1 ≤ (P t).card) ∧
    𝒩 (fun t => (d.Phi P t).card)) with hgood
  -- the bad configurations
  have hbadp : prob p (fun E : Config n => ∃ P ∈ bad, s088Ev RF S P B' E) ≤ 1 / n := by
    refine (prob_exists_le hp0.le hp1.le _ _).trans ?_
    refine le_trans ?_ hT1
    calc ∑ P ∈ bad, prob p (s088Ev RF S P B') ≤ ∑ _P ∈ cfg,
          Real.exp (-(p ^ (2 * M) * τ * (((n : ℝ) - M * b) / n))) := by
          refine le_trans (Finset.sum_le_sum fun P hP => ?_)
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ => (Real.exp_pos _).le)
          obtain ⟨hPc, hPb⟩ := Finset.mem_filter.1 hP
          push Not at hPb
          obtain ⟨t, ht, hkt⟩ := hPb
          exact s088_bad RF hp0 hp1 hτ0 hτlow hMb hPc ht hkt
      _ = cfg.card * Real.exp (-(p ^ (2 * M) * τ * (((n : ℝ) - M * b) / n))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (s088_configs_card n b S) (Real.exp_pos _).le
  -- the thin configurations
  have hthin := s108_thin_total RF hp0 hp1 hn hbM hωL hMbr Cs hCs JPs hJPs hθ hB hD
  -- the sizes of `Φ P` at the points of `Cs` and `JPs`
  have hnML : ∀ v ∈ Cs, v ∉ d.ML := fun v hv => hd.not_ML_of_nf (hd.cap_nf (hCs v hv))
  have hev : ∀ E : Config n, (∃ P ∈ cfg, s088Ev RF S P B' E ∧ s090N4 RF S P E) →
      (∃ P ∈ bad, s088Ev RF S P B' E) ∨
      ((∃ P ∈ cfg, ((∃ l ∈ Cs, (n : ℝ) * q ^ (P l).card < θ) ∨
        (∃ tu ∈ JPs, Dj ≤ (n : ℝ) * q ^ (P tu.1).card * q ^ (P tu.2).card)) ∧
        s088Ev RF S P B' E) ∨
      ∃ P ∈ good, s088Ev RF S P B' E ∧ s090N4 RF S P E) := by
    rintro E ⟨P, hP, hEv, hN4⟩
    by_cases hg : ∀ t ∈ s088Forced RF S, K1 ≤ (P t).card
    · by_cases hth : (∃ l ∈ Cs, (n : ℝ) * q ^ (P l).card < θ) ∨
          (∃ tu ∈ JPs, Dj ≤ (n : ℝ) * q ^ (P tu.1).card * q ^ (P tu.2).card)
      · exact Or.inr (Or.inl ⟨P, hP, hth, hEv⟩)
      · push Not at hth
        refine Or.inr (Or.inr ⟨P, Finset.mem_filter.2 ⟨hP, hg, ?_, ?_⟩, hEv, hN4⟩)
        · intro l hl
          simp only [hd.phi_eq P (hnML l hl)]
          exact hth.1 l hl
        · intro tu htu
          simp only [hd.phi_eq P (hJPnML tu htu).1, hd.phi_eq P (hJPnML tu htu).2]
          exact hth.2 tu htu
    · exact Or.inl ⟨P, Finset.mem_filter.2 ⟨hP, hg⟩, hEv⟩
  have hgoodp := hd.good_union' hp0 hp1 𝒩 (B' := B') (K1 := K1) (b := b) hτK1 hn1 hfac
  have hNjf : ∀ k, 𝒩 k → ∀ v ∈ d.JF, J + 1 ≤ k v := by
    intro k hk v hv
    obtain ⟨t, ht, htv⟩ := hJF v hv
    by_contra hlt
    push Not at hlt
    have h1 := hk.1 t ht
    have h2 := hk.2 _ htv
    have h3 : q ^ J ≤ q ^ k v := pow_le_pow_of_le_one hq0 hq1 (by omega)
    have h4 : θ * q ^ J ≤ (n : ℝ) * q ^ k t * q ^ k v := by
      have := mul_le_mul h1 h3 (pow_nonneg hq0 _) (by positivity)
      linarith
    simp only at h2
    linarith
  have hred := hd.reduce hp0 hp1 hn1 hb hK1 (J := J) (θ := θ) (Dj := Dj) 𝒩 hεR hgF
    (fun k hk v hv => hk.1 v (hCBL hv)) hNjf
    (fun k hk u hu => ⟨hk.1 _ (hFrC u hu).1, hk.1 _ (hFrC u hu).2.1, hk.2 _ (hFrC u hu).2.2⟩)
    hNrs hF
  set Bx : V → Finset ℕ := fun v => (d.box RF S K1 b v).filter fun x =>
    (v ∈ d.CBL → θ ≤ n * (1 - p) ^ x) ∧ (v ∈ d.JF → J + 1 ≤ x) ∧ (v ∈ d.Fr → x = 1) with hBx
  have hst := hd.sharp_total hp0 hp1 (Bx := Bx) (fun v => Finset.filter_subset _ _)
    (fun v hv x hx => by
      rw [Finset.mem_singleton]; exact (Finset.mem_filter.1 hx).2.2.2 hv)
    (fun v hv x hx => hCB x ((Finset.mem_filter.1 hx).2.1 hv))
    hn1 hK1 hK hKA hks h4 hμ hμ1 hμ2 hs hL hc0 hAL hKbig hLc hkL
  have hpow : (0 : ℝ) < (n : ℝ) ^ d.Fr.card := by positivity
  calc prob p (fun E : Config n => ∃ P ∈ cfg, s088Ev RF S P B' E ∧ s090N4 RF S P E)
      ≤ prob p (fun E : Config n => (∃ P ∈ bad, s088Ev RF S P B' E) ∨
          ((∃ P ∈ cfg, ((∃ l ∈ Cs, (n : ℝ) * q ^ (P l).card < θ) ∨
            (∃ tu ∈ JPs, Dj ≤ (n : ℝ) * q ^ (P tu.1).card * q ^ (P tu.2).card)) ∧
            s088Ev RF S P B' E) ∨
          ∃ P ∈ good, s088Ev RF S P B' E ∧ s090N4 RF S P E)) :=
        prob_mono hp0.le hp1.le hev
    _ ≤ 1 / n + (1 / n + ∑ k ∈ Fintype.piFinset (d.box RF S K1 b),
          (∏ v, (n.choose (k v) : ℝ)) * (if 𝒩 k then 2 * d.W' RF S p n k else 0)) := by
        refine (prob_or_le hp0.le hp1.le _ _).trans (add_le_add hbadp ?_)
        exact (prob_or_le hp0.le hp1.le _ _).trans (add_le_add hthin hgoodp)
    _ ≤ 1 / n + (1 / n + εR * (gF ^ d.Fr.card / (n : ℝ) ^ d.Fr.card) *
          ∑ k ∈ Fintype.piFinset Bx, (∏ v, (n.choose (k v) : ℝ)) * (2 * d.Wn RF S p n k)) := by
        gcongr
    _ ≤ 1 / n + (1 / n + εR * (gF ^ d.Fr.card / (n : ℝ) ^ d.Fr.card) *
          (2 * ((∏ t ∈ d.R0 \ d.Cp, d.Xc RF S p K1 ks t *
            Real.exp (K * Real.log (1 / d.ρc p t)) *
            s090C87 (Real.log (1 / (1 - p))) s c0 L) *
          (∏ u ∈ d.Pd, ∑ x ∈ Bx u, d.fP RF S p n K1 u x *
            ((Lc + 1) * (1 / (1 - p) ^ x) ^ Lc + Real.exp 1) ^ d.ccnt u) *
          (n : ℝ) ^ d.Fr.card))) := by
        gcongr
    _ = _ := by
        field_simp
        ring

end S108V

end Modal.Random

/-!
# S108: one refined set, one gap, with the thresholds of Theorem 88 for a constant `Mp`
-/

namespace Modal.Random

open Finset Filter Topology
open scoped Nat

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {V : Type*} [Fintype V] [DecidableEq V] {RF : V → V → Prop} [DecidableRel RF]

/-- The constant `C₁ = 4 M ω p^{-2M}` of `D = C₁ b L`. -/
noncomputable def s108C1 (p : ℝ) (M : ℕ) : ℝ := 4 * M * s088ω p / p ^ (2 * M)

/-- The constant of the gap `B' ≥ c_g (L b)⁴`. -/
noncomputable def s108cg (p : ℝ) (M J : ℕ) : ℝ :=
  Real.exp 2 * (s108C1 p M + 1) ^ 3 * Real.exp ((8 * J + 16) * s088ω p) * (1 / (1 - p)) ^ J

/-- The bound of a paid point. -/
noncomputable def s108Pf (RF : V → V → Prop) [DecidableRel RF] (d : S108D V) (S : Finset V)
    (p : ℝ) (n J : ℕ) (L τm : ℝ) (u : V) : ℝ :=
  (L + 4) ^ d.ccnt u * (if u ∈ d.JF then 2 * τm ^ (d.dcnt u * (J + 1)) * (n : ℝ) ^ (-((J : ℝ) + 1))
    else ((⌈s090gain (1 - p) (d.dcnt u - d.ccnt u) (d.pinCnt RF S u)⌉₊ : ℝ) + 2) *
      τm ^ (d.dcnt u * ⌈s090gain (1 - p) (d.dcnt u - d.ccnt u) (d.pinCnt RF S u)⌉₊) *
      τm ^ ((d.pinCnt RF S u : ℝ) * (Real.log (1 / (1 - (1 - p))) / Real.log (1 / (1 - p)))) *
      (n : ℝ) ^ (-s090gain (1 - p) (d.dcnt u - d.ccnt u) (d.pinCnt RF S u)))

namespace S108V

variable {d : S108D V} {p : ℝ} {S : Finset V} (hd : S108V RF p S d)
include hd

set_option maxHeartbeats 16000000 in
open Classical in
theorem j_sharp (hp0 : 0 < p) (hp1 : p < 1) (hMV : 1 ≤ Fintype.card V) {Mp : ℕ}
    (hMp : Fintype.card V ≤ Mp) (hM : 1 ≤ Mp)
    {n i i' : ℕ} (hj : i ≤ Mp) (hii : i + 1 ≤ i') (hn1 : 1 ≤ n)
    (hL4 : 4 ≤ s087L (1 - p) n) (hωL : 2 * Real.log 2 ≤ s088ω p * s087L (1 - p) n)
    (hcτ : s088cτ p Mp ≤ s087L (1 - p) n)
    (hε2 : ((Mp : ℝ) + 4) * Real.log (s087L (1 - p) n) / s088ω p ≤ s087L (1 - p) n / 2)
    (hτ1' : 1 ≤ 12 * Mp * s088ω p * s087L (1 - p) n ^ 2 / p ^ (2 * Mp))
    (hfac' : (Mp : ℝ) ^ 2 * s088bmax p Mp (s087L (1 - p) n) *
      (s088cτ p Mp * s087L (1 - p) n ^ (Mp + 3)) ≤ Real.log 2 * n)
    (hτn' : 2 * (s088cτ p Mp * s087L (1 - p) n ^ (Mp + 3)) ^ (Mp ^ 2) ≤ n)
    (hMb' : Mp * s088bmax p Mp (s087L (1 - p) n) ≤ n / 2)
    (hK : 1 ≤ s087K (1 - p) n)
    (hμ1 : 1 ≤ n * Real.exp (-s088ω p * s087K (1 - p) n) / s087K (1 - p) n)
    (hμ2 : n * Real.exp (-s088ω p * s087K (1 - p) n) / s087K (1 - p) n ≤
      2 * Real.exp (s088ω p))
    (hJF : ∀ u ∈ d.JF, s108JointForced RF S u)
    (J s c2 : ℕ) (hs : ∀ t ∈ d.R0 \ d.Cp, Real.exp (-s088ω p * s) ≤ d.ρc p t)
    (hbigs : Real.log (2 * Real.exp (s088ω p)) +
      2 * ((Mp : ℝ) + 4) * Real.log (s087L (1 - p) n) + 1 ≤
        min (s088ω p ^ 2 / (2 * (s + 1))) (s088ω p / 2) * s087K (1 - p) n)
    (h4τ : 4 * (s088cτ p Mp * s087L (1 - p) n ^ (Mp + 3)) ^ 2 ≤ n)
    (hτL : s087L (1 - p) n * Real.exp (2 * s088ω p) ≤
      12 * Mp * s088ω p * s087L (1 - p) n ^ 2 / p ^ (2 * Mp))
    (hc2 : (1 - p) ^ c2 * (4 * Real.exp (s088ω p + 2)) ≤ 1)
    (hgap : s108cg p (Fintype.card V) J * (s087L (1 - p) n * s088B p Mp n i) ^ 4 ≤
      s088B p Mp n i')
    (hDjL : Real.log (s108C1 p (Fintype.card V) * s088B p Mp n i * s087L (1 - p) n) /
      s088ω p ≤ s087L (1 - p) n / 4)
    (hLJ : 16 * ((J : ℝ) + 2) ≤ s087L (1 - p) n)
    (hD1 : 1 ≤ s108C1 p (Fintype.card V) * s088B p Mp n i * s087L (1 - p) n) :
    prob p (fun E : Config n => ∃ P ∈ s088Configs n (s088B p Mp n i) S,
        s088Ev RF S P (s088B p Mp n i') E ∧ s090N4 RF S P E) ≤
      2 / n + 2 * (if d.Rs = ∅ then 1 else (n : ℝ) ^ (-((J : ℝ) + 2))) *
        (Real.exp 1 * (n : ℝ) ^ (-((J : ℝ) + 2))) ^ d.Fr.card *
        ((∏ t ∈ d.R0 \ d.Cp, ((Fintype.card V : ℝ) + 2) ^ ((Fintype.card V + 2) * (c2 + 1)) *
          (s088cτ p Mp * s087L (1 - p) n ^ (Mp + 3)) ^ d.Gv.card * (n : ℝ) ^ (d.δ t) *
          s090C87 (s088ω p) s ((Mp : ℝ) + 4) (s087L (1 - p) n)) *
        ∏ u ∈ d.Pd, s108Pf RF d S p n J (s087L (1 - p) n)
          (s088cτ p Mp * s087L (1 - p) n ^ (Mp + 3)) u) := by
  set MV := Fintype.card V with hMVdef
  set M := Mp with hMdef
  set L := s087L (1 - p) n with hL
  set ω := s088ω p with hωdef
  have hω : 0 < ω := s088ω_pos hp0 hp1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn : (n : ℝ) = Real.exp (ω * L) := s088_n_eq hp0 hp1 hn1
  have hMpos : (1 : ℝ) ≤ M := by exact_mod_cast hM
  obtain ⟨hb3, hbmax, hBnext, hτ1, hτmax, hlogτ, hK1ge, hK1lt, hK11, hτeq, hτc1⟩ :=
    s088_param_facts hp0 hp1 hM hj hL4 hcτ hε2 hτ1'
  set b := s088B p M n i with hb
  set B' := s088B p M n i' with hB'
  set τ := s088τ p M n i with hτ
  set K1 := s088K1 p M n i with hK1
  set K := s087K (1 - p) n with hKdef
  set A := K - K1 with hA
  set μ := (n : ℝ) * Real.exp (-ω * K) / K with hμ
  set τm := s088cτ p M * L ^ (M + 3) with hτm
  have hq0 : (0 : ℝ) ≤ 1 - p := by linarith
  have hlogτ0 : 0 ≤ Real.log τ := Real.log_nonneg hτ1
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hLpos : 0 < L := by linarith
  have hτ0 : 0 ≤ τ := by linarith
  have hττm : τ ≤ τm := hτmax
  have hτK1 : (n : ℝ) * (1 - p) ^ K1 ≤ τ := by
    rw [s088_qpow hp1, hn, ← Real.exp_add]
    calc Real.exp (ω * L + -(ω * K1)) ≤ Real.exp (Real.log τ) := Real.exp_le_exp.2 (by
          have : L - K1 ≤ Real.log τ / ω := by linarith
          have := (le_div_iff₀' hω).1 this
          linarith)
      _ = τ := Real.exp_log (by linarith)
  have hτlow : ∀ k < K1, τ < n * (1 - p) ^ k := by
    intro k hk
    have hk' : (k : ℝ) < L - Real.log τ / ω := Nat.lt_ceil.1 hk
    rw [s088_qpow hp1, hn, ← Real.exp_add]
    calc τ = Real.exp (Real.log τ) := (Real.exp_log (by linarith)).symm
      _ < _ := Real.exp_lt_exp.2 (by
          have := (div_lt_iff₀' hω).1 (by linarith : Real.log τ / ω < L - k)
          linarith)
  have hbbm : (M : ℝ) * b ≤ M * s088bmax p M L := mul_le_mul_of_nonneg_left hbmax (by positivity)
  have hMbr : (M : ℝ) * b ≤ n / 2 := hbbm.trans hMb'
  have hMb : M * b ≤ n := by
    have : ((M * b : ℕ) : ℝ) ≤ n := by push_cast; linarith
    exact_mod_cast this
  have hfac : (M : ℝ) * (M * b) * (τ / n) ≤ Real.log 2 := by
    rw [show (M : ℝ) * (M * b) * (τ / n) = (M : ℝ) ^ 2 * b * τ / n by ring, div_le_iff₀ hnpos]
    refine le_trans ?_ hfac'
    have h1 : (M : ℝ) ^ 2 * b ≤ (M : ℝ) ^ 2 * s088bmax p M L :=
      mul_le_mul_of_nonneg_left hbmax (by positivity)
    exact mul_le_mul h1 hττm hτ0 (mul_nonneg (by positivity)
      (le_trans (Nat.cast_nonneg _) hbmax))
  have hLn : Real.log n = ω * L := by rw [hn, Real.log_exp]
  have hlogLω : Real.log L / ω ≤ L / 2 := by
    refine le_trans (div_le_div_of_nonneg_right ?_ hω.le) hε2
    nlinarith
  have hKle : (K : ℝ) ≤ L - Real.log L / ω := by
    have harg : 0 ≤ L - Real.log L / ω := by linarith
    have : (K : ℝ) = ⌊L - Real.log L / ω⌋₊ := by rw [hKdef, s087K, ← hL]; rfl
    rw [this]; exact Nat.floor_le harg
  have hKgt : L - Real.log L / ω < K + 1 := by
    have : (K : ℝ) = ⌊L - Real.log L / ω⌋₊ := by rw [hKdef, s087K, ← hL]; rfl
    rw [this]; exact Nat.lt_floor_add_one _
  have hKL : (K : ℝ) ≤ L := by have := div_nonneg hlogL0 hω.le; linarith
  have hKA : K - A ≤ K1 := by omega
  have hAL : ω * (A : ℝ) ≤ ((M : ℝ) + 4) * Real.log L := by
    rcases le_or_gt K K1 with h | h
    · have : A = 0 := by omega
      rw [this]; simp; positivity
    · have hAc : (A : ℝ) = K - K1 := by rw [hA, Nat.cast_sub h.le]
      rw [hAc]
      have h1 : (K : ℝ) - K1 ≤ Real.log τ / ω := by
        have := div_nonneg hlogL0 hω.le
        linarith
      have h2 := (le_div_iff₀' hω).1 h1
      linarith
  -- `K₁ ≤ K`
  have hK1K : K1 ≤ K := by
    have hτL' : L * Real.exp (2 * ω) ≤ τ := by
      refine hτL.trans ?_
      have : (12 : ℝ) * M * ω * L ^ 2 / p ^ (2 * M) = 4 * M * (3 * L) * ω * L / p ^ (2 * M) := by
        ring
      rw [this, hτ, s088τ]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have h4 : (0 : ℝ) ≤ 4 * M := by positivity
      have := mul_le_mul_of_nonneg_left hb3 h4
      have hωL : 0 ≤ ω * L := by positivity
      rw [← hωdef, ← hL]
      nlinarith
    have hlt : Real.log L + 2 * ω ≤ Real.log τ := by
      have := Real.log_le_log (by positivity) hτL'
      rwa [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at this
    have : (K1 : ℝ) < K + 1 := by
      have h1 : Real.log τ / ω ≥ Real.log L / ω + 2 := by
        rw [ge_iff_le, div_add' _ _ _ hω.ne', div_le_div_iff_of_pos_right hω]; linarith
      linarith
    exact_mod_cast (show K1 < K + 1 by exact_mod_cast this) |> Nat.lt_succ_iff.1
  -- `k* = K + c₂`
  have hK1half : L / 2 ≤ K1 := by
    have : Real.log τ / ω ≤ L / 2 := by
      refine le_trans (div_le_div_of_nonneg_right hlogτ hω.le) hε2
    linarith
  have hks : (n : ℝ) * (1 - p) ^ (K + c2) ≤ K1 / Real.exp 2 := by
    have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
    have hnqK : (n : ℝ) * (1 - p) ^ K ≤ 2 * Real.exp ω * K := by
      rw [s088_qpow hp1]
      have := hμ2
      rw [div_le_iff₀ hKpos] at this
      convert this using 2; rw [← hωdef]; ring_nf
    have hqc : (1 - p) ^ c2 ≤ 1 / (4 * Real.exp (ω + 2)) := by
      rw [le_div_iff₀ (by positivity)]; exact hc2
    calc (n : ℝ) * (1 - p) ^ (K + c2) = ((n : ℝ) * (1 - p) ^ K) * (1 - p) ^ c2 := by
          rw [pow_add]; ring
      _ ≤ (2 * Real.exp ω * K) * (1 / (4 * Real.exp (ω + 2))) :=
          mul_le_mul hnqK hqc (by positivity) (by positivity)
      _ = K / (2 * Real.exp 2) := by
          rw [Real.exp_add]; field_simp; ring
      _ ≤ K1 / Real.exp 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : (K : ℝ) ≤ 2 * K1 := by linarith
          nlinarith [Real.exp_pos 2]
  have h4 : (n : ℝ) * (1 - p) ^ K1 * (1 - p) ^ K1 ≤ 1 / 4 := by
    have hqK1 : (1 - p) ^ K1 ≤ τ / n := by rw [le_div_iff₀ hnpos]; linarith
    calc (n : ℝ) * (1 - p) ^ K1 * (1 - p) ^ K1 ≤ τ * (τ / n) :=
          mul_le_mul hτK1 hqK1 (by positivity) hτ0
      _ ≤ τm * (τm / n) := mul_le_mul hττm (div_le_div_of_nonneg_right hττm hnpos.le)
          (by positivity) (by linarith)
      _ ≤ 1 / 4 := by
          rw [mul_div_assoc', div_le_div_iff₀ hnpos (by norm_num)]; nlinarith
  -- the facts for `card V`
  have hMVM : (MV : ℝ) ≤ M := by exact_mod_cast hMp
  have hMV1 : (1 : ℝ) ≤ MV := by exact_mod_cast hMV
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hMbrV : (MV : ℝ) * b ≤ n / 2 := le_trans (mul_le_mul_of_nonneg_right hMVM hb0) hMbr
  have hMbV : MV * b ≤ n := by
    have : ((MV * b : ℕ) : ℝ) ≤ n := by push_cast; linarith
    exact_mod_cast this
  have hb12 : (12 : ℝ) ≤ b := by linarith only [hb3, hL4]
  have hb1 : 1 ≤ b := by exact_mod_cast (show (1 : ℝ) ≤ b by linarith)
  have hbMV : 2 ≤ MV * b := by
    have h12 : 12 ≤ b := by exact_mod_cast hb12
    calc 2 ≤ 1 * b := by omega
      _ ≤ MV * b := Nat.mul_le_mul_right _ hMV
  have hfacV : (MV : ℝ) * (MV * b) * (τ / n) ≤ Real.log 2 := by
    refine le_trans ?_ hfac
    have hτn0 : 0 ≤ τ / n := div_nonneg hτ0 hnpos.le
    have h1 : (MV : ℝ) * (MV * b) ≤ M * (M * b) :=
      mul_le_mul hMVM (mul_le_mul_of_nonneg_right hMVM hb0) (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_right h1 hτn0
  have hpM : p ^ (2 * M) ≤ p ^ (2 * MV) :=
    pow_le_pow_of_le_one hp0.le hp1.le (by omega)
  have hT1V : (((n : ℝ) + 1) ^ b) ^ MV *
      Real.exp (-(p ^ (2 * MV) * τ * (((n : ℝ) - MV * b) / n))) ≤ 1 / n := by
    refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))
      (s088_count_tiny hn hbMV hωL)
    have h1 : (1 : ℝ) / 2 ≤ ((n : ℝ) - MV * b) / n := by
      rw [le_div_iff₀ hnpos]; linarith
    have h2 : 4 * (MV : ℝ) * b * ω * L ≤ p ^ (2 * MV) * τ := by
      have : p ^ (2 * M) * τ ≤ p ^ (2 * MV) * τ := mul_le_mul_of_nonneg_right hpM hτ0
      have h3 : 4 * (MV : ℝ) * b * ω * L ≤ 4 * M * b * ω * L := by
        have : 0 ≤ b * ω * L := by positivity
        nlinarith
      linarith
    have h0 : 0 ≤ p ^ (2 * MV) * τ := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 h0]
  -- the window constants
  set C1 := s108C1 p MV with hC1
  set Dj := C1 * b * L with hDj
  set θ := (B' : ℝ) / Real.exp 2 with hθdef
  set q := 1 - p with hq
  have hq0' : 0 < q := by linarith
  have hqe : q = Real.exp (-ω) := s088_q_eq hp1
  have hC10 : 0 < C1 := by rw [hC1, s108C1]; positivity
  have hDj1 : 1 ≤ Dj := hD1
  have hbB : (b : ℝ) ≤ B' := by
    have := s088B_mono (p := p) (M := M) (n := n) hp0 hp1 hM (by linarith) (show i ≤ i' by omega)
    exact_mod_cast this
  have hLb1 : 1 ≤ L * b := by nlinarith
  have hθpos : 0 < θ := by
    rw [hθdef]; exact div_pos (by linarith) (Real.exp_pos 2)
  -- `θ / D ≥ e^{(8J+16)ω} q^{-J} D²`
  have hθD : Real.exp ((8 * J + 16) * ω) * (1 / q) ^ J * Dj ^ 2 ≤ θ / Dj := by
    have hg := hgap
    rw [s108cg, ← hωdef, ← hC1] at hg
    rw [le_div_iff₀ (by linarith), hθdef, le_div_iff₀ (Real.exp_pos 2)]
    have hC3 : C1 ^ 3 ≤ (C1 + 1) ^ 3 := pow_le_pow_left₀ hC10.le (by linarith) 3
    have hL3 : (L * b) ^ 3 ≤ (L * b) ^ 4 := pow_le_pow_right₀ hLb1 (by norm_num)
    have hE : 0 ≤ Real.exp ((8 * J + 16) * ω) * (1 / q) ^ J := by positivity
    calc Real.exp ((8 * J + 16) * ω) * (1 / q) ^ J * Dj ^ 2 * Dj * Real.exp 2
        = Real.exp 2 * C1 ^ 3 * Real.exp ((8 * J + 16) * ω) * (1 / q) ^ J * (L * b) ^ 3 := by
          rw [hDj]; ring
      _ ≤ Real.exp 2 * (C1 + 1) ^ 3 * Real.exp ((8 * J + 16) * ω) * (1 / q) ^ J *
            (L * b) ^ 4 := by gcongr
      _ ≤ B' := hg
  have hθJ : Dj ≤ θ * q ^ J := by
    have h1 : 1 ≤ Real.exp ((8 * J + 16) * ω) := Real.one_le_exp (by positivity)
    have hqJ : 0 < q ^ J := pow_pos hq0' J
    have h2 : (1 / q) ^ J * Dj ≤ θ / Dj := by
      refine le_trans ?_ hθD
      have : Dj ≤ Dj ^ 2 := by nlinarith
      have h0 : 0 ≤ (1 / q) ^ J := by positivity
      calc (1 / q) ^ J * Dj ≤ 1 * (1 / q) ^ J * Dj ^ 2 := by nlinarith
        _ ≤ _ := by gcongr
    rw [le_div_iff₀ (by linarith)] at h2
    have h3 : (1 / q) ^ J * q ^ J = 1 := by
      rw [← mul_pow, one_div, inv_mul_cancel₀ hq0'.ne', one_pow]
    nlinarith [mul_le_mul_of_nonneg_right h2 hqJ.le]
  have hm : 8 * ((J : ℝ) + 2) + 2 * (Real.log Dj / ω) ≤ Real.log (θ / Dj) / ω := by
    have h1 := Real.log_le_log (by positivity) hθD
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_exp, Real.log_pow, Real.log_pow, one_div, Real.log_inv, hqe, Real.log_exp] at h1
    rw [le_div_iff₀ hω]
    have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
    have : 2 * (Real.log Dj / ω) * ω = 2 * Real.log Dj := by field_simp
    push_cast at h1
    nlinarith
  -- the window of a joint pair
  have hqω : ∀ k : ℕ, q ^ k = Real.exp (-ω) ^ k := fun k => by rw [hqe]
  have hwin : ∀ x y : ℕ, θ ≤ n * q ^ x → θ ≤ n * q ^ y → (n : ℝ) * q ^ x * q ^ y < Dj →
      2 * ((J : ℝ) + 2) * L ≤ (x : ℝ) * y ∧ ((J : ℝ) + 2) * L ≤ (x : ℝ) ^ 2 + (y : ℝ) ^ 2 ∧
        2 * (Real.log Dj / ω) ≤ y ∧ L - Real.log Dj / ω ≤ (x : ℝ) + y := by
    intro x y hx hy hxy
    rw [hqω] at hx hy
    rw [hqω, hqω] at hxy
    exact s108_window hω hn hθpos hDj1 hx hy hxy hm (by rw [hDj]; exact hDjL) hLJ
  have hnJ : ∀ X : ℝ, 2 * ((J : ℝ) + 2) * L ≤ X →
      Real.exp (-(ω * X / 2)) ≤ (n : ℝ) ^ (-((J : ℝ) + 2)) := fun X hX => by
    rw [hn, ← Real.exp_mul]
    refine Real.exp_le_exp.2 ?_
    nlinarith
  -- the partners and the reserved pair
  set ptn : V → V := fun u => if h : s108JointForced RF S u then Classical.choose h.2 else u
    with hptn
  have hptn_spec : ∀ u ∈ d.JF, ptn u ≠ u ∧ s108CapLarge RF S (ptn u) ∧
      ¬ s108Missed RF S (ptn u) u := fun u hu => by
    have h := hJF u hu
    simp only [hptn, h, ↓reduceDIte]
    exact Classical.choose_spec h.2
  set rsP : Finset (V × V) := if h : ∃ t u, s108JointPair RF S t u ∧
      ((d.Rs = {(t, u)} ∧ ¬ RF t u) ∨ (d.Rs = {(t, t), (u, u)} ∧ ¬ RF t t ∧ ¬ RF u u))
    then {(Classical.choose h, Classical.choose (Classical.choose_spec h))} else ∅ with hrsP
  have hrsP_spec : ∀ e ∈ rsP, s108JointPair RF S e.1 e.2 ∧
      ((d.Rs = {(e.1, e.2)}) ∨ (d.Rs = {(e.1, e.1), (e.2, e.2)})) := by
    intro e he
    simp only [hrsP] at he
    split_ifs at he with h
    · rw [Finset.mem_singleton] at he
      subst he
      obtain ⟨hJ, hc⟩ := Classical.choose_spec (Classical.choose_spec h)
      exact ⟨hJ, hc.imp (fun h => h.1) (fun h => h.1)⟩
    · simp at he
  have hrsP_ne : d.Rs ≠ ∅ → rsP.Nonempty := by
    intro hR
    rcases hd.res with h | ⟨-, h⟩
    · exact absurd h hR
    · rw [hrsP, dif_pos h]; exact Finset.singleton_nonempty _
  set Cs : Finset V := d.CBL ∪ d.JF.image ptn ∪ d.Fr ∪ d.Fr.image d.fp ∪
    rsP.image Prod.fst ∪ rsP.image Prod.snd with hCs
  set JPs : Finset (V × V) := d.JF.image (fun u => (ptn u, u)) ∪
    d.Fr.image (fun u => (d.fp u, u)) ∪ rsP with hJPs
  have hCsCap : ∀ l ∈ Cs, s108CapLarge RF S l := by
    intro l hl
    simp only [hCs, Finset.mem_union, Finset.mem_image] at hl
    rcases hl with ((((hl | ⟨u, hu, rfl⟩) | hl) | ⟨u, hu, rfl⟩) | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩
    · obtain ⟨hlf, hcb⟩ := Finset.mem_filter.1 hl
      exact (hd.cb _ hcb).2.2.2.2.1 l (Finset.mem_filter.2 ⟨hlf, rfl⟩)
    · exact (hptn_spec u hu).2.1
    · exact (hd.fr l hl).2.2.1.2.2.1
    · exact (hd.fr u hu).2.2.1.2.1
    · exact (hrsP_spec e he).1.2.1
    · exact (hrsP_spec e he).1.2.2.1
  have hJPsP : ∀ tu ∈ JPs, tu.1 ∈ S ∧ tu.2 ∈ S ∧ tu.1 ≠ tu.2 ∧ ¬ s108Missed RF S tu.1 tu.2 ∧
      tu.1 ∉ d.ML ∧ tu.2 ∉ d.ML := by
    intro tu htu
    have hpdML : ∀ u ∈ d.Pd, u ∉ d.ML := fun u hu h => hd.lf_not_pd (hd.ML_lf h) hu
    simp only [hJPs, Finset.mem_union, Finset.mem_image] at htu
    rcases htu with (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) | htu
    · obtain ⟨hne, hc, hm'⟩ := hptn_spec u hu
      exact ⟨hc.1, hd.pd_S (hd.jf_sub hu), hne, hm', hd.not_ML_of_nf (hd.cap_nf hc),
        hpdML u (hd.jf_sub hu)⟩
    · obtain ⟨hne, hc1, hc2', hm'⟩ := (hd.fr u hu).2.2.1
      exact ⟨hc1.1, hc2'.1, hne, hm', hd.not_ML_of_nf (hd.cap_nf hc1),
        hd.not_ML_of_nf (hd.cap_nf hc2')⟩
    · obtain ⟨hne, hc1, hc2', hm'⟩ := (hrsP_spec tu htu).1
      exact ⟨hc1.1, hc2'.1, hne, hm', hd.not_ML_of_nf (hd.cap_nf hc1),
        hd.not_ML_of_nf (hd.cap_nf hc2')⟩
  -- the reserved pairs
  have hNrs : ∀ k : V → ℕ, ((∀ l ∈ Cs, θ ≤ n * q ^ k l) ∧
      (∀ tu ∈ JPs, (n : ℝ) * q ^ k tu.1 * q ^ k tu.2 < Dj)) →
      q ^ (∑ e ∈ d.Rs, k e.1 * k e.2) ≤
        (if d.Rs = ∅ then 1 else (n : ℝ) ^ (-((J : ℝ) + 2))) := by
    intro k hk
    by_cases hR : d.Rs = ∅
    · simp [hR]
    rw [if_neg hR]
    obtain ⟨e, he⟩ := hrsP_ne hR
    have h1 : θ ≤ n * q ^ k e.1 :=
      hk.1 _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)))
    have h2 : θ ≤ n * q ^ k e.2 := hk.1 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he))
    have h3 := hk.2 e (Finset.mem_union_right _ he)
    obtain ⟨hxy, hsq, -, -⟩ := hwin _ _ h1 h2 h3
    have hne := (hrsP_spec e he).1.1
    have hq' : ∀ m : ℕ, q ^ m = Real.exp (-(ω * m)) := fun m => by
      rw [hqe, ← Real.exp_natCast_mul]; ring_nf
    rcases (hrsP_spec e he).2 with hRs | hRs
    · rw [hRs, Finset.sum_singleton, hq']
      refine le_trans (Real.exp_le_exp.2 ?_) (hnJ ((k e.1 : ℝ) * k e.2) hxy)
      have : 0 ≤ ω * ((k e.1 : ℝ) * k e.2) := by positivity
      push_cast
      linarith
    · rw [hRs, Finset.sum_insert (by simp [Prod.ext_iff, hne]), Finset.sum_singleton, hq']
      refine le_trans (Real.exp_le_exp.2 ?_) (hnJ (2 * (((k e.1 : ℝ)) ^ 2 + (k e.2 : ℝ) ^ 2))
        (by linarith))
      apply le_of_eq
      push_cast
      ring
  -- the free points
  have hF : ∀ u ∈ d.Fr, ∀ y, ∑ x ∈ d.box RF S K1 b u,
      (if θ ≤ n * q ^ y ∧ θ ≤ n * q ^ x ∧ (n : ℝ) * q ^ y * q ^ x < Dj
        then (n.choose x : ℝ) * q ^ (2 * y * x + x * x) else 0) ≤
        Real.exp 1 * (n : ℝ) ^ (-((J : ℝ) + 2)) := by
    intro u hu y
    have hterm : ∀ x, (if θ ≤ n * q ^ y ∧ θ ≤ n * q ^ x ∧ (n : ℝ) * q ^ y * q ^ x < Dj
        then (n.choose x : ℝ) * q ^ (2 * y * x + x * x) else 0) ≤
        (n : ℝ) ^ (-((J : ℝ) + 2)) * ((1 : ℝ) ^ x / (x ! : ℝ)) := by
      intro x
      split_ifs with hc
      · obtain ⟨h1, h2, h3⟩ := hc
        have h3' : (n : ℝ) * q ^ x * q ^ y < Dj := by rw [mul_right_comm]; exact h3
        obtain ⟨hxy, -, hy2, hs⟩ := hwin x y h2 h1 h3'
        have hf := s110_free_term hω hn (kt := y) (ku := x) (by linarith) hy2
        rw [← hqe] at hf
        have hk0 : (0 : ℝ) < x ! := by exact_mod_cast Nat.factorial_pos x
        have hX : 2 * ((J : ℝ) + 2) * L ≤ (y : ℝ) * x := by rw [mul_comm (y : ℝ)]; exact hxy
        have e1 : Real.exp (-(ω * y * x / 2)) = Real.exp (-(ω * ((y : ℝ) * x) / 2)) := by
          ring_nf
        refine hf.trans ?_
        rw [one_pow, mul_one_div, e1]
        exact div_le_div_of_nonneg_right (hnJ _ hX) hk0.le
      · have : (0 : ℝ) ≤ (n : ℝ) ^ (-((J : ℝ) + 2)) * ((1 : ℝ) ^ x / (x ! : ℝ)) := by positivity
        exact this
    obtain ⟨N, hN⟩ : ∃ N, d.box RF S K1 b u ⊆ range N := ⟨(d.box RF S K1 b u).sup id + 1,
      fun k hk => Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))⟩
    calc _ ≤ ∑ x ∈ d.box RF S K1 b u, (n : ℝ) ^ (-((J : ℝ) + 2)) * ((1 : ℝ) ^ x / (x ! : ℝ)) :=
          Finset.sum_le_sum fun x _ => hterm x
      _ = (n : ℝ) ^ (-((J : ℝ) + 2)) * ∑ x ∈ d.box RF S K1 b u, (1 : ℝ) ^ x / (x ! : ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ (n : ℝ) ^ (-((J : ℝ) + 2)) * ∑ x ∈ range N, (1 : ℝ) ^ x / (x ! : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hN
            fun _ _ _ => by positivity) (by positivity)
      _ ≤ (n : ℝ) ^ (-((J : ℝ) + 2)) * Real.exp 1 :=
          mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg zero_le_one N) (by positivity)
      _ = _ := by ring
  -- the remaining hypotheses of `j_gen`
  have hCB : ∀ x : ℕ, θ ≤ n * q ^ x → x ≤ K + c2 := by
    intro x hx
    by_contra hlt
    push Not at hlt
    have hK1L : (K1 : ℝ) ≤ B' := by
      have hlogτω : 0 ≤ Real.log τ / ω := div_nonneg hlogτ0 hω.le
      have : (K1 : ℝ) ≤ b := by linarith
      linarith
    have h1 : (n : ℝ) * q ^ x ≤ (n : ℝ) * q ^ (K + c2) * q := by
      rw [mul_assoc, ← pow_succ]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0'.le (by linarith) hlt)
        hnpos.le
    have h2 : (n : ℝ) * q ^ (K + c2) * q < K1 / Real.exp 2 := by
      have hK1p : (0 : ℝ) < K1 / Real.exp 2 := by
        have : (1 : ℝ) ≤ K1 := by exact_mod_cast hK11
        positivity
      have : (n : ℝ) * q ^ (K + c2) * q < (n : ℝ) * q ^ (K + c2) * 1 ∨
          (n : ℝ) * q ^ (K + c2) = 0 := by
        rcases eq_or_lt_of_le (show 0 ≤ (n : ℝ) * q ^ (K + c2) by positivity) with h | h
        · exact Or.inr h.symm
        · exact Or.inl (mul_lt_mul_of_pos_left (by linarith) h)
      rcases this with h | h
      · linarith
      · rw [h, zero_mul]; exact hK1p
    have h3 : (K1 : ℝ) / Real.exp 2 ≤ θ := by
      rw [hθdef]; exact div_le_div_of_nonneg_right hK1L (Real.exp_pos 2).le
    linarith
  have hkL : ∀ k : ℕ, 1 ≤ (n : ℝ) * (1 - p) ^ k → (k : ℝ) ≤ L := by
    intro k hk
    rw [s088_qpow hp1, hn, ← Real.exp_add] at hk
    have := Real.one_le_exp_iff.1 hk
    nlinarith
  have hKbig : Real.log (2 * Real.exp (Real.log (1 / (1 - p)))) +
      2 * Real.log (1 / (1 - p)) * A + 1 ≤
        min (Real.log (1 / (1 - p)) ^ 2 / (2 * (s + 1))) (Real.log (1 / (1 - p)) / 2) * K := by
    have : 2 * ω * (A : ℝ) ≤ 2 * ((M : ℝ) + 4) * Real.log L := by linarith only [hAL]
    show Real.log (2 * Real.exp ω) + 2 * ω * A + 1 ≤ min (ω ^ 2 / (2 * (s + 1))) (ω / 2) * K
    linarith only [this, hbigs]
  have hBc : (B' : ℝ) ≥ s088c1 p M * L * b := by
    have h1 := hBnext
    have h2 : (s088B p M n (i + 1) : ℝ) ≤ B' := by
      have := s088B_mono (p := p) (M := M) (n := n) hp0 hp1 hM (by linarith) hii
      exact_mod_cast this
    linarith
  have hB : 2 * (MV : ℝ) * b * ω * L ≤ B' := by
    refine le_trans ?_ hBc
    rw [s088c1, ← hωdef]
    have hp2 : p ^ (2 * M) ≤ 1 := pow_le_one₀ hp0.le hp1.le
    have hp2' : 0 < p ^ (2 * M) := by positivity
    have he2 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    have h0 : 0 ≤ (b : ℝ) * ω * L := by positivity
    have hk : 2 * (MV : ℝ) ≤ 4 * Real.exp 2 * M := by nlinarith
    have h1 : 2 * (MV : ℝ) * b * ω * L ≤ 4 * Real.exp 2 * M * ω * L * b := by
      have := mul_le_mul_of_nonneg_right hk h0
      nlinarith
    have hX0 : 0 ≤ 4 * Real.exp 2 * M * ω * L * b := by positivity
    have h2 : 4 * Real.exp 2 * M * ω * L * b ≤ 4 * Real.exp 2 * M * ω * L * b / p ^ (2 * M) := by
      rw [le_div_iff₀ hp2']; nlinarith
    calc 2 * (MV : ℝ) * b * ω * L ≤ 4 * Real.exp 2 * M * ω * L * b / p ^ (2 * M) := h1.trans h2
      _ = _ := by ring
  have hD : 2 * (MV : ℝ) * b * ω * L ≤ p ^ (2 * MV) * Dj / 2 := by
    rw [hDj, hC1, s108C1, ← hωdef]
    have : 0 < p ^ (2 * MV) := by positivity
    field_simp
    ring_nf
    exact le_refl _
  have hgen := hd.j_gen hp0 hp1 (B' := B') (ks := K + c2) (A := A) (s := s) (J := J)
    (μ := μ) (c0 := (M : ℝ) + 4) (Lc := L)
    (εR := if d.Rs = ∅ then 1 else (n : ℝ) ^ (-((J : ℝ) + 2)))
    (gF := Real.exp 1 * (n : ℝ) ^ (-((J : ℝ) + 2)))
    hn1 hb1 hK11 hn hτK1 hτlow hτ0 hMbV hMbrV hbMV hωL hfacV hT1V Cs hCsCap JPs
    (fun tu h => ⟨(hJPsP tu h).1, (hJPsP tu h).2.1, (hJPsP tu h).2.2.1, (hJPsP tu h).2.2.2.1⟩)
    (fun tu h => ⟨(hJPsP tu h).2.2.2.2.1, (hJPsP tu h).2.2.2.2.2⟩)
    (by rw [hθdef, mul_div_cancel₀ _ (Real.exp_pos 2).ne']; push_cast; linarith) hB hD
    (fun l hl => by
      simp only [hCs, Finset.mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hl)))))
    (fun u hu => ⟨ptn u, by
      simp only [hCs, Finset.mem_union]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_image_of_mem _ hu))))), by
      simp only [hJPs, Finset.mem_union]
      exact Or.inl (Or.inl (Finset.mem_image_of_mem (fun u => (ptn u, u)) hu))⟩)
    hθJ hθpos.le
    (fun u hu => ⟨by
      simp only [hCs, Finset.mem_union]
      exact Or.inl (Or.inl (Or.inr (Finset.mem_image_of_mem _ hu))), by
      simp only [hCs, Finset.mem_union]
      exact Or.inl (Or.inl (Or.inl (Or.inr hu))), by
      simp only [hJPs, Finset.mem_union]
      exact Or.inl (Or.inr (Finset.mem_image_of_mem (fun u => (d.fp u, u)) hu))⟩)
    (by split_ifs <;> positivity) (by positivity) hNrs hF hCB hK hKA
    hks h4 rfl hμ1 hμ2 hs (by linarith) (by positivity) hAL hKbig
    (by linarith) hkL
  -- the core points
  have hKL : (K : ℝ) ≤ L := by
    have := div_nonneg hlogL0 hω.le; linarith
  have hC87 : ∀ t ∈ d.R0 \ d.Cp, d.Xc RF S p K1 (K + c2) t * Real.exp (K * Real.log
      (1 / d.ρc p t)) * s090C87 (Real.log (1 / (1 - p))) s ((M : ℝ) + 4) L ≤
      ((MV : ℝ) + 2) ^ ((MV + 2) * (c2 + 1)) * τm ^ d.Gv.card * (n : ℝ) ^ (d.δ t) *
        s090C87 ω s ((M : ℝ) + 4) L := by
    intro t ht
    have h0 : 0 ≤ s090C87 ω s ((M : ℝ) + 4) L := by unfold s090C87; positivity
    refine mul_le_mul_of_nonneg_right ?_ h0
    refine (hd.cost_le hp0 hp1 hn1 hn hKL hK1K hτK1 hτ1 ht).trans ?_
    have : τ ^ d.Gv.card ≤ τm ^ d.Gv.card := pow_le_pow_left₀ hτ0 hττm _
    gcongr
  -- the paid points
  have hnx : ∀ x : ℕ, (1 / (1 - p) ^ x) ^ L = (n : ℝ) ^ x := fun x => by
    rw [hn, ← Real.exp_natCast_mul, Real.rpow_def_of_pos (by positivity), one_div,
      Real.log_inv, Real.log_pow]
    congr 1
    simp only [hωdef, s088ω, one_div, Real.log_inv]
    ring
  have hgc : ∀ x : ℕ, (L + 1) * (1 / (1 - p) ^ x) ^ L + Real.exp 1 ≤ (L + 4) * (n : ℝ) ^ x := by
    intro x
    rw [hnx]
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ x := one_le_pow₀ (by exact_mod_cast hn1)
    have h2 : Real.exp 1 ≤ 3 := le_of_lt (by have := Real.exp_one_lt_d9; linarith)
    nlinarith
  have hτnV : ∀ u, 2 * τ ^ d.dcnt u ≤ n := fun u => by
    have heM : d.dcnt u ≤ M ^ 2 := by
      have := Finset.card_le_univ (d.Gv.filter fun e => d.rcv e = u)
      have h2 : Fintype.card (V × V) = MV ^ 2 := by simp [Fintype.card_prod, sq, hMVdef]
      have h3 : MV ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hMp 2
      simp only [S090Data.dcnt, s090cnt] at this ⊢
      omega
    have h1 : τ ^ d.dcnt u ≤ τm ^ (M ^ 2) :=
      (pow_le_pow_right₀ hτ1 heM).trans (pow_le_pow_left₀ hτ0 hττm _)
    linarith
  have hpaid : ∀ u ∈ d.Pd, ∑ x ∈ (d.box RF S K1 b u).filter (fun x =>
      (u ∈ d.CBL → θ ≤ n * (1 - p) ^ x) ∧ (u ∈ d.JF → J + 1 ≤ x) ∧ (u ∈ d.Fr → x = 1)),
      d.fP RF S p n K1 u x * ((L + 1) * (1 / (1 - p) ^ x) ^ L + Real.exp 1) ^ d.ccnt u ≤
      s108Pf RF d S p n J L τm u := by
    intro u hu
    set Bu := (d.box RF S K1 b u).filter (fun x =>
      (u ∈ d.CBL → θ ≤ n * (1 - p) ^ x) ∧ (u ∈ d.JF → J + 1 ≤ x) ∧ (u ∈ d.Fr → x = 1)) with hBu
    set e := d.dcnt u
    set c := d.ccnt u
    set ip := d.pinCnt RF S u
    have hce : c + 2 ≤ e := hd.paid_two' u hu
    have hterm : ∀ x, d.fP RF S p n K1 u x * ((L + 1) * (1 / (1 - p) ^ x) ^ L +
        Real.exp 1) ^ c ≤ (L + 4) ^ c * ((n.choose x : ℝ) * q ^ (e * K1 * x) *
          (1 - q ^ x) ^ (ip * K1) * ((n : ℝ) ^ x) ^ c) := by
      intro x
      have h1 : ((L + 1) * (1 / (1 - p) ^ x) ^ L + Real.exp 1) ^ c ≤
          ((L + 4) * (n : ℝ) ^ x) ^ c := pow_le_pow_left₀ (by positivity) (hgc x) c
      have h0 : 0 ≤ d.fP RF S p n K1 u x := by
        unfold S108D.fP
        have : 0 ≤ 1 - (1 - p) ^ x := by have := pow_le_one₀ (n := x) hq0 (by linarith); linarith
        positivity
      calc _ ≤ d.fP RF S p n K1 u x * ((L + 4) * (n : ℝ) ^ x) ^ c :=
            mul_le_mul_of_nonneg_left h1 h0
        _ = _ := by
            unfold S108D.fP
            rw [mul_pow, show e * (K1 * x) = e * K1 * x by ring]
            ring
    have hpos : ∀ x ∈ Bu, 1 ≤ x := fun x hx =>
      hd.bx_pos hK11 (Bx := d.box RF S K1 b) (fun _ => le_rfl) (hd.pd_S hu)
        (fun h => hd.lf_not_pd (hd.ML_lf h) hu) x (Finset.mem_filter.1 hx).1
    have hsum : ∑ x ∈ Bu, d.fP RF S p n K1 u x * ((L + 1) * (1 / (1 - p) ^ x) ^ L +
        Real.exp 1) ^ c ≤ (L + 4) ^ c * ∑ x ∈ Bu, (n.choose x : ℝ) * q ^ (e * K1 * x) *
          (1 - q ^ x) ^ (ip * K1) * ((n : ℝ) ^ x) ^ c := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun x _ => hterm x
    refine hsum.trans ?_
    unfold s108Pf
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    split_ifs with hJ
    · have h := s108_paid_tail (q := q) hq0 (by linarith) hτ0 (e := e) (i := ip) (c := c)
        (J := J) hn1 hτK1 hce (hτnV u) Bu (fun x hx => (Finset.mem_filter.1 hx).2.2.1 hJ)
      refine h.trans ?_
      rw [div_pow, ← pow_mul, Real.rpow_neg (by positivity),
        show ((J : ℝ) + 1) = ((J + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      have : τ ^ (e * (J + 1)) ≤ τm ^ (e * (J + 1)) := pow_le_pow_left₀ hτ0 hττm _
      rw [div_eq_mul_inv]
      have hinv : 0 ≤ ((n : ℝ) ^ (J + 1))⁻¹ := by positivity
      nlinarith
    · have hγ0 := s090_gain_nonneg hp0 hp1 (e := e - c) (i := ip) (by omega)
      have h := s108_paid_sum (q := q) hq0' (by linarith) (n := n) (K1 := K1) (e := e)
        (i := ip) (c := c) (γ := s090gain (1 - p) (e - c) ip) (L := L) hn1
        (by rw [hn, Real.log_exp]; rfl) hce hτ1 hτK1 hK1ge (hτnV u) hγ0
        (fun k hk => s090_gain_le hp0 hp1 (by omega) hk) Bu hpos
      refine h.trans ?_
      have hl : 0 ≤ (ip : ℝ) * (Real.log (1 / (1 - (1 - p))) / Real.log (1 / (1 - p))) := by
        have : (1 : ℝ) ≤ 1 / (1 - (1 - p)) := by rw [le_div_iff₀ (by linarith)]; linarith
        exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Real.log_nonneg this) hω.le)
      have h1 := pow_le_pow_left₀ hτ0 hττm (e * ⌈s090gain (1 - p) (e - c) ip⌉₊)
      have h2 := Real.rpow_le_rpow hτ0 hττm hl
      have h3 : (0 : ℝ) ≤ (⌈s090gain (1 - p) (e - c) ip⌉₊ : ℝ) + 2 := by positivity
      have h4' : (0 : ℝ) ≤ (n : ℝ) ^ (-s090gain (1 - p) (e - c) ip) := by positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left h1 h3) h2
        (Real.rpow_nonneg hτ0 _) (mul_nonneg h3 (pow_nonneg (hτ0.trans hττm) _))) h4'
  refine hgen.trans ?_
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul
    (Finset.prod_le_prod₀ (fun t _ => ?_) hC87) (Finset.prod_le_prod₀ (fun u _ => ?_) hpaid)
    (Finset.prod_nonneg fun u _ => ?_) (Finset.prod_nonneg fun t _ => ?_)) ?_)
  · have : 0 ≤ s090C87 (Real.log (1 / (1 - p))) s ((M : ℝ) + 4) L := by
      unfold s090C87; positivity
    have h2 : 0 ≤ d.Xc RF S p K1 (K + c2) t := by unfold S108D.Xc; split_ifs <;> positivity
    positivity
  · refine Finset.sum_nonneg fun x _ => ?_
    have h0 : 0 ≤ d.fP RF S p n K1 u x := by
      unfold S108D.fP
      have : 0 ≤ 1 - (1 - p) ^ x := by have := pow_le_one₀ (n := x) hq0 (by linarith); linarith
      positivity
    positivity
  · refine Finset.sum_nonneg fun x _ => ?_
    have h0 : 0 ≤ d.fP RF S p n K1 u x := by
      unfold S108D.fP
      have : 0 ≤ 1 - (1 - p) ^ x := by have := pow_le_one₀ (n := x) hq0 (by linarith); linarith
      positivity
    positivity
  · have : 0 ≤ s090C87 ω s ((M : ℝ) + 4) L := by unfold s090C87; positivity
    have hτm0 : 0 ≤ τm := hτ0.trans hττm
    positivity
  · have : 0 ≤ (if d.Rs = ∅ then (1 : ℝ) else (n : ℝ) ^ (-((J : ℝ) + 2))) := by
      split_ifs <;> positivity
    positivity

end S108V

end Modal.Random

/-!
# S108: a refined set, for all large `n` and all gaps of the thresholds `s108B`
-/

namespace Modal.Random

open Finset Filter Topology
open scoped Nat

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {V : Type*} [Fintype V] [DecidableEq V] {RF : V → V → Prop} [DecidableRel RF]

/-- `a L^D ≤ n^ε` for large `n`. -/
lemma s108_poly_small {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (a D : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, a * s087L (1 - p) n ^ D ≤ (n : ℝ) ^ ε := by
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  filter_upwards [s090_L_ge hq0 hq1 (max a 1), s090_L_rpow hq0 hq1 (D + 1) hε] with n h1 h2
  have hL1 : 1 ≤ s087L (1 - p) n := le_trans (le_max_right _ _) h1
  have hLa : a ≤ s087L (1 - p) n := le_trans (le_max_left _ _) h1
  have hL0 : 0 < s087L (1 - p) n := by linarith
  calc a * s087L (1 - p) n ^ D ≤ s087L (1 - p) n * s087L (1 - p) n ^ D :=
        mul_le_mul_of_nonneg_right hLa (by positivity)
    _ = s087L (1 - p) n ^ (D + 1) := by rw [Real.rpow_add hL0, Real.rpow_one]; ring
    _ ≤ _ := h2

namespace S108V

variable {d : S108D V} {p : ℝ} {S : Finset V} (hd : S108V RF p S d)
include hd

set_option maxHeartbeats 4000000 in
open Classical in
/-- **A refined set**: for some `η > 0`, for all large `n` and all `j ≤ M`, the probability that
its clusters form a configuration satisfying (N1)–(N4) for the gap `(B_j, B_{j+1}]` of the
thresholds `s108B` is at most `n^{-η}`. The requirement: (S) for the counts of `S108D`, or an
unbounded gain (a free point, a reserved pair, or a jointly forced paid point in `JF`). -/
theorem sharp_ev (hp0 : 0 < p) (hp1 : p < 1) (hMV : 1 ≤ Fintype.card V)
    (hJF : ∀ u ∈ d.JF, s108JointForced RF S u)
    (hreq : (d.Fr = ∅ ∧ d.Rs = ∅ ∧ d.JF = ∅ ∧ ∑ t ∈ d.R0 \ d.Cp, d.δ t <
        ∑ u ∈ d.Pd, s090gain (1 - p) (d.dcnt u - d.ccnt u) (d.pinCnt RF S u)) ∨
      (d.Fr.Nonempty ∨ d.Rs.Nonempty ∨ d.JF.Nonempty)) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, ∀ j ≤ Fintype.card V,
      prob p (fun E : Config n => ∃ P ∈ s088Configs n (s108B p (Fintype.card V) n j) S,
        s088Ev RF S P (s108B p (Fintype.card V) n (j + 1)) E ∧ s090N4 RF S P E) ≤
        (n : ℝ) ^ (-η) := by
  set MV := Fintype.card V with hMVdef
  set M := s108Mp MV with hMdef
  have hMp : MV ≤ M := s108_le_Mp MV
  have hM : 1 ≤ M := le_trans hMV hMp
  set ω := s088ω p with hωdef
  have hω : 0 < ω := s088ω_pos hp0 hp1
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  set R1 := d.R0 \ d.Cp with hR1
  -- the weights and `s`
  have hρpos : ∀ t ∈ R1, 0 < d.ρc p t := by
    intro t ht
    unfold S108D.ρc
    split_ifs with h1 h2 h3
    · positivity
    · positivity
    · have hC := Finset.mem_sdiff.1 ht
      have hP := (hd.pl_spec h3)
      linarith [hP.2.2.2.2.1]
    · norm_num
  obtain ⟨s, hs⟩ : ∃ s : ℕ, ∀ t ∈ R1, Real.exp (-ω * s) ≤ d.ρc p t := by
    have h : Tendsto (fun s : ℕ => Real.exp (-ω * s)) atTop (𝓝 0) := by
      have := Real.tendsto_exp_atBot.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop_of_neg
        (show -ω < 0 by linarith))
      simpa [Function.comp_def] using this
    exact ((eventually_all_finset R1).2 fun t ht =>
      h.eventually (ge_mem_nhds (hρpos t ht))).exists
  obtain ⟨c2, hc2⟩ : ∃ c2 : ℕ, (1 - p) ^ c2 * (4 * Real.exp (ω + 2)) ≤ 1 := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1
    obtain ⟨c2, hc2⟩ := (h.eventually (ge_mem_nhds (show (0 : ℝ) <
      1 / (4 * Real.exp (ω + 2)) by positivity))).exists
    exact ⟨c2, by rw [le_div_iff₀ (by positivity)] at hc2; exact hc2⟩
  -- `J` and the margin
  set δs := ∑ t ∈ R1, d.δ t with hδs
  set J := ⌈δs⌉₊ with hJ
  have hJδ : δs ≤ J := Nat.le_ceil δs
  set γu : V → ℝ := fun u => s090gain (1 - p) (d.dcnt u - d.ccnt u) (d.pinCnt RF S u) with hγu
  have hγu0 : ∀ u ∈ d.Pd, 0 ≤ γu u := fun u hu =>
    s090_gain_nonneg hp0 hp1 (by have := hd.paid_two' u hu; omega)
  set γ' : V → ℝ := fun u => if u ∈ d.JF then (J : ℝ) + 1 else γu u with hγ'
  have hγ'0 : ∀ u ∈ d.Pd, 0 ≤ γ' u := fun u hu => by
    simp only [hγ']; split_ifs
    · positivity
    · exact hγu0 u hu
  set X : ℝ := (if d.Rs = ∅ then 0 else (J : ℝ) + 2) + ((J : ℝ) + 2) * d.Fr.card with hX
  set Δ := ∑ u ∈ d.Pd, γ' u + X - δs with hΔ
  have hΔ0 : 0 < Δ := by
    have hX0 : 0 ≤ X := by
      simp only [hX]; split_ifs <;> positivity
    rcases hreq with ⟨hF, hR, hJF0, hlt⟩ | hun
    · have h1 : ∑ u ∈ d.Pd, γ' u = ∑ u ∈ d.Pd, γu u :=
        Finset.sum_congr rfl fun u _ => by simp [hγ', hJF0]
      have h2 : X = 0 := by simp [hX, hR, hF]
      simp only [hΔ, h1, h2]
      have : ∑ u ∈ d.Pd, γu u = ∑ u ∈ d.Pd, s090gain (1 - p) (d.dcnt u - d.ccnt u)
        (d.pinCnt RF S u) := rfl
      linarith
    · have hbig : (J : ℝ) + 1 ≤ ∑ u ∈ d.Pd, γ' u + X := by
        have hsum0 : 0 ≤ ∑ u ∈ d.Pd, γ' u := Finset.sum_nonneg hγ'0
        rcases hun with hF | hR | hJF'
        · have : (1 : ℝ) ≤ d.Fr.card := by exact_mod_cast Finset.card_pos.2 hF
          have h0 : 0 ≤ (if d.Rs = ∅ then 0 else (J : ℝ) + 2) := by split_ifs <;> positivity
          simp only [hX]; nlinarith
        · have : d.Rs ≠ ∅ := Finset.nonempty_iff_ne_empty.1 hR
          have h0 : (0 : ℝ) ≤ ((J : ℝ) + 2) * d.Fr.card := by positivity
          simp only [hX, this, ↓reduceIte]; linarith
        · obtain ⟨u, hu⟩ := hJF'
          have h1 : γ' u = (J : ℝ) + 1 := by simp [hγ', hu]
          have h2 : γ' u ≤ ∑ u ∈ d.Pd, γ' u :=
            Finset.single_le_sum (fun v hv => hγ'0 v hv) (hd.jf_sub hu)
          linarith
      simp only [hΔ]; linarith
  set N := R1.card + d.Pd.card with hN
  set ε := Δ / (4 * ((N : ℝ) + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hNε : (N : ℝ) * ε ≤ Δ / 4 := by
    rw [hε, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  set η := min Δ 1 / 2 with hη
  have hη0 : 0 < η := by positivity
  have hηle : η ≤ Δ / 2 := by rw [hη]; have := min_le_left Δ 1; linarith
  have hηle1 : η ≤ 1 / 2 := by rw [hη]; have := min_le_right Δ 1; linarith
  refine ⟨η, hη0, ?_⟩
  set a1 := ⌈2 + 4 / ω⌉₊ + s with ha1
  set Acst : ℝ := (a1 : ℝ) * (2 * Real.exp ω) ^ a1 + 2 with hAcst
  set Cc : ℝ := ((MV : ℝ) + 2) ^ ((MV + 2) * (c2 + 1)) with hCc
  set bu : V → ℝ := fun u => (d.pinCnt RF S u : ℝ) *
    (Real.log (1 / (1 - (1 - p))) / Real.log (1 / (1 - p))) with hbu
  have hbu0 : ∀ u, 0 ≤ bu u := fun u => by
    have : (1 : ℝ) ≤ 1 / (1 - (1 - p)) := by rw [le_div_iff₀ (by linarith)]; linarith
    exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Real.log_nonneg this) hω.le)
  set Dc : ℝ := ((c2 + 1 + (M + 4) * d.Gv.card + 1 : ℕ) : ℝ) + 2 * ((M : ℝ) + 4) * a1 with hDc
  set Du : V → ℝ := fun u => 2 * (d.ccnt u : ℝ) +
    (if u ∈ d.JF then 1 + ((M : ℝ) + 4) * (d.dcnt u * (J + 1) : ℕ) else
      ((1 + (M + 4) * (d.dcnt u * ⌈γu u⌉₊) : ℕ) : ℝ) + ((M : ℝ) + 4) * bu u) with hDu
  set C1 := s108C1 p MV with hC1
  have hC10 : 0 < C1 := by rw [hC1, s108C1]; positivity
  have hLt := s087_L_tendsto (q := 1 - p) hq0 hq1
  have hfin1 := s090_rpow_large 4 (show 0 < 1 - η by linarith)
  have hfin2 := s090_rpow_large (4 * Real.exp 1 ^ d.Fr.card) (show 0 < Δ - N * ε - η by
    linarith)
  have hbm := s088_poly_le_exp (C1 * (4 * (s088c1 p M + 1) ^ (M + 1))) (M + 3)
    (show 0 < ω / 4 by positivity)
  filter_upwards [hLt.eventually (s088_large_L hp0 hp1 hM),
    s087_eventually (q := 1 - p) hq0 hq1 (c0 := (M : ℝ) + 4) (by positivity) s,
    hLt.eventually (s088_poly_le_exp (4 * s088cτ p M ^ 2) (2 * (M + 3)) hω),
    hLt.eventually hbm,
    s090_L_ge hq0 hq1 (max (max 4 Cc) (max Acst (max (16 * ((J : ℝ) + 2)) (max (1 / (3 * C1))
      (Real.exp (2 * ω) * p ^ (2 * M) / (12 * M * ω)))))),
    (eventually_all_finset d.Pd).2 (fun u _ => s090_L_ge hq0 hq1 ((⌈γu u⌉₊ : ℝ) + 2)),
    s090_L_rpow hq0 hq1 (Dc + 1) hε0,
    (eventually_all_finset d.Pd).2 (fun u _ => s090_L_rpow hq0 hq1 (Du u) hε0),
    s108T_gap hp0 hp1 hMV (s108cg p MV J),
    hfin1, hfin2, eventually_ge_atTop 1]
    with n hLn hK h4 hbmn hLc hLu hDcn hDun hgapn hf1 hf2 hn1
  intro j hj
  set L := s087L (1 - p) n with hL
  have hn : (n : ℝ) = Real.exp (ω * L) := s088_n_eq hp0 hp1 hn1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  obtain ⟨hL4, hωL, hcτL, hε1, hε2, hτ1', hfac', hτn', hMb', hT2, hT4⟩ := hLn
  rw [← hn] at hfac' hτn' hMb' hT2 hT4 h4
  obtain ⟨-, hK1, -, -, hμ1, hμ2, hbig, -⟩ := hK
  have hL2 : 2 ≤ L := by linarith
  have hLge : ∀ x, x ≤ max (max 4 Cc) (max Acst (max (16 * ((J : ℝ) + 2)) (max (1 / (3 * C1))
      (Real.exp (2 * ω) * p ^ (2 * M) / (12 * M * ω))))) → x ≤ L := fun x hx => hx.trans hLc
  have hLCc : Cc ≤ L := hLge _ (le_max_of_le_left (le_max_right _ _))
  have hLA : Acst ≤ L := hLge _ (le_max_of_le_right (le_max_left _ _))
  have hLJ : 16 * ((J : ℝ) + 2) ≤ L :=
    hLge _ (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  have hLC1 : 1 / (3 * C1) ≤ L :=
    hLge _ (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))
  have hLτ : Real.exp (2 * ω) * p ^ (2 * M) / (12 * M * ω) ≤ L :=
    hLge _ (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))))
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hτL : L * Real.exp (2 * ω) ≤ 12 * M * ω * L ^ 2 / p ^ (2 * M) := by
    rw [le_div_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hLτ
    have hL0 : 0 ≤ L := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hLτ hL0]
  have h4τ : 4 * (s088cτ p M * L ^ (M + 3)) ^ 2 ≤ n := by
    rw [mul_pow, ← pow_mul, mul_comm (M + 3) 2]; linarith
  have hiM : s108ix j ≤ M := s108ix_le (by omega)
  have hii : s108ix j + 1 ≤ s108ix (j + 1) := s108T_ix_succ_ge j
  obtain ⟨hb3, hbmax, -⟩ := s088_param_facts hp0 hp1 hM hiM hL4 hcτL hε2 hτ1'
  set b := s088B p M n (s108ix j) with hb
  have hDjL : Real.log (C1 * b * L) / ω ≤ L / 4 := by
    have hpos : 0 < C1 * b * L := by
      have : (0 : ℝ) < b := by linarith
      positivity
    have h1 : C1 * b * L ≤ C1 * (4 * (s088c1 p M + 1) ^ (M + 1)) * L ^ (M + 3) := by
      have := mul_le_mul_of_nonneg_left hbmax hC10.le
      rw [s088bmax] at this
      have hL0 : 0 ≤ L := by linarith
      calc C1 * b * L ≤ C1 * (4 * (s088c1 p M + 1) ^ (M + 1) * L ^ (M + 2)) * L :=
            mul_le_mul_of_nonneg_right this hL0
        _ = _ := by ring
    have h2 := Real.log_le_log hpos (h1.trans hbmn)
    rw [Real.log_exp] at h2
    rw [div_le_iff₀ hω]; linarith
  have hD1 : 1 ≤ C1 * b * L := by
    have h1 : 1 ≤ 3 * C1 * L := by
      rw [div_le_iff₀ (by positivity)] at hLC1; linarith
    have hb3' : 3 * L ≤ b := hb3
    have : 3 * C1 * L ≤ C1 * b * L := by nlinarith
    nlinarith
  have hj' := hd.j_sharp hp0 hp1 hMV hMp hM hiM hii hn1 hL4 hωL hcτL hε2 hτ1' hfac' hτn'
    hMb' hK1 hμ1 hμ2 hJF J s c2 hs hbig h4τ hτL hc2 (hgapn j hj) hDjL hLJ hD1
  refine hj'.trans ?_
  set τm := s088cτ p M * L ^ (M + 3) with hτm
  have hcτ0 : 0 ≤ s088cτ p M := by
    have := s088c1_nonneg (M := M) hp0 hp1; rw [s088cτ]; positivity
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hτmL : τm ≤ L ^ (M + 4) := by
    rw [hτm, show L ^ (M + 4) = L * L ^ (M + 3) by ring]
    exact mul_le_mul_of_nonneg_right hcτL (by positivity)
  have hτm0 : 0 ≤ τm := by positivity
  -- the core points
  have hT : ∀ t ∈ R1, Cc * τm ^ d.Gv.card * (n : ℝ) ^ (d.δ t) *
      s090C87 ω s ((M : ℝ) + 4) L ≤ (n : ℝ) ^ (ε + d.δ t) := by
    intro t _
    rw [Real.rpow_add hnpos]
    have hcf := s090_core_factor (c2 := c2) (G := d.Gv.card) (M := M) (a := a1) (ω := ω) hcτ0
      (by positivity : (0 : ℝ) ≤ (M : ℝ) + 4) hL2 hcτL hLA
    have hC87 : 0 ≤ s090C87 ω s ((M : ℝ) + 4) L := by unfold s090C87; positivity
    have h2c : (1 : ℝ) ≤ 2 ^ (c2 + 1) := one_le_pow₀ (by norm_num)
    have h1 : τm ^ d.Gv.card * s090C87 ω s ((M : ℝ) + 4) L ≤ L ^ Dc := by
      have : τm ^ d.Gv.card * s090C87 ω s ((M : ℝ) + 4) L ≤
          2 ^ (c2 + 1) * τm ^ d.Gv.card * s090C87 ω s ((M : ℝ) + 4) L := by
        have h0 : 0 ≤ τm ^ d.Gv.card * s090C87 ω s ((M : ℝ) + 4) L := by positivity
        nlinarith
      refine this.trans ?_
      have e : s090C87 ω s ((M : ℝ) + 4) L = (((a1 : ℕ) : ℝ) * (2 * Real.exp ω) ^ a1 + 2) *
          L ^ (2 * ((M : ℝ) + 4) * ((a1 : ℕ) : ℝ)) := rfl
      rw [e, hDc]
      exact hcf
    have h2 : Cc * τm ^ d.Gv.card * s090C87 ω s ((M : ℝ) + 4) L ≤ (n : ℝ) ^ ε := by
      calc Cc * τm ^ d.Gv.card * s090C87 ω s ((M : ℝ) + 4) L
          = Cc * (τm ^ d.Gv.card * s090C87 ω s ((M : ℝ) + 4) L) := by ring
        _ ≤ L * L ^ Dc := mul_le_mul hLCc h1 (by positivity) hL0.le
        _ = L ^ (Dc + 1) := by rw [Real.rpow_add hL0 Dc 1, Real.rpow_one]; ring
        _ ≤ _ := hDcn
    have h0 : (0 : ℝ) ≤ (n : ℝ) ^ d.δ t := by positivity
    calc Cc * τm ^ d.Gv.card * (n : ℝ) ^ d.δ t * s090C87 ω s ((M : ℝ) + 4) L
        = (Cc * τm ^ d.Gv.card * s090C87 ω s ((M : ℝ) + 4) L) * (n : ℝ) ^ d.δ t := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 h0
  -- the paid points
  have hL4c : ∀ c : ℕ, (L + 4) ^ c ≤ L ^ ((2 * c : ℕ) : ℝ) := fun c => by
    rw [Real.rpow_natCast, pow_mul]
    exact pow_le_pow_left₀ (by linarith) (by nlinarith) c
  have hP : ∀ u ∈ d.Pd, s108Pf RF d S p n J L τm u ≤ (n : ℝ) ^ (ε + -γ' u) := by
    intro u hu
    rw [Real.rpow_add hnpos]
    have hDu' := hDun u hu
    unfold s108Pf
    by_cases hJ : u ∈ d.JF
    · simp only [hJ, ↓reduceIte, hγ']
      have h1 : 2 * τm ^ (d.dcnt u * (J + 1)) ≤
          L ^ (1 + ((M : ℝ) + 4) * (d.dcnt u * (J + 1) : ℕ)) := by
        rw [Real.rpow_add hL0, Real.rpow_one, Real.rpow_mul hL0.le,
          show L ^ ((M : ℝ) + 4) = L ^ (M + 4) by rw [← Real.rpow_natCast]; push_cast; rfl,
          Real.rpow_natCast, ← pow_mul]
        exact mul_le_mul hL2 ((pow_le_pow_left₀ hτm0 hτmL _).trans (le_of_eq (by
          simp only [← pow_mul, mul_assoc])))
          (by positivity) hL0.le
      have h2 : (L + 4) ^ d.ccnt u * (2 * τm ^ (d.dcnt u * (J + 1))) ≤ (n : ℝ) ^ ε := by
        refine le_trans (mul_le_mul (hL4c _) h1 (by positivity) (by positivity)) ?_
        refine le_trans (le_of_eq ?_) hDu'
        simp only [hDu, hJ, ↓reduceIte]
        rw [← Real.rpow_add hL0]; push_cast; ring_nf
      have h0 : (0 : ℝ) ≤ (n : ℝ) ^ (-((J : ℝ) + 1)) := by positivity
      calc (L + 4) ^ d.ccnt u * (2 * τm ^ (d.dcnt u * (J + 1)) * (n : ℝ) ^ (-((J : ℝ) + 1)))
          = ((L + 4) ^ d.ccnt u * (2 * τm ^ (d.dcnt u * (J + 1)))) *
            (n : ℝ) ^ (-((J : ℝ) + 1)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h2 h0
    · simp only [hJ, ↓reduceIte, hγ']
      have h1 := s090_paid_factor (M := M) (a := d.dcnt u * ⌈γu u⌉₊) hcτ0 hL1 hcτL
        (hLu u hu) (hbu0 u)
      have h2 : (L + 4) ^ d.ccnt u * (((⌈γu u⌉₊ : ℝ) + 2) * τm ^ (d.dcnt u * ⌈γu u⌉₊) *
          τm ^ bu u) ≤ (n : ℝ) ^ ε := by
        refine le_trans (mul_le_mul (hL4c _) h1 (by positivity) (by positivity)) ?_
        refine le_trans (le_of_eq ?_) hDu'
        simp only [hDu, hJ, ↓reduceIte]
        rw [← Real.rpow_add hL0]; push_cast; ring_nf
      have h0 : (0 : ℝ) ≤ (n : ℝ) ^ (-γu u) := by positivity
      calc (L + 4) ^ d.ccnt u * (((⌈γu u⌉₊ : ℝ) + 2) * τm ^ (d.dcnt u * ⌈γu u⌉₊) *
            τm ^ bu u * (n : ℝ) ^ (-γu u))
          = ((L + 4) ^ d.ccnt u * (((⌈γu u⌉₊ : ℝ) + 2) * τm ^ (d.dcnt u * ⌈γu u⌉₊) *
            τm ^ bu u)) * (n : ℝ) ^ (-γu u) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h2 h0
  have hprod1 : ∏ t ∈ R1, (Cc * τm ^ d.Gv.card * (n : ℝ) ^ (d.δ t) *
      s090C87 ω s ((M : ℝ) + 4) L) ≤ (n : ℝ) ^ (R1.card * ε + δs) := by
    refine (Finset.prod_le_prod₀ (fun t _ => ?_) hT).trans (le_of_eq ?_)
    · have : 0 ≤ s090C87 ω s ((M : ℝ) + 4) L := by unfold s090C87; positivity
      positivity
    · rw [← Real.rpow_sum_of_pos hnpos, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hprod2 : ∏ u ∈ d.Pd, s108Pf RF d S p n J L τm u ≤
      (n : ℝ) ^ (d.Pd.card * ε - ∑ u ∈ d.Pd, γ' u) := by
    refine (Finset.prod_le_prod₀ (fun u _ => ?_) hP).trans (le_of_eq ?_)
    · unfold s108Pf; split_ifs <;> positivity
    · rw [← Real.rpow_sum_of_pos hnpos, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.sum_neg_distrib]
      rfl
  have hεR : (if d.Rs = ∅ then (1 : ℝ) else (n : ℝ) ^ (-((J : ℝ) + 2))) =
      (n : ℝ) ^ (-(if d.Rs = ∅ then (0 : ℝ) else (J : ℝ) + 2)) := by
    split_ifs <;> simp
  have hgF : (Real.exp 1 * (n : ℝ) ^ (-((J : ℝ) + 2))) ^ d.Fr.card =
      Real.exp 1 ^ d.Fr.card * (n : ℝ) ^ (-(((J : ℝ) + 2) * d.Fr.card)) := by
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hnpos.le]
    congr 2; ring
  have hall : 2 * (if d.Rs = ∅ then (1 : ℝ) else (n : ℝ) ^ (-((J : ℝ) + 2))) *
      (Real.exp 1 * (n : ℝ) ^ (-((J : ℝ) + 2))) ^ d.Fr.card *
      ((∏ t ∈ R1, (Cc * τm ^ d.Gv.card * (n : ℝ) ^ (d.δ t) *
        s090C87 ω s ((M : ℝ) + 4) L)) * ∏ u ∈ d.Pd, s108Pf RF d S p n J L τm u) ≤
      2 * Real.exp 1 ^ d.Fr.card * (n : ℝ) ^ (N * ε - Δ) := by
    rw [hεR, hgF]
    have hp1' := mul_le_mul hprod1 hprod2 (Finset.prod_nonneg fun u _ => by
      unfold s108Pf; split_ifs <;> positivity) (by positivity)
    have h0 : 0 ≤ 2 * (n : ℝ) ^ (-(if d.Rs = ∅ then (0 : ℝ) else (J : ℝ) + 2)) *
        (Real.exp 1 ^ d.Fr.card * (n : ℝ) ^ (-(((J : ℝ) + 2) * d.Fr.card))) := by positivity
    refine (mul_le_mul_of_nonneg_left hp1' h0).trans (le_of_eq ?_)
    have : (N : ℝ) * ε - Δ = -(if d.Rs = ∅ then (0 : ℝ) else (J : ℝ) + 2) +
        (-(((J : ℝ) + 2) * d.Fr.card)) + ((R1.card * ε + δs) +
          (d.Pd.card * ε - ∑ u ∈ d.Pd, γ' u)) := by
      rw [hΔ, hX, hN]; push_cast; ring
    have hsplit : (n : ℝ) ^ (-(if d.Rs = ∅ then (0 : ℝ) else (J : ℝ) + 2)) *
        (n : ℝ) ^ (-(((J : ℝ) + 2) * d.Fr.card)) * ((n : ℝ) ^ (R1.card * ε + δs) *
          (n : ℝ) ^ (d.Pd.card * ε - ∑ u ∈ d.Pd, γ' u)) = (n : ℝ) ^ (N * ε - Δ) := by
      rw [← Real.rpow_add hnpos, ← Real.rpow_add hnpos, ← Real.rpow_add hnpos, this]
    rw [← hsplit]
    ring
  have hA1 : 2 / (n : ℝ) ≤ (n : ℝ) ^ (-η) / 2 := by
    rw [div_le_div_iff₀ hnpos (by norm_num)]
    have : (n : ℝ) ^ (-η) * n = (n : ℝ) ^ (1 - η) := by
      rw [show (1 : ℝ) - η = -η + 1 by ring, Real.rpow_add hnpos, Real.rpow_one]
    linarith
  have hA2 : 2 * Real.exp 1 ^ d.Fr.card * (n : ℝ) ^ (N * ε - Δ) ≤ (n : ℝ) ^ (-η) / 2 := by
    have : (n : ℝ) ^ (-η) = (n : ℝ) ^ (N * ε - Δ) * (n : ℝ) ^ (Δ - N * ε - η) := by
      rw [← Real.rpow_add hnpos]; ring_nf
    rw [this]
    have h0 : 0 ≤ (n : ℝ) ^ (N * ε - Δ) := by positivity
    nlinarith
  calc _ ≤ 2 / (n : ℝ) + 2 * Real.exp 1 ^ d.Fr.card * (n : ℝ) ^ (N * ε - Δ) := by
        have := hall
        linarith
    _ ≤ _ := by linarith

end S108V

end Modal.Random
