import Maths.Random.S187CAsym

/-!
# S143, part 4: the partition with the thin anchor, and the uniform events

The book's partition for Theorem 143: `P_y = Y` (the cluster of `y`), the clusters of the
scheme, `P_K` the outside points that send no arrow into `Y`, and `P_x` the other outside points.
Compared with Theorem 187 with a source (`s187c_mapsOnto_abs`) a cluster of a point that misses
`y` sends no arrow into `Y` (so it lies in `Z(Y)`, and `P_K` is `Z(Y)` minus the clusters), only
the clusters of the points that see `y` must hit `Y`, and `K` is the only host (`r = 1`).

* `s143EvH`: for every `j`-set `P` and every point `v`, more than `M` successors of `v` outside
  `P` send no arrow into `P` (so one of them lies outside the clusters: a successor in `P_K`);
* `s187cEvC` (Theorem 187): for every `j`-set `P` and every point `v`, more than `M` successors
  of `v` outside `P` send an arrow into `P` (a central successor);
* `s143_prH`, `s143_H_small`, `s143_Ev_tendsto`: the union bounds;
* `s143_mapsOnto_abs`: the partition.
-/

namespace Modal.Random

open Finset Filter Topology

variable {n : ℕ}

/-- **Event H** for all `j`-sets: many successors that send no arrow into the set. -/
def s143EvH (j M : ℕ) (x : Fin n × Fin n → Bool) : Prop :=
  ∀ P ∈ powersetCard j (univ : Finset (Fin n)), ∀ v : Fin n,
    M + 1 ≤ (s147pool (univ \ P) (fun w => s187bEB P v w) x).card

/-- The two events. -/
def s143Ev (j M : ℕ) (x : Fin n × Fin n → Bool) : Prop := s143EvH j M x ∧ s187cEvC j M x

/-- **Event H fails rarely.** -/
theorem s143_prH (j M : ℕ) :
    pr (1 / 2) (fun x : Fin n × Fin n → Bool => ¬ s143EvH j M x) ≤
      (n : ℝ) ^ j * n * 2 ^ (M + 1) * (1 - (1 / 2 : ℝ) ^ (j + 2)) ^ (n - j) := by
  classical
  set S := powersetCard j (univ : Finset (Fin n)) ×ˢ (univ : Finset (Fin n)) with hS
  have hsub : ∀ x : Fin n × Fin n → Bool, ¬ s143EvH j M x →
      ∃ t ∈ S, (s147pool (univ \ t.1) (fun w => s187bEB t.1 t.2 w) x).card < M + 1 := by
    intro x hx
    simp only [s143EvH, not_forall, not_le] at hx
    obtain ⟨P, hP, v, h⟩ := hx
    exact ⟨(P, v), by simp [hS, (mem_powersetCard.1 hP).2], h⟩
  have hterm : ∀ t ∈ S, pr (1 / 2) (fun x => (s147pool (univ \ t.1)
      (fun w => s187bEB t.1 t.2 w) x).card < M + 1) ≤
      2 ^ (M + 1) * (1 - (1 / 2 : ℝ) ^ (j + 2)) ^ (n - j) := by
    intro t ht
    simp only [hS, mem_product, mem_univ, and_true] at ht
    have hB : t.1.card = j := (mem_powersetCard.1 ht).2
    set q : ℝ := (1 / 2 : ℝ) ^ (j + 1) with hq
    have hq0 : 0 ≤ q := by positivity
    have hq1 : q ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h := s081_tail (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      (O := univ \ t.1) (E := fun w => s187bEB t.1 t.2 w)
      (K := fun w => ↑({w} ×ˢ t.1) ∪ {(t.2, w)})
      (fun w _ => s187b_dep_EB _ _ _)
      (fun w hw w' hw' h => s187b_disj_units (Finset.mem_sdiff.1 hw).2
        (Finset.mem_sdiff.1 hw').2 h)
      (q := q) hq0 hq1
      (fun w hw => s187b_pr_EB hB _ (Finset.mem_sdiff.1 hw).2) (z := 1 / 2) (by norm_num)
      (by norm_num) (M + 1)
    refine h.trans ?_
    have hO : (univ \ t.1).card = n - j := by
      rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hB]
    rw [hO]
    have e1 : ((1 / 2 : ℝ) ^ (M + 1))⁻¹ = 2 ^ (M + 1) := by rw [one_div, inv_pow, inv_inv]
    have e2 : 1 - q + q * (1 / 2) = 1 - (1 / 2 : ℝ) ^ (j + 2) := by
      rw [hq, pow_succ (1 / 2 : ℝ) (j + 1)]; ring
    rw [e1, e2]
  refine (pr_mono (by norm_num) (by norm_num) hsub).trans
    ((pr_exists_le (by norm_num) (by norm_num) _ _).trans ?_)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [sum_const, nsmul_eq_mul]
  rw [hS, card_product, card_powersetCard, card_univ, Fintype.card_fin]
  push_cast
  have : ((n.choose j : ℕ) : ℝ) ≤ (n : ℝ) ^ j := by exact_mod_cast Nat.choose_le_pow n j
  have hq0 : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ (j + 2) := by
    have : (1 / 2 : ℝ) ^ (j + 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have h0 : (0 : ℝ) ≤ n * 2 ^ (M + 1) * (1 - (1 / 2 : ℝ) ^ (j + 2)) ^ (n - j) := by positivity
  nlinarith

/-- **Event H**: its bound is eventually at most `e^{-L}`. -/
lemma s143_H_small {K : ℝ} (hK : 0 < K) (M : ℕ → ℕ)
    (hM : ∀ᶠ n in atTop, (M n : ℝ) ≤ K * s059L n) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ s187bJ n * n * 2 ^ (M n + 1) *
      (1 - (1 / 2 : ℝ) ^ (s187bJ n + 2)) ^ (n - s187bJ n) ≤ Real.exp (-s059L n) := by
  filter_upwards [hM, s187b_J_facts, s187b_cube (8 * (K + 6)),
    s059_tendsto_L.eventually_ge_atTop 1, eventually_ge_atTop 1] with n hMn hJ hcube hL1 hn
  obtain ⟨hj1, hjj, -⟩ := hJ
  set L := s059L n with hLdef
  set j := s187bJ n with hjdef
  set P := (2 : ℝ) ^ (3 / 4 * L) with hP
  have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hjL4 : (j : ℝ) ≤ L / 4 := by nlinarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨hh1, hh2⟩ := s187b_half_ge hjj
  set w := (2 : ℝ) ^ (-(L / 4)) with hw
  have hw0 : 0 < w := by positivity
  have hw1 : w ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  set b := (1 / 2 : ℝ) ^ (j + 2) with hb
  have hb1 : b ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hbw : w / 4 ≤ b := by
    rw [hb, pow_add]; norm_num; linarith
  set N := n - j with hN
  have hN1 : (n : ℝ) - L ≤ (N : ℝ) := le_trans (by linarith) (s187b_natsub _ _)
  have hwn : w * n = P := s187b_quarter hn
  have hbN : P / 4 - L / 4 ≤ b * N := by
    have h1 : w / 4 * ((n : ℝ) - L) ≤ w / 4 * N := mul_le_mul_of_nonneg_left hN1 (by positivity)
    have h2 : w / 4 * ((n : ℝ) - L) = (w * n) / 4 - w * L / 4 := by ring
    have h3 : w * L ≤ L := by nlinarith
    have h4 : w / 4 * N ≤ b * N := mul_le_mul_of_nonneg_right hbw (Nat.cast_nonneg _)
    rw [hwn] at h2
    linarith
  have hnn : (n : ℝ) ^ j * n * 2 ^ (M n + 1) ≤ Real.exp ((j + 1) * L + K * L + 1) := by
    have h2 : (2 : ℝ) ^ (M n + 1) ≤ Real.exp (K * L + 1) := by
      rw [show (2 : ℝ) ^ (M n + 1) = Real.exp ((M n + 1) * Real.log 2) by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]; push_cast; ring_nf]
      refine Real.exp_le_exp.2 ?_
      have hl := s187b_log2
      have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hM0 : (0 : ℝ) ≤ M n := Nat.cast_nonneg _
      nlinarith
    rw [show (j + 1) * L + K * L + 1 = (j + 1) * L + (K * L + 1) by ring, Real.exp_add]
    exact mul_le_mul (s187c_npow hn j) h2 (by positivity) (by positivity)
  have hP2 : P ≥ 8 * (K + 6) * L ^ 3 := by linarith
  have hL2 : L ≤ L ^ 2 := by nlinarith
  have hL3 : L ^ 2 ≤ L ^ 3 := by nlinarith
  calc (n : ℝ) ^ j * n * 2 ^ (M n + 1) * (1 - b) ^ N
      ≤ Real.exp ((j + 1) * L + K * L + 1) * Real.exp (-(b * N)) :=
        mul_le_mul hnn (s187b_pow_exp hb1 N) (pow_nonneg (by linarith) _) (by positivity)
    _ = Real.exp ((j + 1) * L + K * L + 1 - b * N) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-L) := Real.exp_le_exp.2 (by nlinarith)

/-- **The events hold with probability tending to `1`**, if `M(n) ≤ K L`. -/
theorem s143_Ev_tendsto {K : ℝ} (hK : 0 < K) (M : ℕ → ℕ)
    (hM : ∀ᶠ n in atTop, (M n : ℝ) ≤ K * s059L n) :
    Tendsto (fun n => pr (1 / 2) (fun x : Fin n × Fin n → Bool =>
      ¬ s143Ev (s187bJ n) (M n) x)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => 2 * Real.exp (-s059L n)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp s059_tendsto_L).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => pr_nonneg (by norm_num) (by norm_num) _) ?_
  filter_upwards [s143_H_small hK M hM, s187c_C_small hK M hM, s187b_J_facts] with n hH hC hJ
  have hsub : ∀ x : Fin n × Fin n → Bool, ¬ s143Ev (s187bJ n) (M n) x →
      ¬ s143EvH (s187bJ n) (M n) x ∨ ¬ s187cEvC (s187bJ n) (M n) x := fun x hx => by
    unfold s143Ev at hx; tauto
  refine (pr_mono (by norm_num) (by norm_num) hsub).trans ?_
  refine (pr_or_le (by norm_num) (by norm_num) _ _).trans ?_
  have hH' := (s143_prH (n := n) (s187bJ n) (M n)).trans hH
  have hC' := (s187c_prC (n := n) hJ.1 (M n)).trans hC
  linarith

/-! ## The partition -/

section part

variable {m k : ℕ} {RG : Option (Fin m) → Option (Fin m) → Prop}

/-- **The partition** (Theorem 143): clusters `X` of the points of `ℱ \ {y, K}` and a cluster `B`
of `y` (disjoint from them), with no arrow where the frame has none (`hforth`, `hforthB`,
`hforthX`, `hBB`), the arrows into the clusters that (R2) asks for (`hback`), every point of the
cluster of a point that sees `y` sending an arrow into `B` (`hhits`, and the points of `B` if `y`
has a loop), and the two events at `B`; then the random frame maps onto `ℱ`. -/
theorem s143_mapsOnto_abs {t h : Fin m} (e : Fin k → Fin m)
    (hc : ∀ a, RG none a ∧ RG a none)
    (hcov : ∀ u, u = t ∨ u = h ∨ ∃ i, e i = u)
    (hhost : ¬ RG (some h) (some t) ∧ (∀ u, u ≠ t → RG (some h) (some u)) ∧
      ∀ u, RG (some u) (some h))
    (he : ∀ i, e i ≠ t)
    {X : Fin k → Finset (Fin n)} (hX : ∀ a b, a ≠ b → Disjoint (X a) (X b))
    (hXne : ∀ a, (X a).Nonempty) {B : Finset (Fin n)} (hBne : B.Nonempty)
    (hBU : Disjoint B (s062U X)) {M : ℕ} (hUM : (s062U X).card ≤ M)
    {x : Fin n × Fin n → Bool}
    (hforth : ∀ a b u v, u ∈ X a → v ∈ X b → ¬ s187bRed RG e (some a) (some b) →
      x (u, v) = false)
    (hforthB : ∀ b u v, u ∈ B → v ∈ X b → ¬ RG (some t) (some (e b)) → x (u, v) = false)
    (hforthX : ∀ a u v, u ∈ X a → v ∈ B → ¬ RG (some (e a)) (some t) → x (u, v) = false)
    (hBB : ¬ RG (some t) (some t) → ∀ u ∈ B, ∀ v ∈ B, x (u, v) = false)
    (hback : ∀ u c, (∀ a, u ∈ X a → s187bRed RG e (some a) (some c)) →
      (u ∈ B → RG (some t) (some (e c))) → ∃ w ∈ X c, x (u, w) = true)
    (hhits : ∀ a, RG (some (e a)) (some t) → ∀ u ∈ X a, ∃ w ∈ B, x (u, w) = true)
    (hloop : RG (some t) (some t) → ∀ u ∈ B, ∃ w ∈ B, x (u, w) = true)
    (hH : ∀ v : Fin n, M + 1 ≤ (s147pool (univ \ B) (fun w => s187bEB B v w) x).card)
    (hC : ∀ v : Fin n, M + 1 ≤ (s147pool (univ \ B) (fun w => s187bCen B v w) x).card) :
    Modal.MapsOnto (fun u v : Fin n => x (u, v) = true) RG := by
  classical
  set U := s062U X with hUdef
  set Z := s187bZ B x with hZdef
  have hht : h ≠ t := by
    intro e'; have h1 := hhost.1; have h2 := hhost.2.2 h; rw [e'] at h1 h2; exact h1 h2
  -- the clusters
  let f : Fin n → Option (Fin m) := fun v =>
    if v ∈ B then some t else if v ∈ U then (s059toF X v).map e
    else if v ∈ Z then some h else none
  have hBU' : ∀ v ∈ U, v ∉ B := fun v hv hb => Finset.disjoint_left.1 hBU hb hv
  have fB : ∀ v ∈ B, f v = some t := fun v hv => by simp only [f, hv, ↓reduceIte]
  have fω : ∀ c, ∀ v ∈ X c, f v = some (e c) := fun c v hv => by
    have hU : v ∈ U := s062_sub_U X c hv
    simp only [f, hBU' v hU, hU, ↓reduceIte, s059toF_some hX hv, Option.map_some]
  have fZ : ∀ v ∈ Z, v ∉ U → f v = some h := fun v hv hU => by
    have : v ∉ B := (s187b_mem_Z.1 hv).1
    simp only [f, this, hU, hv, ↓reduceIte]
  have fnone : ∀ v, v ∉ B → v ∉ Z → v ∉ U → f v = none := fun v h1 h2 h3 => by
    simp only [f, h1, h2, h3, ↓reduceIte]
  have hcls : ∀ v, (v ∈ B ∧ f v = some t) ∨ (∃ c, v ∈ X c ∧ f v = some (e c)) ∨
      (v ∈ Z ∧ v ∉ U ∧ f v = some h) ∨ (v ∉ B ∧ v ∉ Z ∧ v ∉ U ∧ f v = none) := by
    intro v
    by_cases h1 : v ∈ B
    · exact Or.inl ⟨h1, fB v h1⟩
    by_cases h3 : v ∈ U
    · obtain ⟨c, hc⟩ := s062_mem_U.1 h3
      exact Or.inr (Or.inl ⟨c, hc, fω c v hc⟩)
    by_cases h2 : v ∈ Z
    · exact Or.inr (Or.inr (Or.inl ⟨h2, h3, fZ v h2 h3⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, fnone v h1 h2 h3⟩))
  -- a central successor
  have hcen : ∀ u, ∃ w, x (u, w) = true ∧ f w = none := by
    intro u
    obtain ⟨w, hw, hwU⟩ : ∃ w ∈ s147pool (univ \ B) (fun w => s187bCen B u w) x, w ∉ U := by
      by_contra hno
      push Not at hno
      have := card_le_card (show s147pool (univ \ B) (fun w => s187bCen B u w) x ⊆ U from hno)
      have := hC u
      omega
    simp only [s147pool, mem_filter, Finset.mem_sdiff, mem_univ, true_and] at hw
    obtain ⟨hwB, ⟨w', hw', hx'⟩, hx⟩ := hw
    have hwZ : w ∉ Z := fun hz => by
      rw [(s187b_mem_Z.1 hz).2 w' hw'] at hx'; exact Bool.false_ne_true hx'
    exact ⟨w, hx, fnone w hwB hwZ hwU⟩
  -- a successor in the host's cluster
  have hhs : ∀ u, ∃ w, x (u, w) = true ∧ f w = some h := by
    intro u
    obtain ⟨w, hw, hwU⟩ : ∃ w ∈ s147pool (univ \ B) (fun w => s187bEB B u w) x, w ∉ U := by
      by_contra hno
      push Not at hno
      have := card_le_card (show s147pool (univ \ B) (fun w => s187bEB B u w) x ⊆ U from hno)
      have := hH u
      omega
    simp only [s147pool, mem_filter, Finset.mem_sdiff, mem_univ, true_and] at hw
    obtain ⟨hwB, hz, hx⟩ := hw
    have hwZ : w ∈ Z := s187b_mem_Z.2 ⟨hwB, hz⟩
    exact ⟨w, hx, fZ w hwZ hwU⟩
  refine ⟨f, ?_, ⟨fun u v huv => ?_, fun u τ hτ => ?_⟩⟩
  · -- surjective
    intro τ
    rcases τ with _ | u
    · obtain ⟨v, -⟩ := hBne
      obtain ⟨w, -, hw⟩ := hcen v
      exact ⟨w, hw⟩
    rcases hcov u with rfl | rfl | ⟨c, rfl⟩
    · obtain ⟨v, hv⟩ := hBne
      exact ⟨v, fB v hv⟩
    · obtain ⟨v, -⟩ := hBne
      obtain ⟨w, -, hw⟩ := hhs v
      exact ⟨w, hw⟩
    · obtain ⟨v, hv⟩ := hXne c
      exact ⟨v, fω c v hv⟩
  · -- forth
    rcases hcls u with ⟨hu, fu⟩ | ⟨a, hu, fu⟩ | ⟨hu, hu', fu⟩ | ⟨-, -, -, fu⟩ <;>
    rcases hcls v with ⟨hv, fv⟩ | ⟨b, hv, fv⟩ | ⟨hv, hv', fv⟩ | ⟨-, -, -, fv⟩ <;>
    rw [fu, fv] <;> try exact (hc _).1
    all_goals try exact (hc _).2
    · by_contra hl
      rw [hBB hl u hu v hv] at huv; exact Bool.false_ne_true huv
    · by_contra hl
      rw [hforthB b u v hu hv hl] at huv; exact Bool.false_ne_true huv
    · exact hhost.2.2 _
    · by_contra hl
      rw [hforthX a u v hu hv hl] at huv; exact Bool.false_ne_true huv
    · by_contra hab
      rw [hforth a b u v hu hv hab] at huv; exact Bool.false_ne_true huv
    · exact hhost.2.2 _
    · rw [(s187b_mem_Z.1 hu).2 v hv] at huv; exact (Bool.false_ne_true huv).elim
    · exact hhost.2.1 _ (he b)
    · exact hhost.2.2 _
  · -- back
    rcases τ with _ | τ
    · obtain ⟨w, hx, hw⟩ := hcen u
      exact ⟨w, hx, hw⟩
    rcases hcov τ with rfl | rfl | ⟨c, rfl⟩
    · -- into `P_y`
      rcases hcls u with ⟨hu, fu⟩ | ⟨a, hu, fu⟩ | ⟨hu, hU, fu⟩ | ⟨hu, hz, hU, fu⟩
      · rw [fu] at hτ
        obtain ⟨w, hw, hx⟩ := hloop hτ u hu
        exact ⟨w, hx, fB w hw⟩
      · rw [fu] at hτ
        obtain ⟨w, hw, hx⟩ := hhits a hτ u hu
        exact ⟨w, hx, fB w hw⟩
      · rw [fu] at hτ; exact absurd hτ hhost.1
      · have : ¬ (∀ w ∈ B, x (u, w) = false) := fun h' => hz (s187b_mem_Z.2 ⟨hu, h'⟩)
        push Not at this
        obtain ⟨w, hw, hx⟩ := this
        exact ⟨w, by simpa using hx, fB w hw⟩
    · obtain ⟨w, hx, hw⟩ := hhs u
      exact ⟨w, hx, hw⟩
    · -- into a small cluster
      have hu : ∀ a, u ∈ X a → s187bRed RG e (some a) (some c) := by
        intro a ha
        rcases hcls u with ⟨hu, -⟩ | ⟨a', ha', fu⟩ | ⟨-, hU, -⟩ | ⟨-, -, hU, -⟩
        · exact absurd hu (hBU' u (s062_sub_U X a ha))
        · have : a = a' := by
            by_contra hne; exact Finset.disjoint_left.1 (hX a a' hne) ha ha'
          subst this
          rw [fu] at hτ; exact hτ
        · exact absurd (s062_sub_U X a ha) hU
        · exact absurd (s062_sub_U X a ha) hU
      have huB : u ∈ B → RG (some t) (some (e c)) := by
        intro hb
        rw [fB u hb] at hτ; exact hτ
      obtain ⟨w, hw, hx⟩ := hback u c hu huB
      exact ⟨w, hx, fω c w hw⟩

end part

end Modal.Random
